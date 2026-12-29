import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
noncomputable section
namespace Chord

/-- Three times the ordered-pair mass on a chord with distance cutoff d. -/
def mass (d x : ℝ) := if d ≤ x then (x-d)^2*(x+2*d) else 0

theorem nonneg {d x : ℝ} (hd : 0 ≤ d) : 0 ≤ mass d x := by
  unfold mass
  split
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · exact le_rfl

theorem tangent {d m : ℝ} (hd : 0 ≤ d) (hm : d ≤ m) (x : ℝ) :
    (m-d)^2*(m+2*d) + 3*(m^2-d^2)*(x-m) ≤ mass d x := by
  unfold mass
  split
  · rename_i h
    nlinarith only [mul_nonneg (sq_nonneg (x-m)) (show 0 ≤ x+2*m by linarith)]
  · rename_i h
    have h1 : 0 ≤ m^2-d^2 := by nlinarith
    nlinarith only [mul_nonneg h1 (show 0 ≤ d-x by linarith),
      mul_nonneg (sq_nonneg (d-m)) (show 0 ≤ d+2*m by linarith)]

theorem transfer {d : ℝ} (hd : 0 ≤ d) (x y z : ℝ) :
    mass d (x+y+z) ≤ 9 * (mass (d/3) x + mass (d/3) y + mass (d/3) z) := by
  have h : 0 ≤ d/3 := by linarith
  by_cases k : d ≤ x+y+z
  · rw [mass, ite_eq_left k]
    have hm : d/3 ≤ (x+y+z)/3 := by linarith
    linarith only [tangent h hm x, tangent h hm y, tangent h hm z]
  · rw [mass, ite_eq_right k]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (nonneg h) (nonneg h)) (nonneg h))

theorem cubic (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)^3 ≤ 9*(x^3+y^3+z^3) := by
  have h := transfer (le_refl (0:ℝ)) x y z
  have hw := add_nonneg (add_nonneg hx hy) hz
  simp only [mass, zero_div, ite_eq_left hw, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz] at h
  linarith only [h]

/-- At a crossing at height b, D is the reversed foot separation. -/
theorem hourglass {w t D b T : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hs : w*b = D*(t-b)) (hu : w*(t-b) ≤ 2*T) (hl : D*b ≤ 2*T) :
    w*t ≤ 4*T := by
  by_cases h : b ≤ t-b
  · nlinarith only [hu, mul_le_mul_of_nonneg_left h hw]
  · have k : w ≤ D := by
      by_contra! h'
      have hpos : 0 < b := by linarith
      exact (mul_lt_mul_of_pos_right h' hpos).not_ge
        (hs.trans_le (mul_le_mul_of_nonneg_left (by linarith) hD))
    nlinarith only [hu, hl, mul_le_mul_of_nonneg_right k hb]

def coef : ℝ := 2 * Real.log 3 + 4 * Real.log (3/2)

/-- Normalized fibre area density f(r) = h times the section length at height r*h. -/
theorem slices {T : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (upper : ∀ r ∈ Set.Icc (0:ℝ) 1, f r * (1-r) ≤ 2*T)
    (lower : ∀ r ∈ Set.Icc (0:ℝ) 1, f r * r ≤ 4*T) :
    (∫ r in (0:ℝ)..1, f r) ≤ coef*T := by
  have ha : (0:ℝ) ≤ 2/3 := by norm_num
  have hb : (2:ℝ)/3 ≤ 1 := by norm_num
  have fa : IntervalIntegrable f volume 0 (2/3) := hf.mono_set (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hb)
  have fb : IntervalIntegrable f volume (2/3) 1 := hf.mono_set (by
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha le_rfl)
  have ga : IntervalIntegrable (fun r : ℝ => 2*T*(1-r)⁻¹) volume 0 (2/3) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      (by intro x hx; change 1-x ≠ 0; linarith [hx.2]))
  have gb : IntervalIntegrable (fun r : ℝ => 4*T*r⁻¹) volume (2/3) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    exact continuousOn_const.mul (continuousOn_id.inv₀
      (by intro x hx; change x ≠ 0; linarith [hx.1]))
  have A := intervalIntegral.integral_mono_on ha fa ga (by
    intro r hr
    rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < 1-r by linarith [hr.2])]
    exact upper r ⟨hr.1, hr.2.trans hb⟩)
  have B := intervalIntegral.integral_mono_on hb fb gb (by
    intro r hr
    rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < r by linarith [hr.1])]
    exact lower r ⟨ha.trans hr.1, hr.2⟩)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r⁻¹) 1,
    integral_inv (by rw [Set.uIcc_of_le (by norm_num)]; norm_num),
    show (1-0:ℝ)/(1-2/3) = 3 by norm_num] at A
  rw [intervalIntegral.integral_const_mul,
    integral_inv (by rw [Set.uIcc_of_le hb]; norm_num),
    show (1:ℝ)/(2/3) = 3/2 by norm_num] at B
  rw [← intervalIntegral.integral_add_adjacent_intervals fa fb]
  unfold coef
  linarith only [A,B]

theorem moment {d L : ℝ} (h : d ≤ L) :
    2 * (∫ r in d..L, (L-r)*r) = mass d L / 3 := by
  have e : (fun r : ℝ => (L-r)*r) = fun r => L*r - r^2 := by
    funext r
    ring
  rw [e, intervalIntegral.integral_sub (f := fun r : ℝ => L*r) (g := fun r : ℝ => r^2)
    (Continuous.intervalIntegrable (continuous_const.mul continuous_id) _ _)
    (Continuous.intervalIntegrable (continuous_id.pow 2) _ _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow, mass, ite_eq_left h]
  norm_num
  ring

/-- The section may have gaps, and its endpoints need not be attained. -/
theorem width {s : Set ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → (y-x)*u ≤ v) :
    volume.real s * u ≤ v := by
  rcases s.eq_empty_or_nonempty with e | ne
  · simpa [e] using hv
  rcases hu.eq_or_lt with e | hp
  · simpa [← e] using hv
  have pair : ∀ x ∈ s, ∀ y ∈ s, y-x ≤ v/u := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact (le_div_iff₀ hp).mpr (h x hx y hy hxy)
    · exact le_trans (sub_nonpos.mpr hyx) (div_nonneg hv hu)
  obtain ⟨a, ha⟩ := ne
  have lo : BddBelow s := ⟨a-v/u, fun x hx => by linarith [pair x hx a ha]⟩
  have inc : s ⊆ Set.Icc (sInf s) (sInf s + v/u) := by
    intro y hy
    refine ⟨csInf_le lo hy, ?_⟩
    have l : y-v/u ≤ sInf s := le_csInf ⟨a, ha⟩ (fun x hx => by linarith [pair x hx y hy])
    linarith
  apply (le_div_iff₀ hp).mp
  apply le_trans (measureReal_mono inc (isCompact_Icc.measure_lt_top.ne))
  rw [Real.volume_real_Icc]
  exact max_le (by linarith) (div_nonneg hv hu)

/-- Data from triangles above the fibre and between it and the root. -/
def Triangles (s : Set ℝ) (r T : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y →
    (y-x)*(1-r) ≤ 2*T ∧
      ((y-x)*r ≤ 2*T ∨ ∃ b D : ℝ, 0 ≤ b ∧ 0 ≤ D ∧ (y-x)*b = D*(r-b) ∧
        (y-x)*(r-b) ≤ 2*T ∧ D*b ≤ 2*T)

def sheet (s : ℝ → Set ℝ) := ∫ r in (0:ℝ)..1, volume.real (s r)

theorem sheet_bound {s : ℝ → Set ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hi : IntervalIntegrable (fun r => volume.real (s r)) volume 0 1)
    (hg : ∀ r ∈ Set.Icc (0:ℝ) 1, Triangles (s r) r T) :
    sheet s ≤ coef*T := by
  apply slices hi
  · intro r hr
    exact width (sub_nonneg.mpr hr.2) (by linarith)
      (fun x hx y hy h => (hg r hr x hx y hy h).1)
  · intro r hr
    apply width hr.1 (by linarith)
    intro x hx y hy h
    rcases (hg r hr x hx y hy h).2 with a | ⟨b,D,hb,hD,p,q,w⟩
    · linarith
    · exact hourglass (sub_nonneg.mpr h) hb hD hr.1 p q w

/-- Analytic implication for unit area. μ counts chords against line measure;
ν is the point law. The identity is the two Fubini descriptions of within-body mass. -/
theorem integrated {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]
    (μ : Measure C) (ν : Measure X) [IsProbabilityMeasure ν]
    (a b c : C → ℝ) (s : X → ℝ → Set ℝ) {T : ℝ} (ht : 0 ≤ T)
    (hn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i)
    (hi : ∀ x, IntervalIntegrable (fun r => volume.real (s x r)) volume 0 1)
    (hg : ∀ x, ∀ r ∈ Set.Icc (0:ℝ) 1, Triangles (s x r) r T)
    (hu : Integrable (fun i => (a i+b i+c i)^3) μ)
    (hv : Integrable (fun i => (a i)^3+(b i)^3+(c i)^3) μ)
    (hs : Integrable (fun x => sheet (s x)) ν)
    (hF : (∫ i, (a i)^3+(b i)^3+(c i)^3 ∂μ) = 6 * ∫ x, sheet (s x) ∂ν) :
    (∫ i, (a i+b i+c i)^3 ∂μ) / 3 ≤ 18 * coef * T := by
  have e := integral_mono hu (hv.const_mul (9:ℝ))
    (fun i => cubic _ _ _ (hn i).1 (hn i).2.1 (hn i).2.2)
  have f := integral_mono hs (integrable_const (μ := ν) (coef*T))
    (fun x => sheet_bound ht (hi x) (hg x))
  rw [integral_const, probReal_univ, one_smul] at f
  rw [integral_const_mul, hF] at e
  linarith only [e, f]

#print axioms Chord.transfer
#print axioms Chord.cubic
#print axioms Chord.moment
#print axioms Chord.hourglass
#print axioms Chord.width
#print axioms Chord.slices
#print axioms Chord.sheet_bound
#print axioms Chord.integrated
end Chord
