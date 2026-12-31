# Visibility by chord moments: another proof of the linear Beer bound

[Zenodo archive](https://doi.org/10.5281/zenodo.25835624)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Cabello–Saumell, presented by Rote, Problem 6](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume03/issue03/13101/DagRep.3.3.1/DagRep.3.3.1.pdf#page=22). Another proof of the known linear bound of Balko–Jelínek–Valtr–Walczak for every simple polygon. We use their geometric partition, not their pair-assignment lemma. Chord integration and horizontal sections give b(P) ≤ 36 log(27/4) T(P)/area(P), with T the maximum triangle area. A directional distance comparison is separate from the original question. Polygon geometry and the finite-hole counterexample are on paper.

[Cabello–Saumell 原题，Rote 提出，第 6 题](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume03/issue03/13101/DagRep.3.3.1/DagRep.3.3.1.pdf#page=22)。Balko–Jelínek–Valtr–Walczak 已知线性定理在全部简单多边形上的另一证明。沿用几何分割而不依赖其点对指派引理，用弦积分和水平截面得到 b(P) ≤ 36 log(27/4) T(P)/面积(P)，T 为最大内接三角形面积。带方向及距离阈值的比较是另行推导，非原题要求。多边形几何和有限孔反例为纸面证明。

## Verification

Lean 4.36.0 with local Mathlib, one file, eight standard-axiom checks. The chord kernel, three-piece transfer inequality, section-width and crossing estimates, logarithmic integration and conditional unit-area integral bound are checked. The partition, geometric hypotheses, change of variables and identification of the integrals with visibility are not formalized.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Rote for Cabello–Saumell · Dagstuhl Reports 3(3) (2013), §4 Problem 6, p. 22](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume03/issue03/13101/DagRep.3.3.1/DagRep.3.3.1.pdf#page=22)
- [Cheong, Mehlhorn, Teillaud · Computational Geometry, Seminar 13101](https://doi.org/10.4230/DagRep.3.3.1)
- [Cabello et al. · SIAM J. Comput. 46 (2017), 1574–1602, §3](https://doi.org/10.1137/16M1079695)
- [Balko et al. · Discrete Comput. Geom. 57 (2017), 179–214, Corollary 1.4, Lemmas 2.5–2.7](https://doi.org/10.1007/s00454-016-9821-3)
- [Nakano · Sibley's terminology, §6](https://arxiv.org/pdf/2606.05052v2#page=8)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
