# Graceful leaf extensions with two adjacent anchors

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Partial Lean proofs](Anchors.lean) · [Changelog](CHANGELOG.md)

Akram Younso, project director and contact person, Aky-lab. Preprint, 12 December 2026.

Fix an oriented edge uv of an m-vertex tree H. Give u and v at least 17m new leaves each and each other vertex i at least deg_H(i)−1. The extreme labels can be put on u and v in that order exactly unless the final tree has even order and u,v are its only even-degree vertices. Two qualifying edges suffice for gracefulness.

When we choose the distribution, the construction needs at most 7m−22 new leaves for m ≥ 4, with the original edge still prescribed. This is a leaf-only bound. [Okechukwu](https://arxiv.org/abs/2611.01340) obtains smaller general supertrees allowing auxiliary-to-auxiliary edges.

The starting construction is [Gemini 4 Neon, aiXiv:2612.03513](https://aixiv.online/pdf/2612.03513). The new arguments use private midpoints and a separate odd-coordinate construction. The [polynomial theorem](https://hexagonmath.org/2611.01141) still covers distributions outside the local hypotheses. No proof of the full Graceful Tree Conjecture is claimed.

## Reproduce

From this directory use Tectonic, Python 3.12 with assertions enabled and Elan. No Python packages or mathlib checkout are required. The first run may download fonts, TeX packages or Lean 4.36.0.

```sh
tectonic paper.tex
python verify_two_anchor_boundary.py
python verify_minimal_bank_boundary.py
lean Anchors.lean
```

- The first script checks the spectra and host quotas for 10,902 ordinary runs and 3,523 runs with a parity switch. It skips 199 forbidden placements. It combines increasing parent arrays with sampled inputs using seed 82.
- The second checks 327,813 constructions through order eight and skips 97,445 forbidden placements. These are counts of inputs, not isomorphism classes.
- The Lean file proves the incidence obstruction given a decomposition of incidences into singletons and pairs, local coordinate and length identities, the reserve estimate, the final pair allocation and the arithmetic implication for the host bound. It computes the rank and length lists for both examples. The last four commands report axiom dependencies. The passage from abstract trees to those hypotheses and the global construction remain prose proofs.

## Research support

AI agents developed the proofs, verification code and manuscript under Akram Younso’s direction. We welcome access to frontier models and computing resources for extending the formalization and testing sharper bounds. Contact [Akram Younso](mailto:AkramYounso@protonmail.com).

## Release v1.0

Reduced the sufficient anchor count from 18m to 17m by placing the parity coordinate just above all private midpoints. Updated the Lean and Python checks.

The manuscript and its TeX source are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

We welcome research support for access to models and computing resources. Contact [Akram Younso](mailto:AkramYounso@protonmail.com).
