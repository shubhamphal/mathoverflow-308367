# Mathoverflow308367

Lean 4 and Mathlib formalization resolving Question 1 (affirmatively) and Question 3 (negatively) of MathOverflow question 308367, posed by Sebastien Palcoux in *On the set of indices of irreducible depth 3 subfactors* (https://mathoverflow.net/questions/308367, August 15, 2018; edited August 20, 2018), across all finite depths, together with the finite-index irreducible type `II_1` subfactor setting of Speculations 13.15 and 13.19 and Question 13.20 of Mainak Ghosh and Sebastien Palcoux in *Frobenius subalgebra lattices in tensor categories* (https://arxiv.org/abs/2502.19876, Section 13). Question 2 of MathOverflow 308367 on the unit-interval counting bound `|I_3 cap [x - 1, x]| <= x` for sufficiently large `x` remains open.

## Main Results

Working directly with concrete von Neumann algebras (`VonNeumannAlgebra H`) on complex Hilbert spaces, faithful normal tracial states (`NormalFaithfulTracialState`, `Mathoverflow308367/Foundations.lean#L49`), standard GNS Jones basic constructions (`IsStandardBasicConstruction`, `Mathoverflow308367/Foundations.lean#L112`), and iterated Jones towers (`JonesTower`, `Mathoverflow308367/Foundations.lean#L146`) with higher relative commutant center dimensions `z_k = dim_C Z(N' cap M_{k-1})`, let `I_n` (`IrreducibleDepthIndexSet n`, `Mathoverflow308367/Foundations.lean#L239`) denote the set of Jones indices of finite-index irreducible depth-`n` type `II_1` subfactors and `epsilon_n = inf { |a - b| : a, b in I_n, a != b }` (`indexGapInf n`, `Mathoverflow308367/Foundations.lean#L254`) its minimum gap (with cumulative counterparts `IrreducibleAtMostDepthIndexSet n` and `cumulativeIndexGapInf n`). The library establishes:

- **Local finiteness, absence of accumulation points (Question 1), closedness, and integrality**: `I_n cap (-infty, R]` is finite for every `n >= 1` and `R : Real` (`irreducibleDepthIndexSet_finite_Iic`, `Mathoverflow308367/TowerRigidity.lean#L2640`), `I_n` and `I_{<= n}` have no accumulation point in `Real` (`irreducibleDepthIndexSet_no_accPt`, `mathoverflow_308367_question1`, `irreducibleAtMostDepthIndexSet_no_accPt`), `I_n` is closed (`irreducibleDepthIndexSet_isClosed`), and every element of `I_n` is a real algebraic integer at least `1` (`irreducibleDepthIndexSet_isIntegral_and_one_le`).
- **Multiplicative max-depth semigroup law**: `I_m * I_n <= I_{max m n}` for all `m` and `n` via spatial tensor products of finite-index irreducible type `II_1` subfactors and their iterated Jones towers (`irreducibleDepthIndexSet_mul_subset_max`, `Mathoverflow308367/TowerRigidity.lean#L6440`).
- **Exact low-depth index sets, dihedral realizations, and minimal depth-3 index**: `I_1 = {1}`, `I_2 = {d in Nat : d >= 2}`, `I_{<= 2} = {d in Nat : d >= 1}`, and `indexGapInf 2 = cumulativeIndexGapInf 2 = 1` via outer cyclic crossed products on infinite-conjugacy-class group factors (`Mathoverflow308367/DihedralTowers.lean#L4878`); `4 * m in I_n` for all `n >= 2` and `m >= 1` (hence `I_n` is infinite) via index-4 Bisch-Haagerup dihedral subfactors for `D_n` of order `2n` (`four_mul_mem_irreducibleDepthIndexSet`, `irreducibleDepthIndexSet_infinite`); and `(3 + sqrt 5) / 2` is the least element of `I_3` via the Jones `A_4` path-algebra subfactor and a harmonic projection-trace inequality (`isLeast_irreducibleDepthIndexSet_three`, `Mathoverflow308367.lean#L4236`).
- **Vanishing minimum gap (Question 3), uniform `O(1 / X)` decay, and sharp dichotomy**: distinct elements `a, b in I_3 cap [1, X]` with `|a - b| < 14 / X` for every `X >= 7` (`irreducibleDepthIndexSet_three_gap_decay`, `Mathoverflow308367.lean#L4374`), distinct `a, b in I_n cap [1, X]` with `|a - b| < 224 / X` for every `n >= 3` and `X >= 28` (`irreducibleDepthIndexSet_uniform_gap_decay`, `Mathoverflow308367.lean#L4456`), `indexGapInf n = 0` and `cumulativeIndexGapInf n = 0` for all `n >= 3` (in particular `indexGapInf 3 = 0` and `not (0 < indexGapInf 3)`: `indexGapInf_three`, `mathoverflow_308367_question3`), and `0 < indexGapInf n <-> n = 2` (and `0 < cumulativeIndexGapInf n <-> n = 2`) for all `n >= 2` (`indexGapInf_pos_iff`, `cumulativeIndexGapInf_pos_iff`).

## Repository Layout

- `Mathoverflow308367/Foundations.lean` -- public subfactor, Jones tower, index-set, and gap definitions, tracial GNS and conditional-expectation theory, and finite-dimensional multimatrix decomposition.
- `Mathoverflow308367/TowerRigidity.lean` -- Bratteli-Perron-Frobenius tower rigidity, Question 1 and all-depth local finiteness, and the spatial tensor-product semigroup theorem `I_m * I_n <= I_{max m n}`.
- `Mathoverflow308367/DihedralTowers.lean` -- infinite-conjugacy-class group factors, cyclic crossed products, Bisch-Haagerup dihedral subfactor towers, exact sets `I_1`, `I_2`, `I_{<= 2}`, and `4 * m in I_n`.
- `Mathoverflow308367.lean` -- root library module proving minimality of `(3 + sqrt 5) / 2` in `I_3`, Fibonacci gap decay, Question 3, and the all-depth gap-positivity dichotomies.
- `Challenge.lean` -- standalone public definitions and theorem statements with `sorry` placeholders for independent `comparator` verification.
- `Solution.lean` -- re-export of `Mathoverflow308367` checked against `Challenge.lean` using `comparator.json`.
- `paper/mathoverflow_308367.tex`, `paper/mathoverflow_308367.pdf` -- self-contained companion mathematical exposition.
- `formalization.yaml` -- machine-readable Palomar `v0.4` metadata and declaration alignment.

## Build and Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`.

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
ruby scripts/validate-formalization.rb formalization.yaml
```

All 24 exported theorems compile without `sorry` and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License and Submission

Licensed under Apache-2.0 (see `LICENSE`). Packaged for submission to the Palomar registry at https://submit.palomar-registry.org/
