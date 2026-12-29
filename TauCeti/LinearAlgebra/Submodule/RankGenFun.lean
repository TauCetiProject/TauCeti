/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Grade
public import TauCeti.Order.Grade.RankGenFun
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank

/-!
# The rank-generating function of the lattice of subspaces over a finite field

For an `n`-dimensional vector space `V` over a finite division ring `K` with `q` elements, the
rank-generating function of the lattice of subspaces of `V`, graded by dimension, is
`∑ k ≤ n, [n k]_q X ^ k`, where `[n k]_q` is the Gaussian binomial coefficient. Setting `q = 1` in
the coefficients gives the rank-generating function `(1 + X) ^ n` of the lattice of subsets of a set
with `n` elements, `TauCeti.rankGenFun_finset`.

## Main results

* `TauCeti.rankGenFun_submodule`: the rank-generating function of the lattice of subspaces.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.1.
* The result is adapted from `rankGenFun_submodule` in
  `EnumerativeCombinatorics/Poset/RankExamples.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open Finset Module Polynomial

namespace TauCeti

/-- The rank-generating function of the lattice of subspaces of a finite-dimensional vector space
`V` with finitely many subspaces over a division ring `K`, graded by dimension, is
`∑ k ≤ dim V, [dim V, k]_q X ^ k`, where `q = Nat.card K`. The Gaussian binomial coefficients are
evaluated at the image of `q` in the semiring `R` of coefficients. If `K` is infinite, then `q = 0`
and `dim V ≤ 1`. -/
@[simp]
theorem rankGenFun_submodule (R : Type*) [Semiring R] (K V : Type*) [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype (Submodule K V)] :
    rankGenFun R (Submodule K V) =
      ∑ k ∈ range (finrank K V + 1),
        C (gaussianBinomial (Nat.card K : R) (finrank K V) k) * X ^ k := by
  simp only [rankGenFun_def, Submodule.grade_eq]
  rw [sum_submodule_apply_finrank_eq_sum_mul fun k ↦ (X : R[X]) ^ k]
  exact sum_congr rfl fun k _ ↦ by rw [map_gaussianBinomial, C_eq_natCast]

end TauCeti
