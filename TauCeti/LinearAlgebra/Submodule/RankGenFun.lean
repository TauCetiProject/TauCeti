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
  2012, §3.1, p. 281.
* The result is adapted from `rankGenFun_submodule` in
  `EnumerativeCombinatorics/Poset/RankExamples.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open Finset Module Polynomial

namespace TauCeti

/-- The rank-generating function of the lattice of subspaces of a finite vector space `V` over a
finite division ring `K` with `q` elements, graded by dimension, is
`∑ k ≤ dim V, [dim V, k]_q X ^ k`. The Gaussian binomial coefficients are evaluated at the image of
`q` in the semiring `R` of coefficients. -/
theorem rankGenFun_submodule (R : Type*) [Semiring R] (K V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype (Submodule K V)] :
    rankGenFun R (Submodule K V) =
      ∑ k ∈ range (finrank K V + 1),
        C (gaussianBinomial (Nat.card K : R) (finrank K V) k) * X ^ k := by
  have := Fintype.ofFinite K
  have : Finite V := Module.finite_of_finite K
  have hlt (W : Submodule K V) : grade ℕ W < finrank K V + 1 := by
    simpa [Nat.lt_succ_iff] using W.finrank_le
  rw [rankGenFun_eq_sum_range R _ hlt]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcard : #{W : Submodule K V | grade ℕ W = k} =
      gaussianBinomial (Nat.card K) (finrank K V) k := by
    classical
    rw [Nat.card_eq_fintype_card, ← card_submodule_finrank_eq_gaussianBinomial,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Submodule.grade_eq]
  rw [hcard, ← Nat.coe_castRingHom, map_gaussianBinomial]

end TauCeti
