/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Grade
import TauCeti.LinearAlgebra.Submodule.CovBy
import TauCeti.Order.Grade.MaxChain

/-!
# The lattice of subspaces is graded by dimension

For a finite-dimensional vector space `V` over a division ring `K`, a subspace `W` covers a subspace
`U` exactly when `U ≤ W` and `dim W = dim U + 1`. The dimension is therefore a grading of
`Submodule K V`: `Submodule.instGradeMinOrderNat` makes it a `GradeMinOrder ℕ`, with
`grade ℕ W = Module.finrank K W` (`Submodule.grade_eq`). It is the only grading by `ℕ` with `⊥` in
grade zero, by `GradeMinOrder.subsingleton_nat`.

Finite-dimensionality is needed: a maximal chain of subspaces of an infinite-dimensional space is
infinite, whereas in a poset graded by `ℕ` with a greatest element every chain is finite.

## Main results

* `Submodule.instGradeMinOrderNat`, `Submodule.grade_eq`: the subspaces of a finite-dimensional
  space are graded by dimension.
* `IsMaxChain.ncard_eq_of_submodule`: every maximal chain of subspaces of `V` has `dim V + 1`
  elements.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.1, p. 281, and §3.3, p. 287.
* The results are adapted from `isGradedOfRank_submodule` and `posetRank_submodule` in
  `EnumerativeCombinatorics/Poset/RankExamples.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), where gradedness is a predicate
  on maximal chains and the rank is the height.
-/

public section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace Submodule

/-- The subspaces of a finite-dimensional vector space are graded by dimension. -/
noncomputable instance instGradeMinOrderNat : GradeMinOrder ℕ (Submodule K V) where
  grade W := Module.finrank K W
  grade_strictMono := finrank_strictMono
  covBy_grade {_ _} h := by
    rw [(covBy_iff_finrank_eq_add_one.1 h).2]
    exact Order.covBy_add_one _
  isMin_grade W hW := by
    rw [hW.eq_bot, finrank_bot]
    exact isMin_bot

/-- The grade of a subspace of a finite-dimensional vector space is its dimension. -/
@[simp]
theorem grade_eq (W : Submodule K V) : grade ℕ W = Module.finrank K W := (rfl)

end Submodule

/-- The lattice of subspaces of an `n`-dimensional vector space is graded of rank `n`: each of its
maximal chains has `n + 1` elements. -/
theorem IsMaxChain.ncard_eq_of_submodule {C : Set (Submodule K V)} (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = Module.finrank K V + 1 := by
  simpa using hC.ncard_eq_grade_add_one (isGreatest_top_iff.2 hC.top_mem)
