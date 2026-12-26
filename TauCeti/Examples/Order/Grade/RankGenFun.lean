/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.RankGenFun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Examples of rank-generating functions of products, partition lattices and shifted gradings

* The lattice of partitions of a four-element set has rank-generating function
  `1 + 6 X + 7 X ^ 2 + X ^ 3`.
* The empty set has one partition, so its partition lattice has rank-generating function `1`. This
  is the term `k = n` of the general formula, which vanishes for nonempty sets.
* The product of chains `Fin 2 × Fin 3` has rank-generating function `1 + 2 X + 2 X ^ 2 + X ^ 3`.
* Grading the chain `Fin 2` by `i ↦ i + 1` gives `X + X ^ 2` instead of `1 + X`. So the
  rank-generating function is an invariant of the order only among the gradings in which minimal
  elements have grade zero, as in `TauCeti.rankGenFun_congr`.
-/

public section

open Finset Polynomial

namespace TauCeti.Examples.RankGenFun

/-! ### Partition lattices -/

example : rankGenFun ℕ (Finpartition (univ : Finset (Fin 4))) = 1 + 6 * X + 7 * X ^ 2 + X ^ 3 := by
  simp [sum_range_succ, Nat.stirlingSecond]

example : rankGenFun ℕ (Finpartition (∅ : Finset ℕ)) = 1 := by
  simp

/-! ### A product of chains -/

example : rankGenFun ℕ (Fin 2 × Fin 3) = 1 + 2 * X + 2 * X ^ 2 + X ^ 3 := by
  simp only [rankGenFun_prod, rankGenFun_fin, sum_range_succ, range_zero, sum_empty]
  ring

/-! ### A shifted grading -/

/-- The grading of the chain `Fin 2` by `i ↦ i + 1`, in which the least element has grade `1`. -/
@[instance_reducible]
def shiftedGradeOrder : GradeOrder ℕ (Fin 2) where
  grade i := i + 1
  grade_strictMono _ _ h := Nat.add_lt_add_right h 1
  covBy_grade _ _ h := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at h
    rw [Nat.covBy_iff_add_one_eq, h]

theorem rankGenFun_shiftedGradeOrder :
    @rankGenFun ℕ _ (Fin 2) _ _ shiftedGradeOrder = X + X ^ 2 := by
  let := shiftedGradeOrder
  -- This is the definition of the grading.
  have h (i : Fin 2) : grade ℕ i = i + 1 := (rfl)
  simp [rankGenFun_def, h, Fin.sum_univ_two]

example : @rankGenFun ℕ _ (Fin 2) _ _ shiftedGradeOrder ≠ rankGenFun ℕ (Fin 2) := by
  rw [rankGenFun_shiftedGradeOrder, rankGenFun_fin]
  intro h
  simpa [sum_range_succ] using congrArg (eval 0) h

end TauCeti.Examples.RankGenFun
