/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Network.MinCost.Egervary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Egerváry's theorem on small weight matrices

* For the weights `![![2, 3], ![3, 1]]` the matching of the two off-diagonal pairs weighs `6`.
  The weighted covers `u = (3, 3)`, `p = (0, 0)` and `u = (2, 2)`, `p = (1, 1)` both have total
  `6`, so both sides of Egerváry's theorem equal `6`.
* For the single weight `-1` the empty matching, of weight `0`, is the heaviest, and `u = p = 0`
  is a weighted cover. The only perfect matching weighs `-1`, and `u = -1`, `p = 0` satisfies
  the covering inequality with total `-1` but is not a weighted cover. So partial matchings and
  nonnegative covers belong together.
* For one element against two with weights `![![4, 3]]` the heaviest matching weighs `4`, and
  `u = 4`, `p = (0, 0)` and `u = 3`, `p = (1, 0)` are weighted covers of total `4`.
* For three elements against three with weight `1` on every pair, the identity matching and the
  cover `u = 1`, `p = 0` show that both sides equal `3`.
-/

public section

namespace TauCeti.Examples.Egervary

open Finset

/-! ### Two against two -/

/-- The weights `2, 3` in the first row and `3, 1` in the second. -/
def twoByTwo : Fin 2 → Fin 2 → ℤ := ![![2, 3], ![3, 1]]

/-- The matching of the two off-diagonal pairs weighs `6`. -/
theorem matchingWeight_twoByTwo_swap :
    matchingWeight twoByTwo (Equiv.swap 0 1).toPEquiv = 6 := by
  simp [twoByTwo, Fin.sum_univ_two]

theorem isWeightCover_twoByTwo_three : IsWeightCover twoByTwo ![3, 3] ![0, 0] :=
  isWeightCover_iff.2 (by decide)

theorem isWeightCover_twoByTwo_two : IsWeightCover twoByTwo ![2, 2] ![1, 1] :=
  isWeightCover_iff.2 (by decide)

/-- The greatest weight of a matching is `6`. -/
theorem isGreatest_matchingWeight_twoByTwo : IsGreatest (Set.range (matchingWeight twoByTwo)) 6 :=
  matchingWeight_twoByTwo_swap ▸ isWeightCover_twoByTwo_three.isGreatest_matchingWeight
    (by rw [matchingWeight_twoByTwo_swap]; simp [Fin.sum_univ_two])

/-- The least total of a weighted cover is `6`, attained by `u = (2, 2)`, `p = (1, 1)`. -/
theorem isLeast_sum_add_sum_twoByTwo :
    IsLeast {x | ∃ (u : Fin 2 → ℤ) (p : Fin 2 → ℤ), IsWeightCover twoByTwo u p ∧
      ∑ i, u i + ∑ j, p j = x} 6 := by
  have h : ∑ i, ![(2 : ℤ), 2] i + ∑ j, ![(1 : ℤ), 1] j = 6 := by simp [Fin.sum_univ_two]
  exact h ▸ isWeightCover_twoByTwo_two.isLeast_sum_add_sum
    (h.trans matchingWeight_twoByTwo_swap.symm)

/-! ### A single negative weight -/

/-- The single weight `-1`. -/
def negOne : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ -1

theorem isWeightCover_negOne_zero : IsWeightCover negOne 0 0 :=
  isWeightCover_iff.2 (by decide)

/-- The empty matching is the heaviest. -/
theorem isGreatest_matchingWeight_negOne : IsGreatest (Set.range (matchingWeight negOne)) 0 :=
  matchingWeight_bot negOne ▸ isWeightCover_negOne_zero.isGreatest_matchingWeight (by simp)

/-- The only perfect matching weighs `-1`. -/
theorem matchingWeight_negOne_refl : matchingWeight negOne (PEquiv.refl _) = -1 := by
  simp [negOne]

/-- The numbers `u = -1`, `p = 0`, of total `-1`, satisfy every covering inequality but are not a
weighted cover. -/
theorem le_add_and_not_isWeightCover_negOne :
    (∀ i j, negOne i j ≤ -1 + 0) ∧ ¬IsWeightCover negOne (fun _ ↦ -1) 0 :=
  ⟨by decide, fun h ↦ absurd (h.nonneg_left 0) (by decide)⟩

/-! ### One against two -/

/-- One element against two, with weights `4` and `3`. -/
def oneByTwo : Fin 1 → Fin 2 → ℤ := ![![4, 3]]

theorem matchingWeight_oneByTwo_single : matchingWeight oneByTwo (PEquiv.single 0 0) = 4 := by
  simp [matchingWeight_def, oneByTwo, PEquiv.single_apply]

theorem isWeightCover_oneByTwo_four : IsWeightCover oneByTwo ![4] ![0, 0] :=
  isWeightCover_iff.2 (by decide)

theorem isWeightCover_oneByTwo_three : IsWeightCover oneByTwo ![3] ![1, 0] :=
  isWeightCover_iff.2 (by decide)

/-- The greatest weight of a matching is `4`. -/
theorem isGreatest_matchingWeight_oneByTwo : IsGreatest (Set.range (matchingWeight oneByTwo)) 4 :=
  matchingWeight_oneByTwo_single ▸ isWeightCover_oneByTwo_three.isGreatest_matchingWeight
    (by rw [matchingWeight_oneByTwo_single]; simp [Fin.sum_univ_two])

/-! ### Three against three with unit weights -/

/-- Weight `1` on every pair of two sets of three elements. -/
def unitThree : Fin 3 → Fin 3 → ℤ := fun _ _ ↦ 1

theorem isWeightCover_unitThree : IsWeightCover unitThree 1 0 :=
  isWeightCover_iff.2 (by decide)

/-- The identity matching weighs `3`. -/
theorem matchingWeight_unitThree_refl : matchingWeight unitThree (PEquiv.refl _) = 3 := by
  simp [unitThree]

/-- The greatest weight of a matching is `3`. -/
theorem isGreatest_matchingWeight_unitThree :
    IsGreatest (Set.range (matchingWeight unitThree)) 3 :=
  matchingWeight_unitThree_refl ▸ isWeightCover_unitThree.isGreatest_matchingWeight
    (by rw [matchingWeight_unitThree_refl]; simp)

/-- The least total of a weighted cover is `3`. -/
theorem isLeast_sum_add_sum_unitThree :
    IsLeast {x | ∃ (u : Fin 3 → ℤ) (p : Fin 3 → ℤ), IsWeightCover unitThree u p ∧
      ∑ i, u i + ∑ j, p j = x} 3 := by
  have h : ∑ i : Fin 3, (1 : Fin 3 → ℤ) i + ∑ j : Fin 3, (0 : Fin 3 → ℤ) j = 3 := by simp
  exact h ▸ isWeightCover_unitThree.isLeast_sum_add_sum
    (h.trans matchingWeight_unitThree_refl.symm)

end TauCeti.Examples.Egervary
