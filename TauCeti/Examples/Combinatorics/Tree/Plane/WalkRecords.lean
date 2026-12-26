/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
import Mathlib.Tactic.NormNum

/-!
# Examples: weak records of the walk of a plane forest

* For an offspring sequence that starts with `2, 2, 0, 0`, the walk starts with `0, 1, 2, 1, 0`. The
  height of the vertex `4` is `1`, as only the index `0` attains the minimum of the walk from there
  to `4`. The walk itself has two weak records up to time `4`, at the times `1` and `2`: the height
  is the number of weak records of the reversed walk, not of the walk.
* The first weak record can be preceded by negative values: the walk of `0, 3, …` is `0, -1, 1, …`,
  with first weak record at time `2`.
* The walk of the constant sequence `0` has no weak record at a positive time.
-/

public section

open TauCeti

namespace TauCeti.Examples.WalkRecords

variable (x : ℕ → ℕ)

/-- The height of the vertex `4` after the offspring numbers `2, 2, 0, 0` is `1`. -/
example (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 0) (h3 : x 3 = 0) : forestHeight x 4 = 1 := by
  rw [forestHeight_eq_weakRecordCount]
  simp [weakRecordCount_succ, forestWalk_succ, Nat.le_succ_iff, or_imp, forall_and, h0, h1, h2, h3]

/-- The walk of the offspring numbers `2, 2, 0, 0` has two weak records at positive times. -/
example (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 0) (h3 : x 3 = 0) :
    weakRecordCount (forestWalk x) 4 = 2 := by
  simp [weakRecordCount_succ, forestWalk_succ, Nat.le_succ_iff, or_imp, forall_and, h0, h1, h2, h3]

/-- The first weak record of the walk `0, -1, 1, …` is at time `2`. -/
example (h0 : x 0 = 0) (h1 : x 1 = 3) : forestLadderTime x = 2 := by
  have hwalk : forestWalk x 1 = -1 ∧ forestWalk x 2 = 1 := by
    simp [forestWalk_eq_sum, Finset.sum_range_succ, h0, h1]
  refine (forestLadderTime_eq_iff two_pos).2 ⟨by lia, fun j hj hlt ↦ ?_⟩
  obtain rfl : j = 1 := by lia
  lia

/-- The walk of the constant sequence `0` is `0, -1, -2, …`: it has no weak record. -/
example : forestLadderTime (fun _ ↦ 0) = 0 := by
  simp [forestWalk_eq_sum]

end TauCeti.Examples.WalkRecords
