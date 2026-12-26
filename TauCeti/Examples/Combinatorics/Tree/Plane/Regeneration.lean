/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Regeneration

/-!
# Examples: heights read from the start of a tree of a forest

The offspring numbers `0, 2, 0, 0` code a tree with one vertex followed by a tree with three
vertices, a root and its two children. The heights are `0, 0, 1, 1`. The second tree starts at time
`1`, and from this time on the heights are those coded by `2, 0, 0`. No tree starts at time `2`, and
the heights coded by `0, 0` are different from those of the last two vertices.
-/

public section

namespace TauCeti.Examples.PlaneForestRegeneration

/-- From the start of the second tree on, the heights are those coded by `2, 0, 0`. -/
example (k : ℕ) : forestHeight (fun j ↦ [0, 2, 0, 0].getD j 0) (1 + k) =
    forestHeight (fun j ↦ [2, 0, 0].getD j 0) k := by
  rw [forestHeight_add_of_forall_lt (by simp [forestWalk_eq_sum])]
  simp [Nat.add_comm 1]

/-- The vertex `2` is a child, so the conclusion fails for `m = 2` and `k = 0`. -/
example : forestHeight (fun j ↦ [0, 2, 0, 0].getD j 0) (2 + 0) ≠
    forestHeight (fun j ↦ [0, 2, 0, 0].getD (2 + j) 0) 0 := by
  simp only [add_zero, forestHeight_def, forestWalk_eq_sum]
  decide

end TauCeti.Examples.PlaneForestRegeneration
