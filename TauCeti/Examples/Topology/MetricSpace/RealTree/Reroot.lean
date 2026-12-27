/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Topology.MetricSpace.RealTree.Reroot
import TauCeti.Topology.UnitInterval.Quarter

/-!
# An example of a re-rooted coded tree

Two tents of height `1 / 2`, on `[0, 1 / 2]` and `[1 / 2, 1]`, code a segment of length `1` rooted
at its midpoint. The top of the first tent, at the time `1 / 4`, is an end of this segment.
Re-rooting at this time gives the coding function of the segment rooted at an end: a single tent of
height `1`.
-/

public section

open unitInterval

namespace TauCeti.Examples.CodedTree

/-- The two tents start and end at the same point, the root. -/
theorem codingDist_twoTents_zero_one : codingDist twoTents 0 1 = 0 := by
  rw [codingDist_twoTents]
  norm_num [walk_apply]

/-- The two tents re-rooted at the top of the first one are a single tent of height `1`. -/
example : reroot twoTents codingDist_twoTents_zero_one quarter = tent := by
  ext s
  have h0 := nonneg s
  have h1 := le_one s
  have hloop : walk 0 = walk 1 := by norm_num [walk_apply]
  rw [reroot_apply, codingDist_twoTents, tent_apply]
  rcases le_total ((quarter : ℝ) + s) 1 with h | h
  · rw [apply_rotate_of_add_le_one hloop h, walk_apply, walk_apply]
    simp only [coe_quarter] at h ⊢
    grind
  · rw [apply_rotate_of_one_le_add hloop h, walk_apply, walk_apply]
    simp only [coe_quarter] at h ⊢
    grind

end TauCeti.Examples.CodedTree
