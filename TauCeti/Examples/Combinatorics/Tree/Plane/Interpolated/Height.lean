/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height

/-!
# Examples of height functions

For the tree whose root has a child with one child, followed by a childless child, the depths of the
vertices in depth-first order are `0, 1, 2, 1` and the contour is `0, 1, 2, 1, 0, 1, 0`. The walk
first visits the four vertices at the steps `0, 1, 2, 5`. Taking the mirror image of a tree reverses
its contour function, but not its height function.
-/

public section

namespace TauCeti.Examples.InterpolatedHeight

open PlaneTree unitInterval

/-- The tree whose root has two children, the first with one child and the second with none. -/
abbrev tree : PlaneTree Unit := node () [node () [leaf ()], leaf ()]

example : tree.heights = [0, 1, 2, 1] := by simp

example : tree.contour = [0, 1, 2, 1, 0, 1, 0] := by simp

/-- The steps `2 k - H_k` of the first visits. -/
example : (List.range 4).map (fun k ↦ 2 * k - tree.heights.getD k 0) = [0, 1, 2, 5] := by
  simp [List.range_succ]

/-- The time of the first visit of the last vertex is `5 / 6`, and its index gives `3 / 4`. -/
example : (tree.contourTime (2 * 3 - tree.heights.getD 3 0) : ℝ) = 5 / 6 := by
  have h := tree.mul_contourTime (k := 5) (by simp)
  norm_num at h ⊢
  linarith

/-- The depth of the last vertex can be positive, although the height function ends at `0`. -/
example (s : I) (hs : (s : ℝ) = 3 / 4) : tree.heightFunction s = 1 := by
  rw [heightFunction_apply_of_mul_eq (k := 3) _ (by norm_num [hs])]
  simp

/-- The height function of the mirror image is not the height function run backwards. -/
example : tree.mirror.heightFunction ≠ tree.heightFunction.comp ⟨σ, continuous_symm⟩ := by
  intro h
  have h := DFunLike.congr_fun h ⟨1 / 2, by norm_num, by norm_num⟩
  rw [ContinuousMap.comp_apply, heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num),
    heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num)] at h
  norm_num at h

end TauCeti.Examples.InterpolatedHeight
