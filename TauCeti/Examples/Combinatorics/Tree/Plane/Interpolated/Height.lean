/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height
public import TauCeti.Examples.Combinatorics.Tree.Plane.DepthFirstWalk

/-!
# Examples of height functions

The tree is `smallTree`, whose root has a child with one child, followed by a childless child. Its
heights, its contour and the steps of the first visits are computed in
`TauCeti.Examples.Combinatorics.Tree.Plane.DepthFirstWalk`. Here are the times of first visits, for
the contour function run on `[0, 1]`, and values of the height function. Taking the mirror image of
a tree reverses its contour function, but not its height function.
-/

public section

namespace TauCeti.Examples.InterpolatedHeight

open DepthFirstWalk PlaneTree unitInterval

/-- The time of the first visit of the last vertex is `5 / 6`, and its index gives `3 / 4`. -/
example : (smallTree.contourTime (2 * 3 - smallTree.heights.getD 3 0) : ℝ) = 5 / 6 := by
  have h := smallTree.mul_contourTime (k := 5) (by simp)
  norm_num at h ⊢
  linarith

/-- For `k = 2` the time of the first visit differs from `k / 4` by `1 / 6`, and the bound, the
height of the tree divided by its size, is `1 / 2`. -/
example : |(smallTree.contourTime (2 * 2 - smallTree.heights.getD 2 0) : ℝ) -
      (2 : ℕ) / smallTree.size| = 1 / 6 ∧
    (smallTree.height : ℝ) / smallTree.size = 1 / 2 := by
  have h := smallTree.mul_contourTime (k := 2) (by simp)
  norm_num at h ⊢
  rw [show (smallTree.contourTime 2 : ℝ) = 1 / 3 by linarith]
  norm_num [abs_of_neg]

/-- The depth of the last vertex can be positive, although the height function ends at `0`. -/
example (s : I) (hs : (s : ℝ) = 3 / 4) : smallTree.heightFunction s = 1 := by
  rw [heightFunction_apply_of_mul_eq (k := 3) _ (by norm_num [hs])]
  simp

/-- The height function of the mirror image is not the height function run backwards. -/
example : smallTree.mirror.heightFunction ≠ smallTree.heightFunction.comp ⟨σ, continuous_symm⟩ := by
  intro h
  have h := DFunLike.congr_fun h ⟨1 / 2, by norm_num, by norm_num⟩
  rw [ContinuousMap.comp_apply, heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num),
    heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num)] at h
  norm_num at h

end TauCeti.Examples.InterpolatedHeight
