/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour

/-!
# Example of a contour function

The contour of the tree with two vertices is `0, 1, 0`, and its contour function, which runs through
it at speed `2`, is the tent `s ↦ 1 - |2 s - 1|`.

For the same tree, the contour can be run at speed `4`, two steps for each vertex, after waiting `d`
steps at the root. The bound `|2 s - d|` for its distance to the contour function at the time `s` is
attained at `s = 1/4` for `d = 1`, and at `s = 1/2` for `d = 0`.
-/

public section

namespace TauCeti.Examples.InterpolatedContour

open PlaneTree unitInterval

/-- The contour function of the tree with two vertices is the tent of height `1`. -/
theorem contourFunction_node_leaf (s : I) :
    (node () [leaf ()]).contourFunction s = 1 - |2 * (s : ℝ) - 1| := by
  have h0 := s.property.1
  have h1 := s.property.2
  rw [contourFunction_eq_interpolate]
  rcases le_total (2 * (s : ℝ)) 1 with h | h
  · rw [interpolate_apply_of_mem_Icc (k := 0) _ (by constructor <;> simp <;> linarith),
      abs_of_nonpos (by linarith)]
    simp
  · rw [interpolate_apply_of_mem_Icc (k := 1) _ (by constructor <;> norm_num <;> linarith),
      abs_of_nonneg (by linarith)]
    simp
    ring

/-- At the time `1/4` the contour of the tree with two vertices, run at speed `4` after waiting one
step, is still at the root, while the contour function has the value `1/2`. -/
example {s : I} (hs : (s : ℝ) = 1 / 4) :
    |interpolate (2 * (node () [leaf ()]).size)
        (fun k ↦ ((node () [leaf ()]).contour.getD (k - 1) 0 : ℝ)) s -
      (node () [leaf ()]).contourFunction s| = |2 * (s : ℝ) - (1 : ℕ)| := by
  rw [contourFunction_node_leaf, interpolate_apply_of_mul_eq (k := 1) _ (by simp [hs]), hs]
  norm_num

/-- At the time `1/2` the contour of the tree with two vertices, run at speed `4` without delay, is
back at the root, while the contour function has the value `1`. -/
example {s : I} (hs : (s : ℝ) = 1 / 2) :
    |interpolate (2 * (node () [leaf ()]).size)
        (fun k ↦ ((node () [leaf ()]).contour.getD (k - 0) 0 : ℝ)) s -
      (node () [leaf ()]).contourFunction s| = |2 * (s : ℝ) - (0 : ℕ)| := by
  rw [contourFunction_node_leaf, interpolate_apply_of_mul_eq (k := 2) _ (by norm_num [hs]), hs]
  norm_num

end TauCeti.Examples.InterpolatedContour
