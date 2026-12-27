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
-/

public section

namespace TauCeti.Examples.InterpolatedContour

open PlaneTree unitInterval

/-- The contour function of the tree with two vertices is the tent of height `1`. -/
example (s : I) : (node () [leaf ()]).contourFunction s = 1 - |2 * (s : ℝ) - 1| := by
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

end TauCeti.Examples.InterpolatedContour
