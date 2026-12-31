/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal

/-!
# Elements of `O(2)` in `GL(2, ℝ)`

The inclusion `TauCeti.orthogonalGroupToGL ℝ 2 : O(2) → GL(2, ℝ)` on the rotations and on the
reflection `diag(-1, 1)`, which together generate `O(2)`.

* `TauCeti.orthogonalGroupToGL_orthogonalRotation`: the rotation `r_θ` goes to the image of the
  rotation by `θ` in `SL(2, ℝ)`.
* `TauCeti.orthogonalGroupToGL_orthogonalDiagonalReflection_zero`: the reflection `diag(-1, 1)` goes
  to Mathlib's `UpperHalfPlane.J`.
-/

public section

open Matrix
open Matrix.SpecialLinearGroup (mapGL rotation)

namespace TauCeti

/-- The rotation `r_θ ∈ O(2)`, as an element of `GL(2, ℝ)`, is the image of the rotation by `θ` in
`SL(2, ℝ)`. -/
@[simp]
theorem orthogonalGroupToGL_orthogonalRotation (θ : ℝ) :
    orthogonalGroupToGL ℝ 2 (orthogonalRotation θ) = mapGL ℝ (rotation θ) :=
  Units.ext (by simp)

/-- The element `diag(-1, 1)` of `O(2)`, as an element of `GL(2, ℝ)`, is `UpperHalfPlane.J`. -/
@[simp]
theorem orthogonalGroupToGL_orthogonalDiagonalReflection_zero :
    orthogonalGroupToGL ℝ 2 (orthogonalDiagonalReflection ℝ 0) = UpperHalfPlane.J :=
  Units.ext <| by
    rw [orthogonalGroupToGL_coe, coe_orthogonalDiagonalReflection, UpperHalfPlane.val_J]
    ext i k
    fin_cases i <;> fin_cases k <;> simp

end TauCeti
