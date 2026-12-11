/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral special linear matrices in `GL(2, ℝ)`

The image in `GL(2, ℝ)` of `γ ∈ SL(2, ℤ)` is the image of its lift to `SL(2, ℝ)`
(`Matrix.SpecialLinearGroup.mapGL_map_intCastRingHom`).
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- The lift of `γ ∈ SL(2, ℤ)` to `SL(2, ℝ)` has the image of `γ` in `GL(2, ℝ)`. -/
theorem mapGL_map_intCastRingHom (γ : SL(2, ℤ)) :
    mapGL ℝ (map (Int.castRingHom ℝ) γ) = mapGL ℝ γ := by
  ext i j
  simp [mapGL_coe_matrix]

end Matrix.SpecialLinearGroup
