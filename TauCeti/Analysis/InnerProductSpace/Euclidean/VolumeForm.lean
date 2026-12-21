/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The volume form of the Euclidean plane

The volume form of the standard orientation of `ℝ²`, in which the standard basis is positive, is
the `2 × 2` determinant `dx₀ ∧ dx₁`: `vol(v, w) = v₀ w₁ - w₀ v₁`
(`EuclideanSpace.volumeForm_basisFun_orientation_two`).
-/

public section

/-- The volume form of the standard orientation of `ℝ²` is `dx₀ ∧ dx₁`:
`vol(v₀, v₁) = (v₀)₀ (v₁)₁ - (v₁)₀ (v₀)₁`. -/
theorem EuclideanSpace.volumeForm_basisFun_orientation_two (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.volumeForm v =
      v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]
