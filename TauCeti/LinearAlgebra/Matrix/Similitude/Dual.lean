/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Duality and scalar twists of similitudes

If `rᵀ * J * r = μ • J`, the contragredient matrix `r⁻¹ᵀ` scales the inverse Gram matrix
`J⁻¹` by `μ⁻¹`. Multiplying the contragredient by a scalar `θ` changes this factor to
`μ⁻¹ * θ²`. These identities retain the full multiplier, rather than only its power given
by the determinant. They hold for an arbitrary invertible Gram matrix, with no symmetry or
alternation hypothesis, including matrices of size zero. The totalized inverse identities also
hold for singular forms.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The contragredient of a similitude scales the inverse Gram matrix by the inverse
multiplier. This also holds for singular matrices with the totalized inverse. -/
theorem inv_mul_inv_mul_transpose_inv_eq_inv_smul_inv {r J : Matrix n n R} {μ : Rˣ}
    (h : rᵀ * J * r = (μ : R) • J) :
    r⁻¹ * J⁻¹ * r⁻¹ᵀ = ((μ⁻¹ : Rˣ) : R) • J⁻¹ := by
  by_cases hJ : IsUnit J.det
  · have hi := congrArg (fun M : Matrix n n R => M⁻¹) h
    simp only [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← Matrix.mul_assoc] at hi
    rw [← Units.smul_def, inv_smul' J μ hJ, Units.smul_def] at hi
    exact hi
  · simp [nonsing_inv_apply_not_isUnit J hJ]

/-- Twisting a contragredient by `θ` multiplies its similitude factor by `θ²`. The scalar
`θ` need not be a unit for this matrix identity. -/
theorem transpose_smul_transpose_inv_mul_inv_mul_smul_transpose_inv_eq_smul_inv
    {r J : Matrix n n R} {μ : Rˣ}
    (h : rᵀ * J * r = (μ : R) • J) (θ : R) :
    (θ • r⁻¹ᵀ)ᵀ * J⁻¹ * (θ • r⁻¹ᵀ) =
      (((μ⁻¹ : Rˣ) : R) * θ ^ 2) • J⁻¹ := by
  simp only [transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    inv_mul_inv_mul_transpose_inv_eq_inv_smul_inv h, smul_smul]
  congr 1
  ring

end TauCeti
