/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# The gradient of a quadratic function

For a symmetric operator `A` on a real Hilbert space, the quadratic function
`x ↦ ⟪A x, x⟫ / 2 - ⟪b, x⟫` has gradient `A x - b`, so its stationary points are the solutions of
`A x = b`.

## Main statements

* `LinearMap.IsSymmetric.hasGradientAt_inner_apply_self_div_two_sub_inner`,
  `LinearMap.IsSymmetric.gradient_inner_apply_self_div_two_sub_inner`: the gradient.
-/

public section

open scoped InnerProductSpace Gradient

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E}

/-- For a symmetric `A`, the quadratic function `x ↦ ⟪A x, x⟫ / 2 - ⟪b, x⟫` has gradient
`A x - b`. -/
theorem hasGradientAt_inner_apply_self_div_two_sub_inner (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (b x : E) : HasGradientAt (fun y ↦ ⟪A y, y⟫_ℝ / 2 - ⟪b, y⟫_ℝ) (A x - b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [div_eq_mul_inv]
  have h₁ : HasFDerivAt (fun y ↦ ⟪A y, y⟫_ℝ) _ x :=
    (hA.hasGradientAt_inner_apply_self x).hasFDerivAt
  have h₂ : HasFDerivAt (fun y ↦ ⟪b, y⟫_ℝ) _ x :=
    (TauCeti.hasGradientAt_inner_const_left b x).hasFDerivAt
  refine ((h₁.mul_const (2 : ℝ)⁻¹).sub h₂).congr_fderiv ?_
  ext v
  simp

/-- For a symmetric `A`, the quadratic function `x ↦ ⟪A x, x⟫ / 2 - ⟪b, x⟫` has gradient
`A x - b`. -/
theorem gradient_inner_apply_self_div_two_sub_inner (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (b x : E) : ∇ (fun y ↦ ⟪A y, y⟫_ℝ / 2 - ⟪b, y⟫_ℝ) x = A x - b :=
  (hA.hasGradientAt_inner_apply_self_div_two_sub_inner b x).gradient

end LinearMap.IsSymmetric
