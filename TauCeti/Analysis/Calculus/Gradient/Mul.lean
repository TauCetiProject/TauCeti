/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient

/-!
# The pointwise ground-state identity for gradients

For real functions `u` and `f` differentiable at a point of a real Hilbert space, the Leibniz rule
`TauCeti.gradient_fun_mul` gives the pointwise ground-state identity
`‖∇(u f)‖² = u² ‖∇f‖² + ⟪∇u, ∇(u f²)⟫` (`TauCeti.norm_gradient_fun_mul_sq`). Integrated
against a compactly supported `f`, it becomes the ground-state identity
`TauCeti.integral_norm_gradient_fun_mul_sq`.
-/

public section

namespace TauCeti

open scoped Gradient InnerProductSpace

/-- The pointwise **ground-state identity** `‖∇(u f)‖² = u² ‖∇f‖² + ⟪∇u, ∇(u f²)⟫`, at a point
where `u` and `f` are differentiable. -/
theorem norm_gradient_fun_mul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u f : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f x) :
    ‖∇ (fun y ↦ u y * f y) x‖ ^ 2 =
      u x ^ 2 * ‖∇ f x‖ ^ 2 + ⟪∇ u x, ∇ (fun y ↦ u y * f y ^ 2) x⟫_ℝ := by
  have hsq : (fun y ↦ u y * f y ^ 2) = fun y ↦ (u y * f y) * f y := by
    ext y; ring
  rw [hsq, gradient_fun_mul (f := fun y ↦ u y * f y) (g := f) (hu.mul hf) hf,
    gradient_fun_mul hu hf]
  simp only [conj_trivial, norm_add_sq_real, norm_smul, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs, smul_add, smul_smul,
    inner_smul_left]
  rw [real_inner_comm (∇ f x)]
  ring

end TauCeti
