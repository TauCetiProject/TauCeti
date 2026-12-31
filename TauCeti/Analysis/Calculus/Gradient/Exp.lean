/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient.Lipschitz

/-!
# Gradients of exponential compositions

For a real function `φ` on a real Hilbert space `E`, the chain rule
`∇ (fun y ↦ exp (φ y)) x = exp (φ x) • ∇ φ x` holds without any differentiability hypothesis on
`φ`: when `φ` is not differentiable at `x`, neither is `exp ∘ φ` (since `φ = log ∘ exp ∘ φ`), so
both sides vanish. Combined with `TauCeti.gradient_const_mul`, this yields the scaled rule
`∇ (fun y ↦ exp (c * φ y)) x = (c * exp (c * φ x)) • ∇ φ x` for any `c : ℝ`.

This is the Euclidean analogue of `Manifold.mgradient_exp_const_mul` (without a differentiability
hypothesis), and specializes to `TauCeti.gradient_exp_inner` (the case `φ = inner ℝ u`).

## Main results

* `TauCeti.gradient_exp`: unconditional gradient chain rule for `y ↦ exp (φ y)`.
* `TauCeti.gradient_exp_const_mul`: unconditional gradient chain rule for `y ↦ exp (c * φ y)`.
* `TauCeti.gradient_exp_inner`: the gradient of the exponential barrier `y ↦ exp (α ⟪u, y⟫)`.
* `TauCeti.norm_gradient_exp_const_mul`: the gradient norm identity
  `‖∇ (fun y ↦ exp (c * φ y)) x‖ = |c| * exp (c * φ x) * ‖∇ φ x‖`.
* `LipschitzWith.norm_gradient_exp_const_mul_le`: the bound
  `‖∇ (fun y ↦ exp (c * φ y)) x‖ ≤ |c| * exp (|c| * M) * C` for a `C`-Lipschitz `φ` with
  `|φ x| ≤ M`.
-/

public section

open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise gradient chain rule for an exponential weight `y ↦ exp (φ y)`:
`∇ (fun y ↦ exp (φ y)) x = exp (φ x) • ∇ φ x`, with no differentiability hypothesis on `φ`.
When `φ` is not differentiable at `x`, neither is `exp ∘ φ` (as `φ = log ∘ exp ∘ φ`), so both
sides vanish. -/
@[simp] theorem gradient_exp (φ : E → ℝ) (x : E) :
    ∇ (fun y ↦ Real.exp (φ y)) x = Real.exp (φ x) • ∇ φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact ((Real.hasDerivAt_exp (φ x)).comp_hasGradientAt hφ.hasGradientAt).gradient
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ Real.exp (φ y)) x := fun hg ↦
      hφ <| ((Real.differentiableAt_log (Real.exp_pos _).ne').comp x hg).congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [Real.log_exp])
    rw [gradient_eq_zero_of_not_differentiableAt hng,
      gradient_eq_zero_of_not_differentiableAt hφ, smul_zero]

/-- Pointwise gradient chain rule for an exponential weight `y ↦ exp (c * φ y)`:
`∇ (fun y ↦ exp (c * φ y)) x = (c * exp (c * φ x)) • ∇ φ x`, with no differentiability
hypothesis on `φ`.

This is the Euclidean analogue of `Manifold.mgradient_exp_const_mul` (without a differentiability
hypothesis), and specializes to `TauCeti.gradient_exp_inner` (the case `φ = inner ℝ u`).
The `[CompleteSpace E]` assumption is required by the definition of `gradient` via Riesz
representation. -/
theorem gradient_exp_const_mul (φ : E → ℝ) (c : ℝ) (x : E) :
    ∇ (fun y ↦ Real.exp (c * φ y)) x = (c * Real.exp (c * φ x)) • ∇ φ x := by
  rw [gradient_exp, gradient_const_mul, RCLike.conj_to_real, smul_smul, mul_comm]

/-- The gradient of the exponential barrier `y ↦ exp (α ⟪u, y⟫)` is `α exp (α ⟪u, x⟫) • u`. -/
theorem gradient_exp_inner (α : ℝ) (u x : E) :
    ∇ (fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x = (α * Real.exp (α * ⟪u, x⟫)) • u := by
  rw [gradient_exp_const_mul, gradient_inner_const_left]

/-- Pointwise gradient norm of an exponential weight `y ↦ exp (c * φ y)`:
`‖∇ (fun y ↦ exp (c * φ y)) x‖ = |c| * exp (c * φ x) * ‖∇ φ x‖`, with no differentiability
hypothesis on `φ`. -/
theorem norm_gradient_exp_const_mul (φ : E → ℝ) (c : ℝ) (x : E) :
    ‖∇ (fun y ↦ Real.exp (c * φ y)) x‖ = |c| * Real.exp (c * φ x) * ‖∇ φ x‖ := by
  rw [gradient_exp_const_mul, norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_eq_abs]

/-- The gradient of an exponential weight `y ↦ exp (c * φ y)` has norm at most
`|c| * exp (|c| * M) * C` at `x`, if `φ` is `C`-Lipschitz and `|φ x| ≤ M`. -/
theorem _root_.LipschitzWith.norm_gradient_exp_const_mul_le {φ : E → ℝ} {C : NNReal}
    (hφ : LipschitzWith C φ) {x : E} {M : ℝ} (hM : |φ x| ≤ M) (c : ℝ) :
    ‖∇ (fun y ↦ Real.exp (c * φ y)) x‖ ≤ |c| * Real.exp (|c| * M) * C := by
  have h : c * φ x ≤ |c| * M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hM (abs_nonneg c)
  rw [norm_gradient_exp_const_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (abs_nonneg c))
    (hφ.norm_gradient_le x) (norm_nonneg _) (by positivity)

end TauCeti
