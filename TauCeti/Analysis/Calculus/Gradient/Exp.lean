/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Gradients of exponential compositions

For a real function `φ` on a real Hilbert space `E` and a scalar `c : ℝ`, the chain rule
`∇ (fun y ↦ exp (c * φ y)) x = (c * exp (c * φ x)) • ∇ φ x` holds without any differentiability
hypothesis on `φ`. When `c = 0` the weight is the constant `1` and both sides vanish. When
`c ≠ 0` and `φ` is not differentiable at `x`, both sides vanish as well, since then
`φ = c⁻¹ * log (exp (c * φ))` shows that the weight is not differentiable at `x` either.

This is the Euclidean analogue of `Manifold.mgradient_exp_const_mul` (without a differentiability
hypothesis), and specializes to `TauCeti.gradient_exp_inner` (the case `φ = inner ℝ u`),
which is proved here from it.

## Main results

* `TauCeti.gradient_exp`: unconditional gradient chain rule for `y ↦ exp (φ y)`.
* `TauCeti.gradient_exp_const_mul`: unconditional gradient chain rule for `y ↦ exp (c * φ y)`.
* `TauCeti.gradient_exp_inner`: the gradient of the exponential barrier `y ↦ exp (α ⟪u, y⟫)`.
* `TauCeti.norm_gradient_exp_const_mul_le`: pointwise gradient norm bound
  `‖∇ (fun y ↦ exp (c * φ y)) x‖ ≤ c * exp (c * M) * L` for `0 ≤ c`, `φ x ≤ M`, `‖∇ φ x‖ ≤ L`.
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
hypothesis on `φ`. Derived from `TauCeti.gradient_exp`.

This is the Euclidean analogue of `Manifold.mgradient_exp_const_mul` (without a differentiability
hypothesis), and specializes to `TauCeti.gradient_exp_inner` (the case `φ = inner ℝ u`).
The `[CompleteSpace E]` assumption is required by the definition of `gradient` via Riesz
representation. -/
theorem gradient_exp_const_mul (φ : E → ℝ) (c : ℝ) (x : E) :
    ∇ (fun y ↦ Real.exp (c * φ y)) x = (c * Real.exp (c * φ x)) • ∇ φ x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Real.exp_zero, zero_smul]
    exact gradient_const (c := (1 : ℝ)) (x := x)
  have hlin : ∇ (fun y ↦ c * φ y) x = c • ∇ φ x := by
    by_cases hφ : DifferentiableAt ℝ φ x
    · simpa [Function.comp_def] using
        (((hasDerivAt_id (φ x)).const_mul c).comp_hasGradientAt hφ.hasGradientAt).gradient
    · have hng : ¬ DifferentiableAt ℝ (fun y ↦ c * φ y) x := fun hg ↦
        hφ <| (hg.const_mul c⁻¹).congr_of_eventuallyEq
          (.of_forall fun y ↦ by simp [inv_mul_cancel_left₀ hc])
      rw [gradient_eq_zero_of_not_differentiableAt hng,
        gradient_eq_zero_of_not_differentiableAt hφ, smul_zero]
  rw [gradient_exp, hlin, smul_smul, mul_comm]

/-- The gradient of the exponential barrier `y ↦ exp (α ⟪u, y⟫)` is `α exp (α ⟪u, x⟫) • u`. -/
theorem gradient_exp_inner (α : ℝ) (u x : E) :
    ∇ (fun y : E ↦ Real.exp (α * ⟪u, y⟫)) x = (α * Real.exp (α * ⟪u, x⟫)) • u := by
  rw [gradient_exp_const_mul, gradient_inner_const_left]

/-- Pointwise gradient norm bound for an exponential weight `y ↦ exp (c * φ y)` when `0 ≤ c`,
`φ x ≤ M`, and `‖∇ φ x‖ ≤ L`. -/
theorem norm_gradient_exp_const_mul_le {φ : E → ℝ} {c M L : ℝ} {x : E} (hc : 0 ≤ c)
    (hφ : φ x ≤ M) (hgrad : ‖∇ φ x‖ ≤ L) :
    ‖∇ (fun y ↦ Real.exp (c * φ y)) x‖ ≤ c * Real.exp (c * M) * L := by
  rw [gradient_exp_const_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hc (Real.exp_nonneg _))]
  gcongr

end TauCeti
