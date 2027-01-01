/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The slope of a family of functions that are affine in `‖x‖²` at infinity

Let `f p` be functions on a nontrivial real normed space `V`, depending on a parameter `p`, with
`f p x = a p * ‖x‖ ^ 2 + b p` outside a ball. The slope `a` is a difference quotient of the values
of `f p` at two points outside the ball, so it is as regular in `p` as these values are. This file
records that `a` is differentiable if `f` is differentiable in `p`
(`TauCeti.differentiable_of_eq_mul_norm_sq_add`). It applies to families of Hamiltonians that are
quadratic at infinity, whose slope enters the maximum principle for Floer cylinders.
-/

public section

namespace TauCeti

/-- If the functions `f p` on a nontrivial real normed space are `a p * ‖x‖ ^ 2 + b p` for
`‖x‖ > R`, and `f p x` is differentiable in `p` for each such `x`, then the slope `a` is
differentiable. -/
theorem differentiable_of_eq_mul_norm_sq_add {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {f : E → V → ℝ} {a b : E → ℝ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → Differentiable ℝ fun p ↦ f p x)
    (h : ∀ p x, R < ‖x‖ → f p x = a p * ‖x‖ ^ 2 + b p) : Differentiable ℝ a := by
  obtain ⟨x₁, hx₁⟩ := exists_norm_eq V (show 0 ≤ |R| + 1 by positivity)
  obtain ⟨x₂, hx₂⟩ := exists_norm_eq V (show 0 ≤ |R| + 2 by positivity)
  have hR₁ : R < ‖x₁‖ := by rw [hx₁]; linarith [le_abs_self R]
  have hR₂ : R < ‖x₂‖ := by rw [hx₂]; linarith [le_abs_self R]
  have hne : ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 ≠ 0 := by
    rw [hx₁, hx₂]
    nlinarith [abs_nonneg R]
  have ha : a = fun p ↦ (f p x₂ - f p x₁) * (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2)⁻¹ := by
    funext p
    rw [h p x₂ hR₂, h p x₁ hR₁, eq_mul_inv_iff_mul_eq₀ hne]
    ring
  rw [ha]
  exact ((hf x₂ hR₂).sub (hf x₁ hR₁)).mul_const _

end TauCeti
