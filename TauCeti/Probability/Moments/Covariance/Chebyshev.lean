/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chebyshev's association inequality

For real functions `f` and `g` on a finite measure space `(α, μ)`,

`∫∫ (f x - f y) (g x - g y) dμ(x) dμ(y) = 2 (μ(α) ∫ f g dμ - (∫ f dμ) (∫ g dμ))`,

which for a probability measure is twice the covariance of `f` and `g`. If the increments of `f` and
`g` never have opposite signs, for instance if both are monotone on a totally ordered space, the
left-hand side is nonnegative and `(∫ f) (∫ g) ≤ μ(α) ∫ f g`.

## Main results

* `MeasureTheory.integral_sub_mul_sub_prod`: the identity.
* `MeasureTheory.integral_mul_integral_le_of_ae_prod`: the inequality, for increments that almost
  surely do not have opposite signs.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ}

/-- The integral of the product of the increments of `f` and `g` between two points: for a
probability measure it is twice the covariance of `f` and `g`. -/
theorem integral_sub_mul_sub_prod (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂μ.prod μ =
      2 * (μ.real Set.univ * ∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ) := by
  have h₁ := hfg.comp_fst μ
  have h₂ := hfg.comp_snd μ
  have h₃ := hf.mul_prod hg
  have h₄ := hg.mul_prod hf
  have h₁₂ : Integrable (fun p : α × α ↦ f p.1 * g p.1 + f p.2 * g p.2) (μ.prod μ) := h₁.add h₂
  have h₃₄ : Integrable (fun p : α × α ↦ f p.1 * g p.2 + g p.1 * f p.2) (μ.prod μ) := h₃.add h₄
  calc ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂μ.prod μ
      = ∫ p, (f p.1 * g p.1 + f p.2 * g p.2) - (f p.1 * g p.2 + g p.1 * f p.2) ∂μ.prod μ :=
        integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    _ = _ := by
        rw [integral_sub h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄, integral_prod_mul,
          integral_prod_mul, integral_fun_fst (f := fun x ↦ f x * g x),
          integral_fun_snd (f := fun x ↦ f x * g x)]
        simp only [smul_eq_mul]
        ring

/-- **Chebyshev's association inequality.** If the increments of `f` and `g` between two points
almost everywhere do not have opposite signs, then `(∫ f) (∫ g) ≤ μ(α) ∫ f g`. -/
theorem integral_mul_integral_le_of_ae_prod (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ)
    (h : ∀ᵐ p ∂μ.prod μ, 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2)) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  have h' := integral_nonneg_of_ae h
  rw [integral_sub_mul_sub_prod hf hg hfg] at h'
  linarith

end MeasureTheory
