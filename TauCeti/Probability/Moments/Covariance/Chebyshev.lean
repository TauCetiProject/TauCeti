/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chebyshev's association inequality

For real functions `f` and `g` on a finite measure space `(α, μ)`,

`∫∫ (f x - f y) (g x - g y) dμ(x) dμ(y) = 2 (μ(α) ∫ f g dμ - (∫ f dμ) (∫ g dμ))`,

which for a probability measure is twice the covariance of `f` and `g`. The identity holds for
functions with values in a real Hilbert space, with inner products in place of products. If the
increments of the real functions `f` and `g` never have opposite signs, for instance if both are
monotone on a totally ordered space, the left-hand side is nonnegative and
`(∫ f) (∫ g) ≤ μ(α) ∫ f g`.

## Main results

* `MeasureTheory.integral_inner_sub_sub_prod`: the identity, for values in a real Hilbert space.
* `MeasureTheory.integral_mul_integral_le_of_ae_prod`: the inequality, for increments that almost
  surely do not have opposite signs.
-/

public section

namespace MeasureTheory

open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- **The increments between two independent copies.** For functions `f` and `g` with values in a
real Hilbert space, the integral of the inner product of the increments of `f` and `g` between two
points. For real functions and a probability measure it is twice the covariance of `f` and `g`. -/
theorem integral_inner_sub_sub_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ ⟪f x, g x⟫) μ) :
    ∫ p, ⟪f p.1 - f p.2, g p.1 - g p.2⟫ ∂μ.prod μ =
      2 * (μ.real Set.univ * ∫ x, ⟪f x, g x⟫ ∂μ - ⟪∫ x, f x ∂μ, ∫ x, g x ∂μ⟫) := by
  have h₁ := hfg.comp_fst μ
  have h₂ := hfg.comp_snd μ
  -- The cross terms integrate to the inner product of the means.
  have hcross {u v : α → E} (hu : Integrable u μ) (hv : Integrable v μ) :
      Integrable (fun p : α × α ↦ ⟪u p.1, v p.2⟫) (μ.prod μ) ∧
        ∫ p, ⟪u p.1, v p.2⟫ ∂μ.prod μ = ⟪∫ x, u x ∂μ, ∫ x, v x ∂μ⟫ := by
    have hi : Integrable (fun p : α × α ↦ ⟪u p.1, v p.2⟫) (μ.prod μ) :=
      (hu.norm.mul_prod hv.norm).mono' (hu.1.comp_fst.inner hv.1.comp_snd)
        (ae_of_all _ fun p ↦ norm_inner_le_norm _ _)
    refine ⟨hi, ?_⟩
    rw [integral_prod _ hi]
    simp only [integral_inner hv, real_inner_comm (∫ x, v x ∂μ)]
    exact integral_inner hu _
  obtain ⟨h₃, h₃'⟩ := hcross hf hg
  obtain ⟨h₄, h₄'⟩ := hcross hg hf
  have h₁₂ : Integrable (fun p : α × α ↦ ⟪f p.1, g p.1⟫ + ⟪f p.2, g p.2⟫) (μ.prod μ) := h₁.add h₂
  have h₃₄ : Integrable (fun p : α × α ↦ ⟪f p.1, g p.2⟫ + ⟪g p.1, f p.2⟫) (μ.prod μ) := h₃.add h₄
  calc ∫ p, ⟪f p.1 - f p.2, g p.1 - g p.2⟫ ∂μ.prod μ
      = ∫ p, (⟪f p.1, g p.1⟫ + ⟪f p.2, g p.2⟫) - (⟪f p.1, g p.2⟫ + ⟪g p.1, f p.2⟫) ∂μ.prod μ := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [inner_sub_left, inner_sub_right, real_inner_comm (f p.2) (g p.1)]
        ring
    _ = _ := by
        rw [integral_sub h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄, h₃', h₄',
          integral_fun_fst (f := fun x ↦ ⟪f x, g x⟫), integral_fun_snd (f := fun x ↦ ⟪f x, g x⟫),
          real_inner_comm (∫ x, f x ∂μ), smul_eq_mul]
        ring

/-- **Chebyshev's association inequality.** If the increments of `f` and `g` between two points
almost everywhere do not have opposite signs, then `(∫ f) (∫ g) ≤ μ(α) ∫ f g`. -/
theorem integral_mul_integral_le_of_ae_prod {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (h : ∀ᵐ p ∂μ.prod μ, 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2)) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  have h₁ := integral_nonneg_of_ae h
  have h₂ := integral_inner_sub_sub_prod hf hg (by simpa [mul_comm] using hfg)
  simp only [Real.inner_apply] at h₂
  rw [h₂] at h₁
  linarith

end MeasureTheory
