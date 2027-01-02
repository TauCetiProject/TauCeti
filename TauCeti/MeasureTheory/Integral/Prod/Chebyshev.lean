/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Kernel.Pairing

/-!
# Chebyshev's association inequality

For integrable real functions `f` and `g` on a finite measure space `(α, μ)` with `f g` integrable,

`∫∫ (f x - f y) (g x - g y) dμ(x) dμ(y) = 2 (μ(α) ∫ f g dμ - (∫ f dμ) (∫ g dμ))`,

which for a probability measure is twice the covariance of `f` and `g`. The identity holds for
functions with values in a real Hilbert space, with inner products in place of products. If the
increments of the real functions `f` and `g` never have opposite signs, that is, if `f` and `g`
monovary, for instance if both are monotone on a totally ordered space, the left-hand side is
nonnegative and `(∫ f) (∫ g) ≤ μ(α) ∫ f g`. This is the integral form of Mathlib's
`Monovary.sum_mul_sum_le_card_mul_sum`.

## Main results

* `MeasureTheory.integral_inner_sub_sub_prod`: the identity, for integrable `f`, `g` and `⟪f, g⟫`
  with values of `f` and `g` in a real Hilbert space.
* `MeasureTheory.integral_mul_integral_le_of_ae_prod`: the inequality, for integrable `f`, `g` and
  `f g` whose increments almost everywhere do not have opposite signs.
* `Monovary.integral_mul_integral_le`: the inequality for functions that monovary.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, Theorem 236.
-/

public section

namespace MeasureTheory

open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- **The increments between two independent copies.** If `f` and `g`, with values in a real Hilbert
space, and `⟪f, g⟫` are integrable for a finite measure `μ`, then
`∫∫ ⟪f x - f y, g x - g y⟫ dμ(x) dμ(y) = 2 (μ(α) ∫ ⟪f, g⟫ dμ - ⟪∫ f dμ, ∫ g dμ⟫)`. For real
functions and a probability measure this is twice the covariance of `f` and `g`. -/
theorem integral_inner_sub_sub_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ ⟪f x, g x⟫) μ) :
    ∫ p, ⟪f p.1 - f p.2, g p.1 - g p.2⟫ ∂μ.prod μ =
      2 * (μ.real Set.univ * ∫ x, ⟪f x, g x⟫ ∂μ - ⟪∫ x, f x ∂μ, ∫ x, g x ∂μ⟫) := by
  have h₁ := hfg.comp_fst μ
  have h₂ := hfg.comp_snd μ
  -- The cross terms integrate to the inner product of the means.
  have h₃ := hf.inner_fst_snd (𝕜 := ℝ) hg
  have h₄ := hg.inner_fst_snd (𝕜 := ℝ) hf
  have h₃' := (TauCeti.inner_integral_integral_eq_integral_prod (𝕜 := ℝ) hf hg).symm
  have h₄' := (TauCeti.inner_integral_integral_eq_integral_prod (𝕜 := ℝ) hg hf).symm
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

/-- **Chebyshev's association inequality.** Let the real functions `f`, `g` and `f g` be integrable
for a finite measure `μ`. If the increments of `f` and `g` between two points almost everywhere do
not have opposite signs, then `(∫ f) (∫ g) ≤ μ(α) ∫ f g`. -/
theorem integral_mul_integral_le_of_ae_prod {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (h : ∀ᵐ p ∂μ.prod μ, 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2)) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  have h₁ := integral_nonneg_of_ae h
  have h₂ := integral_inner_sub_sub_prod hf hg (by simpa [mul_comm] using hfg)
  simp only [Real.inner_apply] at h₂
  rw [h₂] at h₁
  linarith

/-- **Chebyshev's association inequality.** If two real functions `f` and `g` monovary, and `f`,
`g` and `f * g` are integrable for a finite measure `μ`, then `(∫ f) * ∫ g ≤ μ(α) * ∫ f * g`. Under
a probability measure this says that `f` and `g` are positively correlated. -/
theorem _root_.Monovary.integral_mul_integral_le {f g : α → ℝ} (h : Monovary f g)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ :=
  integral_mul_integral_le_of_ae_prod hf hg hfg
    (ae_of_all _ fun p ↦ h.sub_mul_sub_nonneg p.2 p.1)

end MeasureTheory
