/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lower-integral Cauchy–Schwarz and Fubini for skew-product substitutions

General Fubini lemmas for measure-preserving maps out of a product space and skew-product
substitutions `(k, g) ↦ (k, T k g)` where almost every fibre map `T k` preserves the second
measure, together with the pointwise Cauchy–Schwarz inequality for lower Lebesgue integrals.

## Main results

* `MeasureTheory.sq_lintegral_le`: if `f`, `g` are a.e. measurable and `h x ^ 2 ≤ f x * g x`
  everywhere, then `(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`.
* `MeasureTheory.MeasurePreserving.integral_integral_comp`: Fubini's theorem along a
  measure-preserving map `T : W × Z → Y` carrying `ν.prod μ` to `ρ`.
* `MeasureTheory.integrable_integral_skew_product`: integrability of `g ↦ ∫ k, f (k, T k g) ∂ν`
  for a jointly measurable skew product with `∀ᵐ k ∂ν, μ.map (T k) = μ`.
* `MeasureTheory.integral_integral_skew_product`: the iterated integral identity
  `∫ g, ∫ k, f (k, T k g) ∂ν ∂μ = ∫ k, ∫ g, f (k, g) ∂μ ∂ν`.

## Provenance

Adapted from `New.sq_lintegral_le`, `MeasureTheory.MeasurePreserving.integral_integral_comp`,
`New.integrable_integral_skew_product`, and `New.integral_integral_skew_product` in
`grh/src/Lib/General/Measure/IdempotentKernel.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), weakened to `∀ᵐ k ∂ν, μ.map (T k) = μ`
and `∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x`.
-/

public section

namespace MeasureTheory

open ENNReal

section LIntegralCauchySchwarz

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- **Cauchy–Schwarz inequality for lower Lebesgue integrals.** If `f` and `g` are a.e. measurable
and `h x ^ 2 ≤ f x * g x` almost everywhere, then `(∫⁻ h) ^ 2 ≤ (∫⁻ f) * (∫⁻ g)`. -/
theorem sq_lintegral_le {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_sq : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  have h_sq_iff (a b c : ℝ≥0∞) : a ^ 2 ≤ b * c ↔ a ≤ b ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹ := by
    have : Fact ((2 : ℝ) ≠ 0) := ⟨two_ne_zero⟩
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_two,
      ENNReal.le_rpow_inv_iff (by positivity)]
  rw [h_sq_iff]
  calc ∫⁻ x, h x ∂μ
      ≤ ∫⁻ x, f x ^ (2 : ℝ)⁻¹ * g x ^ (2 : ℝ)⁻¹ ∂μ :=
        lintegral_mono_ae (h_sq.mono fun x hx ↦ (h_sq_iff (h x) (f x) (g x)).mp hx)
    _ ≤ (∫⁻ x, f x ∂μ) ^ (2 : ℝ)⁻¹ * (∫⁻ x, g x ∂μ) ^ (2 : ℝ)⁻¹ := by
        simpa [ENNReal.rpow_inv_rpow two_ne_zero, one_div] using
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (hf.pow_const (2 : ℝ)⁻¹) (hg.pow_const (2 : ℝ)⁻¹)

end LIntegralCauchySchwarz

section SkewProduct

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Fubini's theorem along a measure-preserving map out of a product.** If `T : W × Z → Y`
carries `ν.prod μ` to `ρ` and `f : Y → X` is `ρ`-integrable, then
`∫ k, ∫ g, f (T (k, g)) ∂μ ∂ν = ∫ y, f y ∂ρ`. -/
theorem MeasurePreserving.integral_integral_comp {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {T : W × Z → Y} {f : Y → X} (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ y : Y, f y ∂ρ :=
  calc ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν
      = ∫ z : W × Z, f (T z) ∂(ν.prod μ) :=
        (integral_prod (f ∘ T) (hT.integrable_comp_of_integrable hf)).symm
    _ = ∫ y : Y, f y ∂ρ := by
        rw [← hT.map_eq, integral_map hT.measurable.aemeasurable
          (hT.map_eq.symm ▸ hf.aestronglyMeasurable)]

/-- **Integrability of a skew-product partial integral.** Let `μ` and `ν` be s-finite, `T` jointly
measurable with `μ.map (T k) = μ` for `ν`-a.e. `k`, and `f` integrable for `ν.prod μ`. Then
`g ↦ ∫ k, f (k, T k g) ∂ν` is `μ`-integrable. -/
theorem integrable_integral_skew_product {T : W → Z → Z}
    (hT_map : ∀ᵐ k ∂ν, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ := by
  have h_preserving :
      MeasurePreserving (fun p : W × Z ↦ (p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hT hT_map
  exact (h_preserving.integrable_comp_of_integrable hf).integral_prod_right

/-- **Fubini's theorem for a skew-product substitution.** Let `μ` and `ν` be s-finite, `T` jointly
measurable with `μ.map (T k) = μ` for `ν`-a.e. `k`, and `f` integrable for `ν.prod μ`. Then
`∫ g, ∫ k, f (k, T k g) ∂ν ∂μ = ∫ k, ∫ g, f (k, g) ∂μ ∂ν`. -/
theorem integral_integral_skew_product {T : W → Z → Z}
    (hT_map : ∀ᵐ k ∂ν, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν := by
  have h_preserving :
      MeasurePreserving (fun p : W × Z ↦ (p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hT hT_map
  calc ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ
      = ∫ k : W, ∫ g : Z, f (k, T k g) ∂μ ∂ν :=
        integral_integral_swap (h_preserving.integrable_comp_of_integrable hf).swap
    _ = ∫ p : W × Z, f p ∂(ν.prod μ) := h_preserving.integral_integral_comp hf
    _ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν := integral_prod f hf

end SkewProduct

end MeasureTheory
