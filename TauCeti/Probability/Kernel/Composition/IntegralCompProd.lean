/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bochner integrals against the composition-product of a measure and a kernel

This file provides measure-level Bochner integrability for the composition-product `μ ⊗ₘ κ` of an
s-finite measure `μ : Measure α` and an s-finite kernel `κ : Kernel α β`, complementing Mathlib's
`Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean`, and the Cauchy–Schwarz inequality
in the fibres of a kernel whose measures give bounded mass to a set `V`.

## Main statements

* `MeasureTheory.Integrable.integral_measure_compProd`: if `f : α × β → E` is integrable with
  respect to `μ ⊗ₘ κ`, then `a ↦ ∫ b, f (a, b) ∂κ a` is integrable with respect to `μ`.
* `MeasureTheory.Measure.lintegral_eNorm_integral_kernel_sq_le`: **Cauchy–Schwarz in the fibres**;
  if `‖f‖²` is measurable, `κ a V ≤ M` and `f (a, b) = 0` for `b ∉ V` almost everywhere, then
  `∫ ‖∫ f (a, b) dκ_a(b)‖² dμ(a) ≤ M · ∫ ‖f‖² d(μ ⊗ₘ κ)`.
* `MeasureTheory.Measure.eNorm_integral_prod_compProd_sq_le`: Cauchy–Schwarz in the first of
  three variables `(y, a, b)` against `(ν × μ) ⊗ₘ η`, for `f` vanishing a.e. unless `y ∈ S`.

## Provenance

The last two results are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`,
file `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean`
(`New.Floors.lintegral_enorm_integral_kernel_sq_le`,
`New.Floors.enorm_integral_prod_compProd_sq_le`), for functions with values in any real normed
space and with almost-everywhere hypotheses; grh-lean's `New.Floors.integrable_integral_kernel` is
`MeasureTheory.Integrable.integral_measure_compProd`.
-/

public section

noncomputable section

open ProbabilityTheory

namespace MeasureTheory.Integrable

/-- If `f` is integrable with respect to `μ ⊗ₘ κ`, then the fiberwise integral
`a ↦ ∫ b, f (a, b) ∂κ a` is integrable with respect to `μ`.

This is the measure-level counterpart of Mathlib's `MeasureTheory.Integrable.integral_compProd`. -/
theorem integral_measure_compProd {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ] {κ : Kernel α β}
    [IsSFiniteKernel κ] {f : α × β → E} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun a ↦ ∫ b, f (a, b) ∂κ a) μ := by
  rw [← Kernel.const_compProd_prodMkLeft_apply Unit μ κ ()] at hf
  simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using hf.integral_compProd

end MeasureTheory.Integrable

namespace MeasureTheory.Measure

open scoped ENNReal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
  {V : Set β} {M : ℝ≥0∞}

/-- **Cauchy–Schwarz in the fibres** of a kernel. Let `‖f‖²` be measurable. If almost every
measure `κ a` gives mass at most `M` to `V` and `f (a, b) = 0` for almost every `(a, b)` with
`b ∉ V`, then integrating over the fibres multiplies the square norm by at most `M`:
`∫ ‖∫ f (a, b) dκ_a(b)‖² dμ(a) ≤ M · ∫ ‖f‖² d(μ ⊗ₘ κ)`. -/
theorem lintegral_eNorm_integral_kernel_sq_le {f : α × β → E}
    (hf : Measurable fun p ↦ ‖f p‖ₑ ^ 2) (hfV : ∀ᵐ p ∂μ ⊗ₘ κ, p.2 ∉ V → f p = 0)
    (hκ : ∀ᵐ a ∂μ, κ a V ≤ M) :
    ∫⁻ a, ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ∂μ ≤ M * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ ⊗ₘ κ := by
  rw [Measure.lintegral_compProd hf, ← lintegral_const_mul M hf.lintegral_kernel_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hκ, Measure.ae_ae_of_ae_compProd hfV] with a hκa hfa
  calc ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ≤ κ a V * ∫⁻ b in V, ‖f (a, b)‖ₑ ^ 2 ∂κ a :=
        TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero hfa
    _ ≤ M * ∫⁻ b, ‖f (a, b)‖ₑ ^ 2 ∂κ a := mul_le_mul' hκa (setLIntegral_le_lintegral _ _)

/-- **Cauchy–Schwarz in the first of three variables** `(y, a, b)`. If `f` vanishes almost
everywhere unless `y ∈ S`, the square norm of its integral against `(ν × μ) ⊗ₘ η` is at most
`ν S` times the integral over `y` of the square norm of its integral over `a` and `b`. -/
theorem eNorm_integral_prod_compProd_sq_le {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [SFinite ν] {η : Kernel (γ × α) β} [IsSFiniteKernel η] {f : (γ × α) × β → E} {S : Set γ}
    (hfS : ∀ᵐ p ∂(ν.prod μ) ⊗ₘ η, p.1.1 ∉ S → f p = 0) :
    ‖∫ p, f p ∂(ν.prod μ) ⊗ₘ η‖ₑ ^ 2 ≤
      ν S * ∫⁻ y, ‖∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ‖ₑ ^ 2 ∂ν := by
  by_cases hf : Integrable f ((ν.prod μ) ⊗ₘ η)
  swap
  · simp [integral_undef hf]
  have h_supp : ∀ᵐ y ∂ν, y ∉ S → ∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ = 0 := by
    filter_upwards [ae_ae_of_ae_prod (Measure.ae_ae_of_ae_compProd hfS)] with y hy hyS
    exact integral_eq_zero_of_ae (hy.mono fun a ha ↦ integral_eq_zero_of_ae
      (ha.mono fun b hb ↦ hb hyS))
  rw [Measure.integral_compProd hf, integral_prod _ hf.integral_measure_compProd]
  grw [TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero h_supp,
    setLIntegral_le_lintegral]

end MeasureTheory.Measure
