/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MeanInequalities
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
* `MeasureTheory.Measure.setLIntegral_compProd_comp_fst_le`: if `κ a V ≤ M` for all `a`, the
  integral of `F (p.1)` over `s ×ˢ V` against `μ ⊗ₘ κ` is at most `M` times that of `F` over `s`.
* `MeasureTheory.Measure.lintegral_eNorm_integral_kernel_sq_le`: **Cauchy–Schwarz in the fibres**;
  if `κ a V ≤ M` for all `a` and `f (a, b) = 0` for `b ∉ V`, then
  `∫ ‖∫ f (a, b) dκ_a(b)‖² dμ(a) ≤ M · ∫ ‖f‖² d(μ ⊗ₘ κ)`.
* `MeasureTheory.Measure.eNorm_integral_prod_compProd_sq_le`: Cauchy–Schwarz in the first of
  three variables `(y, w, z)` against `(ν × μ) ⊗ₘ η`, for `f` vanishing unless `y ∈ S`.

## Provenance

The last three results are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`,
file `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean` (`New.Floors.setLIntegral_comp_fst_le`,
`New.Floors.lintegral_enorm_integral_kernel_sq_le`,
`New.Floors.enorm_integral_prod_compProd_sq_le`), for functions with values in any real normed
space; grh-lean's `New.Floors.integrable_integral_kernel` is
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

/-- If each measure `κ a` gives mass at most `M` to `V`, the integral of a function of the first
variable over `s ×ˢ V` against `μ ⊗ₘ κ` is at most `M` times its integral over `s`. -/
theorem setLIntegral_compProd_comp_fst_le {s : Set α} {F : α → ℝ≥0∞} (hs : MeasurableSet s)
    (hV : MeasurableSet V) (hκ : ∀ a, κ a V ≤ M) (hF : Measurable F) :
    ∫⁻ p in s ×ˢ V, F p.1 ∂μ ⊗ₘ κ ≤ M * ∫⁻ a in s, F a ∂μ := by
  rw [Measure.setLIntegral_compProd (by fun_prop) hs hV, ← lintegral_const_mul M hF]
  refine lintegral_mono fun a ↦ ?_
  dsimp only
  rw [setLIntegral_const, mul_comm]
  exact mul_le_mul_left (hκ a) _

/-- **Cauchy–Schwarz in the fibres** of a kernel. If each measure `κ a` gives mass at most `M` to
`V` and `f (a, b) = 0` for `b ∉ V`, then integrating over the fibres multiplies the square norm by
at most `M`: `∫ ‖∫ f (a, b) dκ_a(b)‖² dμ(a) ≤ M · ∫ ‖f‖² d(μ ⊗ₘ κ)`. -/
theorem lintegral_eNorm_integral_kernel_sq_le {f : α × β → E} (hf : StronglyMeasurable f)
    (hfV : ∀ a, ∀ b ∉ V, f (a, b) = 0) (hκ : ∀ a, κ a V ≤ M) :
    ∫⁻ a, ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ∂μ ≤ M * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ ⊗ₘ κ := by
  have hm : Measurable fun p ↦ ‖f p‖ₑ ^ 2 := hf.eNorm.pow_const 2
  rw [Measure.lintegral_compProd hm, ← lintegral_const_mul M hm.lintegral_kernel_prod_right']
  refine lintegral_mono fun a ↦ ?_
  calc ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ≤ κ a V * ∫⁻ b in V, ‖f (a, b)‖ₑ ^ 2 ∂κ a :=
        eNorm_integral_sq_le_of_support_subset fun b hb ↦ by_contra fun hbV ↦ hb (hfV a b hbV)
    _ ≤ M * ∫⁻ b, ‖f (a, b)‖ₑ ^ 2 ∂κ a := mul_le_mul' (hκ a) (setLIntegral_le_lintegral _ _)

/-- **Cauchy–Schwarz in the first of three variables** `(y, a, b)`. If `f` vanishes unless `y ∈ S`,
the square norm of its integral against `(ν × μ) ⊗ₘ η` is at most `ν S` times the integral over
`y` of the square norm of its integral over `a` and `b`. -/
theorem eNorm_integral_prod_compProd_sq_le {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [SFinite ν] {η : Kernel (γ × α) β} [IsSFiniteKernel η] {f : (γ × α) × β → E} {S : Set γ}
    (hfS : ∀ p, p.1.1 ∉ S → f p = 0) :
    ‖∫ p, f p ∂(ν.prod μ) ⊗ₘ η‖ₑ ^ 2 ≤
      ν S * ∫⁻ y, ‖∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ‖ₑ ^ 2 ∂ν := by
  by_cases hf : Integrable f ((ν.prod μ) ⊗ₘ η)
  swap
  · simp [integral_undef hf]
  have h_fibre := hf.integral_measure_compProd
  have h_supp : Function.support (fun y ↦ ∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ) ⊆ S := by
    intro y hy
    by_contra hyS
    have h0 (a : α) (b : β) : f ((y, a), b) = 0 := hfS _ hyS
    exact hy (by simp [h0])
  rw [Measure.integral_compProd hf, integral_prod _ h_fibre]
  grw [eNorm_integral_sq_le_of_support_subset h_supp, setLIntegral_le_lintegral]

end MeasureTheory.Measure
