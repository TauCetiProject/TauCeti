/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bochner integrals against the composition-product of a measure and a kernel

This file provides measure-level Bochner integrability for the composition-product `μ ⊗ₘ κ` of an
s-finite measure `μ : Measure α` and an s-finite kernel `κ : Kernel α β`, complementing Mathlib's
`Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean`, the change of measure in the
first coordinate, and the Cauchy–Schwarz inequality in the fibres of a kernel whose measures give
bounded mass to a set `V`. The change of measure is for s-finite `μ` and σ-finite `ν` with `ν ≪ μ`
and a Lebesgue decomposition of `ν` with respect to `μ` (automatic for σ-finite `μ`): for every
function `f`, `∫ f d(ν ⊗ₘ κ) = ∫ (dν/dμ)(x) • f(x, y) d(μ ⊗ₘ κ)`, with no integrability assumption.

## Main statements

* `MeasureTheory.Integrable.integral_measure_compProd`: if `f : α × β → E` is integrable with
  respect to `μ ⊗ₘ κ`, then `a ↦ ∫ b, f (a, b) ∂κ a` is integrable with respect to `μ`.
* `MeasureTheory.Measure.setAverage_preimage_fst`: if `κ` disintegrates `ρ` over its first marginal,
  the average over `Prod.fst ⁻¹' s` of a function `f` integrable there, with `s` measurable, is the
  average over `s` of its fibre integrals.
* `MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_smul`,
  `MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_mul`: the change of measure
  `∫ f d(ν ⊗ₘ κ) = ∫ (dν/dμ)(x) • f(x, y) d(μ ⊗ₘ κ)` for `ν ≪ μ`, for Banach-space-valued and
  for real-valued `f`.
* `MeasureTheory.Measure.AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_smul`,
  `MeasureTheory.Measure.AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_mul`
  give the change of measure on a countable base using ratios of singleton masses.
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
open scoped ENNReal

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

/-- If `κ` disintegrates `ρ` over its first marginal, then for `f` integrable over the pairs with
first coordinate in the measurable set `s`, the average of `f` over these pairs is the average over
`s`, for the first marginal, of the fibre integrals of `f`. -/
theorem setAverage_preimage_fst {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : Measure (α × β)} {κ : Kernel α β}
    (hκ : ρ.fst ⊗ₘ κ = ρ) {s : Set α} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f (Prod.fst ⁻¹' s) ρ) :
    ⨍ p in Prod.fst ⁻¹' s, f p ∂ρ = ⨍ x in s, ∫ y, f (x, y) ∂κ x ∂ρ.fst := by
  by_cases hρ : SFinite ρ.fst
  swap
  · rw [compProd_of_not_sfinite _ _ hρ] at hκ
    simp [← hκ]
  by_cases hκs : IsSFiniteKernel κ
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hκs] at hκ
    simp [← hκ]
  have h := setIntegral_compProd (μ := ρ.fst) (κ := κ) hs MeasurableSet.univ (f := f)
    (by rwa [hκ, Set.prod_univ])
  rw [hκ, Set.prod_univ] at h
  simp only [Measure.restrict_univ] at h
  rw [setAverage_eq, setAverage_eq, h, measureReal_def, measureReal_def, fst_apply hs]

/-- **Change of measure in the first coordinate of a composition-product (covariate shift).** If
an s-finite law `μ` and a σ-finite law `ν` of the first coordinate share the kernel `κ`, `ν` has a
Lebesgue decomposition with respect to `μ` (as it does when `μ` is σ-finite) and `ν ≪ μ`, then for
every function `f` with values in a real Banach space the integral against `ν ⊗ₘ κ` is the
integral against `μ ⊗ₘ κ` weighted by the Radon–Nikodym derivative `dν/dμ` of the first
coordinate. No integrability is needed: when `f` is not integrable against `ν ⊗ₘ κ`, both sides
are `0`; when `κ` is not s-finite, both composition-products are `0`. -/
theorem integral_compProd_eq_integral_rnDeriv_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ ν : Measure α)
    [SFinite μ] [SigmaFinite ν] [ν.HaveLebesgueDecomposition μ] (κ : Kernel α β) (hac : ν ≪ μ)
    (f : α × β → E) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.rnDeriv μ z.1).toReal • f z ∂(μ ⊗ₘ κ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  have hm : Measurable fun z : α × β ↦ ν.rnDeriv μ z.1 :=
    (measurable_rnDeriv ν μ).comp measurable_fst
  have hlt : ∀ᵐ z ∂(μ ⊗ₘ κ), ν.rnDeriv μ z.1 < ∞ :=
    ae_compProd_of_ae_fst κ (measurableSet_lt (measurable_rnDeriv ν μ) measurable_const)
      (rnDeriv_lt_top ν μ)
  conv_lhs => rw [← withDensity_rnDeriv_eq ν μ hac]
  rw [withDensity_compProd (measurable_rnDeriv ν μ),
    integral_withDensity_eq_integral_toReal_smul hm hlt]

/-- **Change of measure in the first coordinate of a composition-product**, for a real-valued `f`:
if `μ` is s-finite, `ν` is σ-finite with a Lebesgue decomposition with respect to `μ` and `ν ≪ μ`,
then `∫ f d(ν ⊗ₘ κ) = ∫ (dν/dμ)(x) f(x, y) d(μ ⊗ₘ κ)`,
the real case of `MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_smul`. -/
theorem integral_compProd_eq_integral_rnDeriv_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ ν : Measure α) [SFinite μ] [SigmaFinite ν]
    [ν.HaveLebesgueDecomposition μ] (κ : Kernel α β) (hac : ν ≪ μ) (f : α × β → ℝ) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.rnDeriv μ z.1).toReal * f z ∂(μ ⊗ₘ κ) :=
  integral_compProd_eq_integral_rnDeriv_smul μ ν κ hac f

/-- For σ-finite measures `ν ≪ μ` on a countable base with measurable singletons, the integral
against `ν ⊗ₘ κ` equals the integral against `μ ⊗ₘ κ` weighted by the ratio of singleton masses.
Both sides vanish when `f` is not integrable against `ν ⊗ₘ κ`. -/
theorem AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_smul
    {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] {κ : Kernel α β} [Countable α]
    (hac : ν ≪ μ) (f : α × β → E) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.real {z.1} / μ.real {z.1}) • f z ∂(μ ⊗ₘ κ) := by
  rw [integral_compProd_eq_integral_rnDeriv_smul μ ν κ hac f]
  refine integral_congr_ae (ae_compProd_of_ae_fst κ
    (p := fun j ↦ (ν.rnDeriv μ j).toReal = ν.real {j} / μ.real {j})
    (Set.to_countable _).measurableSet ?_ |>.mono fun z hz ↦ congrArg (· • f z) hz)
  refine ae_iff_of_countable.mpr fun j hj ↦ ?_
  rw [rnDeriv_eq_measure_singleton_div hj measure_singleton_lt_top.ne, ENNReal.toReal_div,
    measureReal_def, measureReal_def]

/-- Real-valued change of measure on a countable base by ratios of singleton masses. -/
theorem AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_mul
    {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] {κ : Kernel α β} [Countable α]
    (hac : ν ≪ μ) (f : α × β → ℝ) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.real {z.1} / μ.real {z.1}) * f z ∂(μ ⊗ₘ κ) :=
  hac.integral_compProd_eq_integral_measureReal_div_smul f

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
