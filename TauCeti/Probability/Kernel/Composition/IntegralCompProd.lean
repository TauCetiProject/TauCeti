/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bochner integrability against the composition-product of a measure and a kernel

This file provides measure-level Bochner integrability for the composition-product `μ ⊗ₘ κ` of an
s-finite measure `μ : Measure α` and an s-finite kernel `κ : Kernel α β`, complementing Mathlib's
`Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean`.

## Main statements

* `MeasureTheory.Integrable.integral_measure_compProd`: if `f : α × β → E` is integrable with
  respect to `μ ⊗ₘ κ`, then `a ↦ ∫ b, f (a, b) ∂κ a` is integrable with respect to `μ`.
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

/-- **Change of measure in the first coordinate of a composition-product (covariate shift).** If
two σ-finite laws `μ` and `ν` of the first coordinate share the kernel `κ` and `ν ≪ μ`, then for
every function `f` the integral against `ν ⊗ₘ κ` is the integral against `μ ⊗ₘ κ` weighted by the
Radon–Nikodym derivative `dν/dμ` of the first coordinate. No integrability is needed: when `f`
is not integrable against `ν ⊗ₘ κ`, both sides are `0`; when `κ` is not s-finite, both
composition-products are `0`. -/
theorem integral_compProd_eq_integral_rnDeriv_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] (κ : Kernel α β)
    (hac : ν ≪ μ) (f : α × β → ℝ) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.rnDeriv μ z.1).toReal * f z ∂(μ ⊗ₘ κ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  have hm : Measurable fun z : α × β ↦ ν.rnDeriv μ z.1 :=
    (measurable_rnDeriv ν μ).comp measurable_fst
  have hlt : ∀ᵐ z ∂(μ ⊗ₘ κ), ν.rnDeriv μ z.1 < ∞ :=
    ae_compProd_of_ae_ae (measurableSet_lt hm measurable_const)
      ((rnDeriv_lt_top ν μ).mono fun _ hx ↦ .of_forall fun _ ↦ hx)
  conv_lhs => rw [← withDensity_rnDeriv_eq ν μ hac]
  rw [withDensity_compProd (measurable_rnDeriv ν μ),
    integral_withDensity_eq_integral_toReal_smul hm hlt]
  simp only [smul_eq_mul]

end MeasureTheory.Measure
