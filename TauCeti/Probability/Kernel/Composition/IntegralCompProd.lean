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
# Bochner integrals against the composition-product of a measure and a kernel

This file provides measure-level Bochner integrability for the composition-product `μ ⊗ₘ κ` of an
s-finite measure `μ : Measure α` and an s-finite kernel `κ : Kernel α β`, complementing Mathlib's
`Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean`, and the change of measure in the
first coordinate: for s-finite `μ` and σ-finite `ν` with `ν ≪ μ` and a Lebesgue decomposition of
`ν` with respect to `μ` (automatic for σ-finite `μ`), and every function `f`,
`∫ f d(ν ⊗ₘ κ) = ∫ (dν/dμ)(x) • f(x, y) d(μ ⊗ₘ κ)`, with no integrability assumption.

## Main statements

* `MeasureTheory.Integrable.integral_measure_compProd`: if `f : α × β → E` is integrable with
  respect to `μ ⊗ₘ κ`, then `a ↦ ∫ b, f (a, b) ∂κ a` is integrable with respect to `μ`.
* `MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_smul`,
  `MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_mul`: the change of measure
  `∫ f d(ν ⊗ₘ κ) = ∫ (dν/dμ)(x) • f(x, y) d(μ ⊗ₘ κ)` for `ν ≪ μ`, for Banach-space-valued and
  for real-valued `f`.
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
    ae_compProd_of_ae_ae (measurableSet_lt hm measurable_const)
      ((rnDeriv_lt_top ν μ).mono fun _ hx ↦ .of_forall fun _ ↦ hx)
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

end MeasureTheory.Measure
