/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Composition-products of kernels with densities

Let `μ` and `ν` be s-finite measures and let `κ` be an s-finite kernel such that `κ x` has the
density `f x` with respect to `ν` for `μ`-almost every `x`. If `f` is almost everywhere measurable
in both variables, then `μ ⊗ₘ κ` has the density `f` with respect to `μ.prod ν`
(`MeasureTheory.Measure.compProd_eq_withDensity_prod`).

Mathlib's `MeasureTheory.Measure.compProd_withDensity` treats kernels of the form
`κ.withDensity f`, for `f` measurable. Here the density need only describe almost every law `κ x`.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Let `μ` and `ν` be s-finite measures and let `κ` be an s-finite kernel. If `κ x` has the density
`f x` with respect to `ν` for `μ`-almost every `x`, where `f` is almost everywhere measurable in
both variables, then the composition-product `μ ⊗ₘ κ` has the density `f` with respect to the
product measure `μ.prod ν`. -/
theorem compProd_eq_withDensity_prod {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν))
    (hκ : ∀ᵐ x ∂μ, κ x = ν.withDensity (f x)) :
    μ ⊗ₘ κ = (μ.prod ν).withDensity (Function.uncurry f) := by
  ext s hs
  rw [compProd_apply hs, withDensity_prod_apply hf hs]
  refine lintegral_congr_ae (hκ.mono fun x hx ↦ ?_)
  simp only [hx, withDensity_apply _ (measurable_prodMk_left hs), Function.uncurry_apply_pair]

end MeasureTheory.Measure
