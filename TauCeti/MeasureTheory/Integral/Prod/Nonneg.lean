/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Integrals of nonnegative functions over a product measure

`MeasureTheory.integral_prod` writes the Bochner integral of a function that is integrable for a
product measure as an iterated integral. `MeasureTheory.integral_prod_of_nonneg` is the version for
nonnegative functions. It assumes that the function is almost everywhere strongly measurable for the
product measure, that the inner measure is s-finite, and that almost every section is integrable,
but not that the function itself is integrable. If it is not, then both sides have the value `0`.

The condition on the sections cannot be dropped. For Lebesgue measure on `(0, 1) × (0, ∞)` let
`f (x, y) = exp (-y)` for `1/2 < x` and `f (x, y) = 1` otherwise. Then `f` is not integrable, so the
left side is `0`. The sections with `x ≤ 1/2` contribute `0` to the iterated integral, and the
others contribute `1/2`.
-/

public section

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite ν]

/-- Let `ν` be s-finite, and let `f` be nonnegative and almost everywhere strongly measurable for
`μ.prod ν`. If almost every section of `f` is integrable for `ν`, then the integral of `f` over
`μ.prod ν` is the iterated integral. The function `f` itself need not be integrable. -/
theorem integral_prod_of_nonneg {f : α × β → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hf₀ : 0 ≤ᵐ[μ.prod ν] f) (hsec : ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := by
  by_cases hint : Integrable f (μ.prod ν)
  · exact (TauCeti.integral_integral_eq_integral_prod hint).symm
  rw [integral_undef hint, integral_undef fun h ↦ hint ((integrable_prod_iff hf).2 ⟨hsec, ?_⟩)]
  refine h.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf₀] with x hx
  exact integral_congr_ae (hx.mono fun y hy ↦ (Real.norm_of_nonneg hy).symm)

end MeasureTheory
