/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Exchanging an interval integral with an integral of a continuous function

Mathlib's `MeasureTheory.intervalIntegral_integral_swap` exchanges an interval integral with a
Bochner integral of a jointly integrable function. For a jointly continuous integrand that vanishes
off a fixed compact set in the second variable, joint integrability is automatic.

## Main results

* `TauCeti.intervalIntegral_integral_swap_of_continuous`: the exchange for such an integrand.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integrals `∫ t in a..b, ∫ y, φ t y` of a jointly continuous function `φ` may be exchanged
if `φ t` vanishes off a fixed compact set for every `t` between `a` and `b`. -/
theorem intervalIntegral_integral_swap_of_continuous {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace (Y × ℝ)] {μ : Measure Y}
    [SFinite μ] [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → Y → E} (hφ : Continuous (Function.uncurry φ)) {a b : ℝ} {K : Set Y} (hK : IsCompact K)
    (h : ∀ t ∈ uIcc a b, ∀ y ∉ K, φ t y = 0) :
    ∫ t in a..b, ∫ y, φ t y ∂μ = ∫ y, (∫ t in a..b, φ t y) ∂μ := by
  have hi : Integrable (fun p : Y × ℝ ↦ φ p.2 p.1) (μ.prod (volume.restrict (uIcc a b))) :=
    integrable_prod_restrict_of_continuous (hφ.comp continuous_swap) hK isCompact_uIcc
      fun y t ht hy ↦ h t ht y hy
  exact intervalIntegral_integral_swap (hi.swap.mono_measure
    (Measure.prod_mono (Measure.restrict_mono uIoc_subset_uIcc le_rfl) le_rfl))

end TauCeti
