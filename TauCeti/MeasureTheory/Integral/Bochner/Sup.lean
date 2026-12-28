/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of truncated suprema

`MeasureTheory.integrable_max_ciSup_const` controls a real supremum truncated from below
using the extended nonnegative supremum of the positive parts.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- On a finite measure space, an a.e. measurable real supremum truncated below at any constant
is integrable if the supremum of the positive parts has finite integral. The family need
neither be countable nor pointwise bounded. -/
theorem integrable_max_ciSup_const {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → ℝ} (hm : AEMeasurable (fun x ↦ ⨆ i, f i x) μ)
    (hfin : ∫⁻ x, ⨆ i, ENNReal.ofReal (f i x) ∂μ < ⊤) (c : ℝ) :
    Integrable (fun x ↦ max (⨆ i, f i x) c) μ := by
  have hpos : Integrable (fun x ↦ max (⨆ i, f i x) 0) μ := by
    refine ⟨(hm.max aemeasurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ le_max_right _ _)).2
        (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin)⟩
    rw [ENNReal.ofReal_max, Pi.zero_apply, ENNReal.ofReal_zero, max_eq_left zero_le]
    by_cases h : (⨆ i, ENNReal.ofReal (f i x)) = ⊤
    · exact h ▸ le_top
    refine ENNReal.ofReal_le_of_le_toReal (Real.iSup_le (fun i ↦ ?_) ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_iff_le_toReal h).1 (le_iSup (fun i ↦ ENNReal.ofReal (f i x)) i)
  exact integrable_of_le_of_le (hm.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    (ae_of_all _ fun _ ↦ max_le_max (le_max_left _ _) le_rfl)
    (integrable_const c) (hpos.sup (integrable_const c))

end MeasureTheory
