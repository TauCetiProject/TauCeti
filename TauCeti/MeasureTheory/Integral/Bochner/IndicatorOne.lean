/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Comparing the mass of a set with the integral of a function

A real integrable function that dominates the indicator of a set `s` has integral at least the
mass of `s`, and one that is dominated by the indicator of a set of finite measure has integral at
most its mass. Neither comparison asks the set to be measurable.

## Main results

* `MeasureTheory.Measure.measureReal_le_integral_of_indicator_le`: `μ s ≤ ∫ g dμ` when
  `1_s ≤ g`.
* `MeasureTheory.Measure.integral_le_measureReal_of_le_indicator`: `∫ g dμ ≤ μ s` when
  `g ≤ 1_s` and `μ s < ∞`, for any `g`.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- An integrable function dominating the indicator of a set has integral at least the mass of the
set. -/
theorem measureReal_le_integral_of_indicator_le (μ : Measure α) {s : Set α} {g : α → ℝ}
    (hg : Integrable g μ) (h : ∀ x, s.indicator (1 : α → ℝ) x ≤ g x) :
    μ.real s ≤ ∫ x, g x ∂μ := by
  have hg0 : 0 ≤ᵐ[μ] g :=
    ae_of_all _ fun x ↦ (indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (h x)
  have hsub : s ⊆ {x | 1 ≤ ENNReal.ofReal (g x)} := fun x hx ↦
    ENNReal.one_le_ofReal.2 (by simpa [hx] using h x)
  have hle : μ s ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg hg0]
    exact (measure_mono hsub).trans
      (by simpa using mul_meas_ge_le_lintegral₀ hg.aemeasurable.ennreal_ofReal 1)
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hg0) hle

/-- A function dominated by the indicator of a set of finite measure has integral at most the mass
of the set. The function need not be integrable: otherwise its integral is `0`. -/
theorem integral_le_measureReal_of_le_indicator (μ : Measure α) {s : Set α} (hs : μ s ≠ ⊤)
    {g : α → ℝ} (h : ∀ x, g x ≤ s.indicator (1 : α → ℝ) x) :
    ∫ x, g x ∂μ ≤ μ.real s := by
  by_cases hg : Integrable g μ
  · have ht : MeasurableSet (toMeasurable μ s) := measurableSet_toMeasurable μ s
    have hti : Integrable ((toMeasurable μ s).indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff ht).2
        (integrableOn_const (by rwa [measure_toMeasurable]) (C := (1 : ℝ)))
    calc ∫ x, g x ∂μ ≤ ∫ x, (toMeasurable μ s).indicator (1 : α → ℝ) x ∂μ :=
          integral_mono hg hti fun x ↦
            (h x).trans (indicator_le_indicator_of_subset (subset_toMeasurable μ s)
              (fun _ ↦ zero_le_one) x)
      _ = μ.real s := by rw [integral_indicator_one ht, measureReal_def, measureReal_def,
          measure_toMeasurable]
  · rw [integral_undef hg]
    exact measureReal_nonneg

end MeasureTheory.Measure
