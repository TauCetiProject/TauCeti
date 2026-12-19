/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of spliced curves

A function spliced at `τ` can be integrated on either side without a matching condition at `τ`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {F₁ F₂ : ℝ → E} {t τ T : ℝ}

/-- An interval integral ending at the splice uses only the first integrand. -/
theorem integral_piecewise_Iio_left [NormedSpace ℝ E] (htτ : t ≤ τ) :
    ∫ s in t..τ, (Iio τ).piecewise F₁ F₂ s = ∫ s in t..τ, F₁ s :=
  intervalIntegral.integral_congr_Ioo_of_le htτ fun _ hr ↦ piecewise_eq_of_mem _ _ _ hr.2

/-- An interval integral starting at the splice uses only the second integrand. -/
theorem integral_piecewise_Iio_right [NormedSpace ℝ E] (hτT : τ ≤ T) :
    ∫ s in τ..T, (Iio τ).piecewise F₁ F₂ s = ∫ s in τ..T, F₂ s :=
  intervalIntegral.integral_congr_Ioo_of_le hτT fun _ hr ↦
    piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hr.1.le)

/-- Splicing integrable functions at `τ` preserves integrability on `[t, T]`. -/
theorem integrableOn_piecewise_Iio {μ : Measure ℝ} (h₁ : IntegrableOn F₁ (Icc t T) μ)
    (h₂ : IntegrableOn F₂ (Icc τ T) μ) : IntegrableOn ((Iio τ).piecewise F₁ F₂) (Icc t T) μ := by
  apply Integrable.piecewise measurableSet_Iio.nullMeasurableSet
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
    exact h₁.mono_set inter_subset_right
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio.compl]
    exact h₂.mono_set fun r hr ↦ ⟨notMem_Iio.1 hr.1, hr.2.2⟩

end TauCeti
