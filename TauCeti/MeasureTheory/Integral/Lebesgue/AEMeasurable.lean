/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Integral formulas for almost everywhere measurable functions

A formula `∫⁻ x, f x ∂μ = Φ f`, such as a change of variables followed by Tonelli's theorem, is
usually proved for measurable `f`. If `Φ f` is monotone in `f`, then the formula holds for all
almost everywhere measurable `f`.

## Main results

* `AEMeasurable.lintegral_eq_of_monotone`: the extension of such a formula from measurable to
  almost everywhere measurable functions.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- If `∫⁻ x, g x ∂μ = Φ g` for every measurable `g : α → ℝ≥0∞`, and `Φ` is monotone, then the same
formula holds for every almost everywhere measurable function. -/
theorem AEMeasurable.lintegral_eq_of_monotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {Φ : (α → ℝ≥0∞) → ℝ≥0∞} (hΦ : Monotone Φ)
    (h : ∀ g, Measurable g → ∫⁻ x, g x ∂μ = Φ g) : ∫⁻ x, f x ∂μ = Φ f := by
  -- `f` lies between two measurable functions with the same integral
  obtain ⟨l, hl, hlf, hfl⟩ := exists_measurable_le_lintegral_eq μ f
  obtain ⟨u, hu, hfu, hfu'⟩ := hf.exists_measurable_ge_ae_eq_of_ae_le (f := f) .rfl
    (measurable_const (a := ∞)) fun _ ↦ le_top
  refine le_antisymm ?_ ?_
  · rw [hfl, h l hl]
    exact hΦ hlf
  · rw [lintegral_congr_ae hfu', h u hu]
    exact hΦ hfu
