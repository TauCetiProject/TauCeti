/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weights measurable for a sub-σ-algebra

Let `m ≤ m0` be a sub-σ-algebra. If `μ` is σ-finite on `m`, there is an everywhere positive
`m`-measurable weight with arbitrarily small integral
(`MeasureTheory.exists_pos_lintegral_lt_of_sigmaFinite_trim`), and weighting `μ` by a finite
`m`-measurable density keeps it σ-finite on `m`
(`MeasureTheory.Measure.sigmaFinite_trim_withDensity`).

A measure is absolutely continuous with respect to itself weighted by an almost everywhere
positive density in `ℝ≥0` (`MeasureTheory.absolutelyContinuous_withDensity_coe`), so such a weight
keeps the null sets.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {m m0 : MeasurableSpace α}

/-- A measure is absolutely continuous with respect to itself weighted by an almost everywhere
positive density in `ℝ≥0`. -/
theorem absolutelyContinuous_withDensity_coe {μ : Measure α} {ρ : α → ℝ≥0}
    (hρ : AEMeasurable ρ μ) (hpos : ∀ᵐ x ∂μ, 0 < ρ x) :
    μ ≪ μ.withDensity fun x ↦ (ρ x : ℝ≥0∞) :=
  withDensity_absolutelyContinuous' hρ.coe_nnreal_ennreal
    (hpos.mono fun _ hx ↦ ENNReal.coe_ne_zero.2 hx.ne')

/-- If `μ` is σ-finite on a sub-σ-algebra `m`, there is an everywhere positive `m`-measurable
function with arbitrarily small integral. -/
theorem exists_pos_lintegral_lt_of_sigmaFinite_trim (hm : m ≤ m0) (μ : Measure α)
    [SigmaFinite (μ.trim hm)] {ε : ℝ≥0∞} (ε0 : ε ≠ 0) :
    ∃ w : α → ℝ≥0, (∀ x, 0 < w x) ∧ Measurable[m] w ∧ ∫⁻ x, w x ∂μ < ε := by
  obtain ⟨w, hpos, hmeas, hlt⟩ :=
    @exists_pos_lintegral_lt_of_sigmaFinite α m (μ.trim hm) _ ε ε0
  refine ⟨w, hpos, hmeas, ?_⟩
  rwa [← lintegral_trim hm hmeas.coe_nnreal_ennreal]

/-- An `m`-measurable finite density preserves σ-finiteness on `m`. -/
theorem Measure.sigmaFinite_trim_withDensity {hm : m ≤ m0} {μ : Measure α}
    [SigmaFinite (μ.trim hm)] {ρ : α → ℝ≥0} (hρm : Measurable[m] ρ) :
    SigmaFinite ((μ.withDensity fun x ↦ ρ x).trim hm) := by
  rw [trim_withDensity hm hρm.coe_nnreal_ennreal]
  infer_instance

end MeasureTheory
