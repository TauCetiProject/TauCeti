/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Detection of continuous functions by integrable test functions

Every nonzero continuous scalar function pairs nontrivially with some integrable function
for a measure that is locally finite and positive on nonempty open sets.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {G 𝕜 : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [RCLike 𝕜]

/-- A nonzero continuous scalar function is detected by an integrable test function,
even without local compactness. Use its reciprocal on a small open set. -/
theorem Continuous.exists_integrable_integral_mul_ne_zero {φ : G → 𝕜}
    (hφ : Continuous φ) {x : G} (hx : φ x ≠ 0) :
    ∃ f : G → 𝕜, Integrable f μ ∧ ∫ y, f y * φ y ∂μ ≠ 0 := by
  obtain ⟨U, hxU, hU, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  obtain ⟨r, hr, hx'⟩ := exists_between (norm_pos_iff.mpr hx)
  let s := U ∩ {y | r < ‖φ y‖}
  have hs : IsOpen s := hU.inter (isOpen_lt continuous_const hφ.norm)
  have hμs : μ s < ∞ := (measure_mono Set.inter_subset_left).trans_lt hμU
  have hp := hs.measure_pos μ ⟨x, hxU, hx'⟩
  refine ⟨s.indicator fun y ↦ (φ y)⁻¹, ?_, ?_⟩
  · rw [integrable_indicator_iff hs.measurableSet]
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hμs]⟩
    refine (integrable_const r⁻¹).mono' hφ.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    rw [norm_inv]
    exact inv_anti₀ hr hy.2.le
  · have he : ∀ y, s.indicator (fun z ↦ (φ z)⁻¹) y * φ y = s.indicator (fun _ ↦ 1) y := by
      intro y
      by_cases hy : y ∈ s
      · simp [hy, norm_pos_iff.mp (hr.trans hy.2)]
      · simp [hy]
    simp_rw [he]
    rw [integral_indicator hs.measurableSet, setIntegral_const]
    exact smul_ne_zero (ENNReal.toReal_pos hp.ne' hμs.ne).ne' one_ne_zero
