/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Detection of scalar functions by integrable test functions

A scalar function bounded away from zero on a set of finite positive measure pairs nontrivially
with some integrable function. So does every nonzero continuous scalar function, for a measure
that is locally finite and positive on nonempty open sets.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- If `φ` is almost everywhere strongly measurable and `‖φ‖` has a positive lower bound on a set
`s` of finite nonzero measure, then there is an integrable `f` with `∫ f φ ∂μ ≠ 0`. The set `s`
need not be measurable. -/
theorem MeasureTheory.AEStronglyMeasurable.exists_integrable_integral_mul_ne_zero
    {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {φ : α → 𝕜}
    (hφ : AEStronglyMeasurable φ μ) {s : Set α} (h0 : μ s ≠ 0) (hfin : μ s ≠ ∞) {r : ℝ}
    (hr : 0 < r) (hle : ∀ y ∈ s, r ≤ ‖φ y‖) :
    ∃ f : α → 𝕜, Integrable f μ ∧ ∫ y, f y * φ y ∂μ ≠ 0 := by
  let t := toMeasurable μ s ∩ {y | r ≤ ‖φ y‖}
  have ht : NullMeasurableSet t μ := (measurableSet_toMeasurable μ s).nullMeasurableSet.inter
    (aestronglyMeasurable_const.nullMeasurableSet_le hφ.norm)
  have hμt : μ t = μ s := le_antisymm
    ((measure_mono Set.inter_subset_left).trans_eq (measure_toMeasurable s))
    (measure_mono (Set.subset_inter (subset_toMeasurable μ s) hle))
  refine ⟨t.indicator fun y ↦ (φ y)⁻¹, ?_, ?_⟩
  · refine (integrable_indicator_iff₀ ht).mpr <|
      Measure.integrableOn_of_bounded (M := r⁻¹) (hμt ▸ hfin) hφ.inv₀ ?_
    filter_upwards [ae_restrict_mem₀ ht] with y hy
    rw [norm_inv]
    exact inv_anti₀ hr hy.2
  · have he : (fun y ↦ t.indicator (fun z ↦ (φ z)⁻¹) y * φ y) = t.indicator fun _ ↦ 1 := by
      ext y
      by_cases hy : y ∈ t
      · simp [hy, norm_pos_iff.mp (hr.trans_le hy.2)]
      · simp [hy]
    rw [he, integral_indicator₀ ht, setIntegral_const, measureReal_def, hμt]
    exact smul_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨h0, hfin⟩) one_ne_zero

variable {G 𝕜 : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [RCLike 𝕜]

/-- If `μ` is locally finite and positive on nonempty open sets, then for every continuous `φ` with
`φ x ≠ 0` at some point there is an integrable `f` with `∫ f φ ∂μ ≠ 0`. Local compactness is not
needed. -/
theorem Continuous.exists_integrable_integral_mul_ne_zero {φ : G → 𝕜}
    (hφ : Continuous φ) {x : G} (hx : φ x ≠ 0) :
    ∃ f : G → 𝕜, Integrable f μ ∧ ∫ y, f y * φ y ∂μ ≠ 0 := by
  obtain ⟨U, hxU, hU, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  obtain ⟨r, hr, hx'⟩ := exists_between (norm_pos_iff.mpr hx)
  have hs : IsOpen (U ∩ {y | r < ‖φ y‖}) := hU.inter (isOpen_lt continuous_const hφ.norm)
  exact hφ.measurable.aestronglyMeasurable.exists_integrable_integral_mul_ne_zero
    (hs.measure_pos μ ⟨x, hxU, hx'⟩).ne'
    ((measure_mono Set.inter_subset_left).trans_lt hμU).ne hr fun y hy ↦ hy.2.le
