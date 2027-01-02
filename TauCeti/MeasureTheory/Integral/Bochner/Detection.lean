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

An almost everywhere strongly measurable scalar function that is nonzero on a set of finite positive
measure pairs nontrivially with some integrable function. So does every nonzero continuous scalar
function, for a measure that is locally finite and positive on nonempty open sets.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- If `φ` is almost everywhere strongly measurable on a set `s` of finite nonzero measure and
nonzero at every point of `s`, then there is an integrable `f` with `∫ f φ ∂μ ≠ 0`. The set `s` need
not be measurable. -/
theorem MeasureTheory.AEStronglyMeasurable.exists_integrable_integral_mul_ne_zero
    {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {φ : α → 𝕜} {s : Set α}
    (hφ : AEStronglyMeasurable φ (μ.restrict s)) (h0 : μ s ≠ 0) (hfin : μ s ≠ ∞)
    (hne : ∀ y ∈ s, φ y ≠ 0) :
    ∃ f : α → 𝕜, Integrable f μ ∧ ∫ y, f y * φ y ∂μ ≠ 0 := by
  have : Fact (μ s < ∞) := ⟨hfin.lt_top⟩
  let t (n : ℕ) : Set α := {y | 1 / ((n : ℝ) + 1) ≤ ‖φ y‖}
  obtain ⟨n, hn⟩ : ∃ n, μ.restrict s (t n) ≠ 0 := by
    by_contra! h
    refine h0 (Measure.restrict_apply_self μ s ▸
      measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null h))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (hne y hy))
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have ht : NullMeasurableSet (t n) (μ.restrict s) :=
    aestronglyMeasurable_const.nullMeasurableSet_le hφ.norm
  have hm := measurableSet_toMeasurable μ s
  refine ⟨(toMeasurable μ s).indicator ((t n).indicator fun y ↦ (φ y)⁻¹), ?_, ?_⟩
  · rw [integrable_indicator_iff hm, IntegrableOn, Measure.restrict_toMeasurable hfin,
      integrable_indicator_iff₀ ht]
    refine Measure.integrableOn_of_bounded (M := (1 / ((n : ℝ) + 1))⁻¹) (measure_ne_top _ _)
      hφ.inv₀ ?_
    filter_upwards [ae_restrict_mem₀ ht] with y hy
    rw [norm_inv]
    exact inv_anti₀ hr hy
  · have he : (fun y ↦ (toMeasurable μ s).indicator ((t n).indicator fun z ↦ (φ z)⁻¹) y * φ y) =
        (toMeasurable μ s).indicator ((t n).indicator fun _ ↦ 1) := by
      ext y
      by_cases hy : y ∈ t n
      · by_cases hs : y ∈ toMeasurable μ s <;> simp [hy, hs, norm_pos_iff.mp (hr.trans_le hy)]
      · by_cases hs : y ∈ toMeasurable μ s <;> simp [hy, hs]
    rw [he, integral_indicator hm, Measure.restrict_toMeasurable hfin, integral_indicator₀ ht,
      setIntegral_const, measureReal_def]
    exact smul_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top _ _⟩) one_ne_zero

variable {G 𝕜 : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [RCLike 𝕜]

/-- If `μ` is locally finite and positive on nonempty open sets, then for every continuous `φ` with
`φ x ≠ 0` at some point there is an integrable `f` with `∫ f φ ∂μ ≠ 0`. Local compactness is not
needed. -/
theorem Continuous.exists_integrable_integral_mul_ne_zero {φ : G → 𝕜}
    (hφ : Continuous φ) {x : G} (hx : φ x ≠ 0) :
    ∃ f : G → 𝕜, Integrable f μ ∧ ∫ y, f y * φ y ∂μ ≠ 0 := by
  obtain ⟨U, hxU, hU, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  have hs : IsOpen (U ∩ {y | φ y ≠ 0}) := hU.inter (isOpen_ne_fun hφ continuous_const)
  exact hφ.measurable.aestronglyMeasurable.exists_integrable_integral_mul_ne_zero
    (hs.measure_pos μ ⟨x, hxU, hx⟩).ne'
    ((measure_mono Set.inter_subset_left).trans_lt hμU).ne fun y hy ↦ hy.2
