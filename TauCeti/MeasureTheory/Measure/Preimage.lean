/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Convergence in measure of preimages

Suppose the source measure is finite. Let a sequence of measurable maps
converge almost everywhere to a measurable map. If every map in the sequence
and the limit map have the same distribution, the preimages of every Borel
set converge in measure.
-/

public section

open Filter Set
open scoped Topology ENNReal symmDiff

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
  {f : ℕ → X → Y} {g : X → Y}

private theorem tendsto_measure_sdiff_preimage_of_ae_tendsto
    (hf : ∀ n, MeasurePreserving (f n) μ ν) (hg : MeasurePreserving g μ ν)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    {s : Set Y} (hs : MeasurableSet s) :
    Tendsto (fun n ↦ μ (g ⁻¹' s \ f n ⁻¹' s)) atTop (𝓝 0) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    let F (n : ℕ) := (g ⁻¹' U \ f n ⁻¹' U).indicator (1 : X → ℝ≥0∞)
    have hm n := (hU.measurableSet.preimage hg.measurable).diff
      (hU.measurableSet.preimage (hf n).measurable)
    have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
      filter_upwards [h] with x hx
      apply tendsto_const_nhds.congr'
      by_cases hxU : g x ∈ U
      · filter_upwards [hx.eventually (hU.mem_nhds hxU)] with n hn
        have hnx : f n x ∈ U := hn
        simp [F, hnx]
      · exact Eventually.of_forall fun n ↦ by simp [F, hxU]
    have H := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ ↦ 0)
      (fun _ ↦ 1) (fun n ↦ measurable_const.indicator (hm n))
      (fun n ↦ Eventually.of_forall fun _ ↦ indicator_le_self _ _ _)
      (by simp) ht
    simpa only [F, lintegral_indicator_one (hm _), lintegral_zero] using H
  | compl s hs ih =>
    refine ih.congr fun n ↦ ?_
    rw [preimage_compl, preimage_compl, compl_sdiff_compl]
    exact measure_sdiff_symm (hg.measurable hs).nullMeasurableSet
      ((hf n).measurable hs).nullMeasurableSet
      ((hg.measure_preimage hs.nullMeasurableSet).trans
        ((hf n).measure_preimage hs.nullMeasurableSet).symm) (measure_ne_top _ _)
  | iUnion s hd hs ih =>
    let F (n i : ℕ) := μ (g ⁻¹' s i \ f n ⁻¹' s i)
    have ht := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (F := F)
      (f := fun _ ↦ 0) (fun i ↦ μ (g ⁻¹' s i)) (fun n ↦ measurable_of_countable _)
      (fun n ↦ Eventually.of_forall fun i ↦ measure_mono sdiff_subset)
      (by
        rw [lintegral_count, ← measure_iUnion (fun i j hij ↦ (hd hij).preimage g)
          (fun i ↦ hg.measurable (hs i))]
        exact measure_ne_top _ _) (Eventually.of_forall ih)
    simp only [lintegral_zero, lintegral_count] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_
    intro n
    refine (measure_mono ?_).trans (measure_iUnion_le fun i ↦ g ⁻¹' s i \ f n ⁻¹' s i)
    rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi, fun h' ↦ hx' (mem_iUnion.mpr ⟨i, h'⟩)⟩

/-- Suppose the source measure is finite. If maps with a common distribution
converge almost everywhere to a map with that distribution, then the preimages
of each Borel set converge in measure. -/
theorem tendsto_measure_symmDiff_preimage_of_ae_tendsto
    (hf : ∀ n, MeasurePreserving (f n) μ ν) (hg : MeasurePreserving g μ ν)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    {s : Set Y} (hs : MeasurableSet s) :
    Tendsto (fun n ↦ μ ((f n ⁻¹' s) ∆ (g ⁻¹' s))) atTop (𝓝 0) := by
  have ht := (tendsto_measure_sdiff_preimage_of_ae_tendsto hf hg h hs.compl).add
    (tendsto_measure_sdiff_preimage_of_ae_tendsto hf hg h hs)
  simp only [preimage_compl, compl_sdiff_compl, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
    (fun n ↦ measure_union_le _ _)

end MeasureTheory
