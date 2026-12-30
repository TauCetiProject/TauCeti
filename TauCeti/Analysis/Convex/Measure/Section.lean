/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# One-sided limits of masses of parallel convex sections

Moving a linear section of a closed convex set away from a point in the set,
the mass of the section tends to the terminal mass from the left. The terminal
section can be a supporting face of positive mass. In particular this recovers
the vertical side contribution when replacing sections by half-lines of equal mass.

The measure on the parameter space of the section can be any finite measure
absolutely continuous with respect to additive Haar measure.
-/

public section

open Set Filter MeasureTheory Topology

/-- For a closed convex set containing the origin, the mass of its preimage
under `y ↦ t • v + L y` is left continuous at every positive `t`. No transversality
or injectivity assumption on `L` is needed. -/
theorem Convex.tendsto_measure_preimage_smul_add_nhdsLT
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {μ η : Measure F} [IsFiniteMeasure μ] [Measure.IsAddHaarMeasure η] (hμ : μ ≪ η)
    {C : Set E} (hC : Convex ℝ C) (hc : IsClosed C) (h0 : (0 : E) ∈ C)
    (v : E) (L : F →L[ℝ] E) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ ↦ μ {y | t • v + L y ∈ C}) (𝓝[<] w)
      (𝓝 (μ {y | w • v + L y ∈ C})) := by
  have hm (t : ℝ) : MeasurableSet {y | t • v + L y ∈ C} :=
    (hc.preimage (show Continuous (fun y ↦ t • v + L y) from by fun_prop)).measurableSet
  have hs : Convex ℝ {y | w • v + L y ∈ C} :=
    (hC.translate_preimage_right (w • v)).linear_preimage L.toLinearMap
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hm w) hm ?_
  filter_upwards [hμ.ae_le (hs.ae_mem_interior (μ := η))] with y hy
  by_cases h : w • v + L y ∈ C
  · -- Move slightly outward in the terminal section, then contract toward zero.
    have hlim : Tendsto (fun t : ℝ ↦ (w / t) • y) (𝓝[<] w) (𝓝 y) := by
      simpa [hw.ne'] using
        ((tendsto_const_nhds (x := w)).div
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] w) (𝓝 w)) hw.ne').smul
          (tendsto_const_nhds (x := y))
    filter_upwards [hlim.eventually (mem_interior_iff_mem_nhds.mp (hy h)),
      (eventually_gt_nhds hw).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t (ht : w • v + L ((w / t) • y) ∈ C) (ht₀ : 0 < t) (htw : t < w)
    have hmem := hC.smul_mem_of_zero_mem h0 ht
      (t := t / w) ⟨by positivity, (div_le_one hw).2 htw.le⟩
    simp only [map_smul, smul_add, smul_smul, div_mul_cancel₀ _ hw.ne',
      div_mul_div_cancel₀ hw.ne', div_self ht₀.ne', one_smul] at hmem
    exact iff_of_true hmem h
  · have hlim : Tendsto (fun t : ℝ ↦ t • v + L y) (𝓝[<] w) (𝓝 (w • v + L y)) :=
      (by fun_prop : Continuous (fun t : ℝ ↦ t • v + L y)).continuousWithinAt
    exact (hlim.eventually (hc.isOpen_compl.mem_nhds h)).mono fun _ ht ↦ iff_of_false ht h
