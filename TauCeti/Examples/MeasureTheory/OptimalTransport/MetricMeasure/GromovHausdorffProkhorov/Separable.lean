/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separable
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Topology.MetricSpace.RoundUp

/-!
# Approximation of measured spaces by finite rational ones

The points `0`, `1.49` and `2.98` of the real line show why distances are rounded up: rounding to
the nearest integer breaks the triangle inequality. The unit interval with Lebesgue measure is a
limit of explicit finite spaces with rational distances and weights. Two points at distance `1` with
all the mass on one of them form such a finite space without full support, so the classes with full
support, although dense, are not closed.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti
open scoped ENNReal unitInterval

/-! ### Rounding distances -/

/-- Rounding the distances of `0`, `1.49` and `2.98` to the nearest integer gives `1`, `1` and `3`,
which break the triangle inequality. -/
example : round (dist (0 : ℝ) 1.49) = 1 ∧ round (dist (1.49 : ℝ) 2.98) = 1 ∧
    round (dist (0 : ℝ) 2.98) = 3 := by
  norm_num [Real.dist_eq, abs_of_nonneg, abs_of_neg, round_eq, Int.floor_eq_iff]

/-- Rounding them up to integers gives `2`, `2` and `3`. -/
example :
    (Real.metricSpace.roundUp one_pos).dist 0 1.49 = 2 ∧
      (Real.metricSpace.roundUp one_pos).dist 1.49 2.98 = 2 ∧
      (Real.metricSpace.roundUp one_pos).dist 0 2.98 = 3 := by
  have h₁ : ⌈(149 / 100 : ℝ)⌉ = 2 := by norm_num [Int.ceil_eq_iff]
  have h₂ : ⌈(149 / 50 : ℝ)⌉ = 3 := by norm_num [Int.ceil_eq_iff]
  norm_num [Real.dist_eq, abs_of_nonneg, abs_of_neg, h₁, h₂]

/-- Rounding them up to multiples of `1 / 2` gives `1.5`, `1.5` and `3`. -/
example :
    (Real.metricSpace.roundUp one_half_pos).dist 0 1.49 = 1.5 ∧
      (Real.metricSpace.roundUp one_half_pos).dist 1.49 2.98 = 1.5 ∧
      (Real.metricSpace.roundUp one_half_pos).dist 0 2.98 = 3 := by
  have h₁ : ⌈(149 / 50 : ℝ)⌉ = 3 := by norm_num [Int.ceil_eq_iff]
  have h₂ : ⌈(149 / 25 : ℝ)⌉ = 6 := by norm_num [Int.ceil_eq_iff]
  norm_num [Real.dist_eq, abs_of_nonneg, abs_of_neg, h₁, h₂]

/-! ### The unit interval as a limit of finite rational spaces -/

/-- The `n + 1` equally spaced points of `[0, 1]` with their uniform measure form a finite space
with rational distances and weights. For `n = 0` this is the one point `0`. -/
example (n : ℕ) :
    toGHPSpace (range (unitInterval.closedGridPoint n)) (uniformOn univ).toProbabilityMeasure ∈
      GHPSpace.finiteRational := by
  rw [ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff]
  refine ⟨inferInstance, ?_, fun x ↦ ⟨1 / (n + 1 : ℕ), ?_⟩⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact ⟨|(i : ℚ) / n - j / n|, by simp [Subtype.dist_eq, Real.dist_eq]⟩
  · have hcard : Fintype.card (range (unitInterval.closedGridPoint n)) = n + 1 := by
      simp [card_range_of_injective (unitInterval.closedGridPoint_injective n)]
    rw [Measure.coe_toProbabilityMeasure, measureReal_def, uniformOn_univ, hcard,
      Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_natCast]
    simp

/-- These spaces converge to `[0, 1]` with Lebesgue measure. -/
example :
    Tendsto (fun n ↦ toGHPSpace (range (unitInterval.closedGridPoint n))
      (uniformOn univ).toProbabilityMeasure) atTop
      (𝓝 (toGHPSpace I (volume : Measure I).toProbabilityMeasure)) := by
  have hle (n : ℕ) : edist (toGHPSpace (range (unitInterval.closedGridPoint n))
      (uniformOn univ).toProbabilityMeasure)
      (toGHPSpace I (volume : Measure I).toProbabilityMeasure) ≤
        ENNReal.ofReal (1 / (n + 1)) + ENNReal.ofReal (1 / (n + 1)) := by
    have hmap : (uniformOn (univ : Set (range (unitInterval.closedGridPoint n)))).map (↑) =
        uniformOn (range (unitInterval.closedGridPoint n)) := by
      rw [(injOn_subtypeVal (s := univ)).bijOn_image.map_uniformOn, image_univ, Subtype.range_coe]
    rw [ProbabilityMeasure.edist_toGHPSpace, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure]
    refine (ghpEDist_le_of_isometry (S := id) isometry_subtypeVal isometry_id
      measurable_subtypeVal.aemeasurable aemeasurable_id).trans (add_le_add ?_ ?_)
    · rw [Subtype.range_coe]
      refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, ⟨x, rfl⟩, by simp⟩) fun x _ ↦
        ⟨_, mem_range_self (unitInterval.cellFin (n + 1) x), ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (unitInterval.dist_closedGridPoint_cellFin_le n x)
    · rw [hmap, Measure.map_id, levyProkhorovEDist_comm]
      exact unitInterval.levyProkhorovEDist_volume_uniformOn_closedGrid_le n
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle)
  have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using h.add h

/-! ### Full support is not a closed condition -/

/-- The points `0` and `1` of the real line with all the mass at `0` form a finite space with
rational distances and weights. The weight of `1` is `0`. -/
example : toGHPSpace ({0, 1} : Set ℝ) (diracProba ⟨0, by simp⟩) ∈ GHPSpace.finiteRational := by
  classical
  rw [ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff]
  refine ⟨inferInstance, ?_, fun x ↦ ?_⟩
  · rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩
    exacts [⟨0, by simp⟩, ⟨1, by simp [Subtype.dist_eq]⟩, ⟨1, by simp [Subtype.dist_eq]⟩,
      ⟨0, by simp⟩]
  · by_cases hx : x = ⟨0, by simp⟩
    · exact ⟨1, by simp [diracProba, hx]⟩
    · exact ⟨0, by simp [diracProba, measureReal_def, Ne.symm hx]⟩

/-- The classes with a measure of full support are dense, but they do not form a closed set: the
class of the preceding example is not one of them. -/
example : ¬ IsClosed {p : GHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} := by
  intro hclosed
  have huniv := hclosed.closure_eq.symm.trans
    (GHPSpace.dense_finiteRational_inter_isOpenPosMeasure.mono inter_subset_right).closure_eq
  have h : toGHPSpace ({0, 1} : Set ℝ) (diracProba ⟨0, by simp⟩) ∈
      {p : GHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} :=
    huniv ▸ mem_univ _
  rw [mem_ofPred_eq, ProbabilityMeasure.isOpenPosMeasure_measure_toGHPSpace_iff] at h
  refine h.open_pos {⟨1, by simp⟩} (isOpen_discrete _) (singleton_nonempty _) ?_
  simp [diracProba]
