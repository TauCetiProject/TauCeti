/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.CommonSpace
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Shrinking intervals converge in Gromov–Hausdorff–Prokhorov distance

The intervals `[0, 1 + 1 / (n + 1)]` with their uniform measures converge to `[0, 1]` with Lebesgue
measure for the Gromov–Hausdorff–Prokhorov distance. All of them lie in `ℝ`, where the Hausdorff
distances to `[0, 1]` are at most `1 / (n + 1)` and the measures converge weakly, so
`TauCeti.tendsto_ghpEDist_zero_of_isometry` applies. No interval of the sequence equals `[0, 1]`:
the images in a common space need only converge.
-/

public section

open MeasureTheory Set Metric Filter Topology TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.ShrinkingIntervals

/-- The uniform probability measure on the interval `[0, 1 + 1 / (n + 1)]`. -/
noncomputable def uniformIcc (n : ℕ) : Measure (Icc (0 : ℝ) (1 + 1 / (n + 1))) :=
  (uniformMeasure 0 (1 + 1 / (n + 1))).comap (↑)

/-- The image of `uniformIcc n` in `ℝ` is the uniform measure on `[0, 1 + 1 / (n + 1)]`. -/
theorem map_uniformIcc (n : ℕ) :
    (uniformIcc n).map Subtype.val = uniformMeasure 0 (1 + 1 / (n + 1)) := by
  rw [uniformIcc, (MeasurableEmbedding.subtypeVal measurableSet_Icc).map_comap, Subtype.range_coe]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [uniformMeasure_eq_smul]
  exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ hx ↦ Ioc_subset_Icc_self hx) _

/-- The uniform measure on `[0, 1 + 1 / (n + 1)]` is a probability measure. -/
instance isProbabilityMeasure_uniformIcc (n : ℕ) : IsProbabilityMeasure (uniformIcc n) := by
  rw [← Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable, map_uniformIcc]
  exact isProbabilityMeasure_uniformMeasure (by positivity)

/-- In `ℝ`, the interval `[0, 1 + 1 / (n + 1)]` is within Hausdorff distance `1 / (n + 1)` of
`[0, 1]`. -/
private theorem hausdorffEDist_range_le (n : ℕ) :
    hausdorffEDist (range ((↑) : Icc (0 : ℝ) (1 + 1 / (n + 1)) → ℝ))
      (range ((↑) : unitInterval → ℝ)) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  simp only [Subtype.range_coe]
  refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ⟨min x 1, ⟨le_min hx.1 zero_le_one,
    min_le_right _ _⟩, ?_⟩) fun x hx ↦ ⟨x, ⟨hx.1, by linarith [hx.2]⟩, by simp⟩
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
  · linarith [min_le_left x 1]
  · rcases min_choice x 1 with h | h <;> rw [h] <;> linarith [hx.2]

/-- In `ℝ`, the uniform measure on `[0, 1 + 1 / (n + 1)]` is within Lévy–Prokhorov distance
`1 / (n + 1)` of Lebesgue measure on `[0, 1]`, as its image under `x ↦ (1 + 1 / (n + 1)) x`. -/
private theorem levyProkhorovEDist_map_le (n : ℕ) :
    levyProkhorovEDist ((uniformIcc n).map Subtype.val)
      ((volume : Measure unitInterval).map Subtype.val) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hvol : (volume : Measure unitInterval).map Subtype.val =
      uniformMeasure 0 1 := by
    rw [unitInterval.measurePreserving_subtypeVal.map_eq, uniformMeasure_zero_one_eq_restrict_Ioc,
      restrict_Ioc_eq_restrict_Icc]
  have hscale : uniformMeasure 0 (1 + 1 / (n + 1)) = (volume : Measure unitInterval).map
      (fun x : unitInterval ↦ (1 + 1 / (n + 1)) * (x : ℝ)) := by
    have h := uniformMeasure_map_affine_pos 0 1 0 (s := 1 + 1 / (n + 1)) (by positivity)
    simp only [zero_add, mul_zero, mul_one] at h
    rw [← h, ← hvol, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [map_uniformIcc, hscale]
  refine Measure.levyProkhorovEDist_map_le_of_edist_le _ (by fun_prop) (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [edist_dist, Real.dist_eq, add_mul, one_mul, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg hn.le x.property.1)]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hn.le x.property.2)

private theorem tendsto_ofReal_one_div :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The uniform measures on `[0, 1 + 1 / (n + 1)]` converge to Lebesgue measure on `[0, 1]` for the
Gromov–Hausdorff–Prokhorov distance. -/
example : Tendsto (fun n ↦ ghpEDist (uniformIcc n) (volume : Measure unitInterval)) atTop
    (𝓝 0) := by
  refine tendsto_ghpEDist_zero_of_isometry (W := ℝ) (μ := fun n ↦ ⟨uniformIcc n, inferInstance⟩)
    (ν := ⟨volume, inferInstance⟩) (φ := fun _ ↦ (↑)) (ψ := (↑)) (fun _ ↦ isometry_subtypeVal)
    isometry_subtypeVal ?_ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_one_div
      (fun _ ↦ zero_le) hausdorffEDist_range_le
  · rw [ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_one_div
      (fun _ ↦ zero_le) fun n ↦ ?_
    simpa only [ProbabilityMeasure.toMeasure_map] using! levyProkhorovEDist_map_le n

/-- The images of the carriers in `ℝ` never coincide with the image of the limit. -/
example (n : ℕ) : range ((↑) : Icc (0 : ℝ) (1 + 1 / (n + 1)) → ℝ) ≠
    range ((↑) : unitInterval → ℝ) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [Subtype.range_coe, Subtype.range_coe]
  intro h
  linarith [(h.subset (right_mem_Icc.2 (by positivity))).2]

end TauCeti.Examples.ShrinkingIntervals
