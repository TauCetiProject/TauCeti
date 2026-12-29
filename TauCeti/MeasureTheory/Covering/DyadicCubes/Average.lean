/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Doubling
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Limits of averages over dyadic cubes

For a doubling measure, the two ends of a dyadic system give the two limits needed to stop
at the first cube where an average exceeds a threshold.

* At fine scales almost every point is a Lebesgue point along the cubes containing it.
* At coarse scales the lower averages of an integrable nonnegative function tend to its
  global lower average, zero in infinite measure. The ancestors need not exhaust the space,
  but in infinite measure their union has infinite measure.

## References

* Ball averages: `IsUnifLocDoublingMeasure.ae_tendsto_lintegral_closedBall_eNorm_sub_div`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.DyadicSystem

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  (𝒟 : DyadicSystem X μ) {D : ℝ≥0}

/-- **Coarse-scale limit.** For an integrable nonnegative function the dyadic averages
at every point tend to the global average, interpreted as zero in infinite measure. -/
theorem tendsto_setLAverage_cube_atBot [OpensMeasurableSpace X] (hD : IsDoubling ν D)
    {g : X → ℝ≥0∞} (hg : ∫⁻ y, g y ∂ν ≠ ∞) (x : X) :
    Tendsto (fun k ↦ ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), g y ∂ν) atBot (𝓝 (⨍⁻ y, g y ∂ν)) := by
  rcases eq_or_ne (ν univ) ∞ with hν | hν
  · rw [laverage_eq, hν, ENNReal.div_top]
    have h := ENNReal.Tendsto.const_div (𝒟.tendsto_measure_cube_atBot hD hν x) (.inr hg)
    rw [ENNReal.div_top] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [setLAverage_eq]
    exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
  by_cases hzero : ν = 0
  · simp [hzero]
  have : IsFiniteMeasure ν := ⟨hν.lt_top⟩
  have := hD.isOpenPosMeasure hzero
  have hb := (measure_univ_lt_top_iff_isBounded hD).1 hν.lt_top
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [𝒟.eventually_cube_eq_univ hb] with k hk
  rw [hk, Measure.restrict_univ]

variable [BorelSpace X] [IsLocallyFiniteMeasure ν] [NormedAddCommGroup E] {f : X → E}

/-- Almost every point is a Lebesgue point along its dyadic cubes. -/
theorem ae_tendsto_setLAverage_cube_enorm_sub (hD : IsDoubling ν D) (hf : LocallyIntegrable f ν) :
    ∀ᵐ x ∂ν, Tendsto (fun k ↦ ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y - f x‖ₑ ∂ν)
      atTop (𝓝 0) := by
  by_cases hzero : ν = 0
  · simp [hzero]
  have := hD.isOpenPosMeasure hzero
  have := secondCountableTopology_of_isDoubling hD
  have := isUnifLocDoublingMeasure_of_isDoubling hD
  have hr : Tendsto (fun k : ℤ ↦ 2 * 𝒟.C₀ * 𝒟.δ ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦
      mul_pos (mul_pos two_pos 𝒟.C₀_pos) (𝒟.δ_zpow_pos k)⟩
    simpa only [mul_zero] using 𝒟.tendsto_δ_zpow_atTop_nhdsGT_zero.mono_right
      nhdsWithin_le_nhds |>.const_mul (2 * 𝒟.C₀)
  let A : ℝ≥0∞ := D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  have hA : A ≠ ∞ := by unfold A; finiteness
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_lintegral_closedBall_eNorm_sub_div ν hf]
    with x hx
  have hl := ENNReal.Tendsto.const_mul (hx.comp hr) (.inr hA)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hmem := 𝒟.mem_cube_centerOf k x
  have hsub := (𝒟.cube_subset_ball_of_mem hmem).trans ball_subset_closedBall
  have hle := 𝒟.measure_closedBall_le_mul_measure_cube hD hmem
  have hfin := measure_ne_top_of_subset (𝒟.cube_subset_ball k (𝒟.centerOf k x))
    (hD.measure_ball_ne_top _ _)
  refine (setLAverage_le_div_mul_setLAverage_of_subset hsub
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hfin) hle)).trans ?_
  rw [setLAverage_eq]
  exact mul_le_mul_left (ENNReal.div_le_of_le_mul hle) _

/-- **Lebesgue differentiation along dyadic cubes** for locally integrable functions with
values in a real Banach space. -/
theorem ae_tendsto_setAverage_cube [NormedSpace ℝ E] [CompleteSpace E]
    (hD : IsDoubling ν D) (hf : LocallyIntegrable f ν) :
    ∀ᵐ x ∂ν, Tendsto (fun k ↦ ⨍ y in 𝒟.cube k (𝒟.centerOf k x), f y ∂ν) atTop (𝓝 (f x)) := by
  by_cases hzero : ν = 0
  · simp [hzero]
  have := hD.isOpenPosMeasure hzero
  have := secondCountableTopology_of_isDoubling hD
  filter_upwards [𝒟.ae_tendsto_setLAverage_cube_enorm_sub hD hf] with x hx
  refine tendsto_iff_eNorm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ ↦ zero_le)
      fun k ↦ enorm_setAverage_sub_le_setLAverage hf.aestronglyMeasurable.restrict ?_ ?_ _)
  · exact ((measure_ball_pos ν _ (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k))).trans_le
      (measure_mono (𝒟.ball_subset_cube k _))).ne'
  · exact measure_ne_top_of_subset (𝒟.cube_subset_ball k _) (hD.measure_ball_ne_top _ _)

end TauCeti.DyadicSystem
