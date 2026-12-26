/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Doubling
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Analysis.SpecificLimits.ZPow
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Limits of averages over dyadic cubes

For a doubling measure, the two ends of a dyadic system give the two limits needed to stop
at the first cube where an average exceeds a threshold.

* At fine scales almost every point is a Lebesgue point along the cubes containing it.
* At coarse scales the lower averages of an integrable nonnegative function tend to its
  global lower average, zero in infinite measure. The ancestors need not exhaust the space,
  but in infinite measure their union has infinite measure.

Both assertions follow by comparing a cube with a ball about any of its points.
The differentiation argument uses
`IsUnifLocDoublingMeasure.ae_tendsto_lintegral_closedBall_eNorm_sub_div`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.DyadicSystem

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  (𝒟 : DyadicSystem X μ) {D : ℝ≥0}

/-- The enclosing closed ball about any point of a cube has comparable measure. -/
theorem measure_closedBall_le_mul_measure_cube (hD : IsDoubling ν D) {k : ℤ}
    {z : 𝒟.centers k} {x : X} (hx : x ∈ 𝒟.cube k z) :
    ν (closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k)) ≤
      (D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)) * ν (𝒟.cube k z) := by
  have hsub : closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k) ⊆ ball z.val (2 ^ 2 * (𝒟.C₀ * 𝒟.δ ^ k)) := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y x z.val, mem_closedBall.1 hy,
      mem_ball.1 (𝒟.cube_subset_ball k z hx), mul_pos 𝒟.C₀_pos (𝒟.δ_zpow_pos k)]
  rw [mul_assoc (a := (D : ℝ≥0∞) ^ 2)]
  exact (measure_mono hsub).trans ((hD.measure_ball_two_pow_mul_le _ _ 2).trans
    (mul_le_mul_right (hD.measure_ball_le_mul_measure_cube 𝒟 k z) _))

/-- The scale of a dyadic system tends to infinity at the coarse end. -/
theorem tendsto_scale_atBot : Tendsto (fun k : ℤ ↦ 𝒟.δ ^ k) atBot atTop := by
  have h := tendsto_zpow_atTop_atTop_of_one_lt ((one_lt_inv₀ 𝒟.δ_pos).2 𝒟.δ_lt_one)
  simpa only [Function.comp_def, inv_zpow, zpow_neg, inv_inv] using h.comp tendsto_neg_atBot_atTop

/-- On a bounded space every sufficiently coarse cube is the whole space. -/
theorem eventually_cube_eq_univ (h : Bornology.IsBounded (univ : Set X)) :
    ∀ᶠ k in atBot, ∀ z, 𝒟.cube k z = univ := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 h
  filter_upwards [𝒟.tendsto_scale_atBot.eventually (eventually_gt_atTop (R / 𝒟.c₀))]
    with k hk z
  refine eq_univ_of_forall fun x ↦ 𝒟.ball_subset_cube k z (mem_ball.2 ?_)
  exact (hR (mem_univ x) (mem_univ z.val)).trans_lt ((div_lt_iff₀' 𝒟.c₀_pos).1 hk)

/-- In infinite measure the measures of the ancestors of every point tend to infinity. -/
theorem tendsto_measure_cube_atBot (hD : IsDoubling ν D) (hν : ν univ = ∞) (x : X) :
    Tendsto (fun k ↦ ν (𝒟.cube k (𝒟.centerOf k x))) atBot (𝓝 ∞) := by
  let Q := fun k ↦ 𝒟.cube k (𝒟.centerOf k x)
  have hQ : Antitone Q := fun _ _ h ↦ 𝒟.cube_centerOf_subset_cube_centerOf h x
  suffices ν (⋃ k, Q k) = ∞ by
    rw [← this]
    exact tendsto_measure_iUnion_atBot hQ
  let B := fun k : ℤ ↦ closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k)
  have hC := mul_pos two_pos 𝒟.C₀_pos
  have hB : Antitone B := fun _ _ h ↦ closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ 𝒟.δ_pos 𝒟.δ_lt_one.le h) hC.le)
  have hU : (⋃ k, B k) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, hk⟩ := (𝒟.tendsto_scale_atBot.eventually
      (eventually_ge_atTop (dist y x / (2 * 𝒟.C₀)))).exists
    exact mem_iUnion.2 ⟨k, mem_closedBall.2 ((div_le_iff₀' hC).1 hk)⟩
  by_contra hfin
  let A : ℝ≥0∞ := D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  have hA : A ≠ ∞ := by unfold A; finiteness
  refine (ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hfin) ?_ : ν univ ≠ ∞) hν
  rw [← hU, hB.measure_iUnion]
  exact iSup_le fun k ↦ (𝒟.measure_closedBall_le_mul_measure_cube hD
    (𝒟.mem_cube_centerOf k x)).trans (mul_le_mul_right (measure_mono (subset_iUnion Q k)) _)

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

/-- The scale tends to zero from above at the fine end of the system. -/
theorem tendsto_scale_atTop : Tendsto (fun k : ℤ ↦ 𝒟.δ ^ k) atTop (𝓝[>] 0) := by
  have h := tendsto_zpow_atBot_nhdsGT_zero_of_one_lt ((one_lt_inv₀ 𝒟.δ_pos).2 𝒟.δ_lt_one)
  simpa only [Function.comp_def, inv_zpow, zpow_neg, inv_inv] using h.comp tendsto_neg_atTop_atBot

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
    simpa only [mul_zero] using 𝒟.tendsto_scale_atTop.mono_right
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
