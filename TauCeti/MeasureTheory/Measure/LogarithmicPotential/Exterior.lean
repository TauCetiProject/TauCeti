/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Comparison
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Logarithmic potentials outside a compact carrier

For a finite planar measure carried by a compact set, the logarithmic potential is harmonic
on the complement. At infinity its leading term is the total mass times the logarithm of
the radius. We bound the error using the radius of a ball carrying the measure.

The Bochner integral `Measure.logarithmicPotential` uses the positive sign for the logarithm.
For probability measures we also give both results for the opposite convention
`ProbabilityMeasure.logPotential`, used to construct Green functions with pole at infinity.

## References

* J. B. Conway, *Functions of One Complex Variable II*, Chapter 19, Proposition 5.2
  and Theorem 5.3, pp. 229–230.
-/

public section

open Bornology Filter InnerProductSpace Set Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}

/-- The logarithmic kernel is integrable at every point outside a compact carrier. -/
theorem integrable_log_norm_sub_of_notMem (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {z : ℂ} (hz : z ∉ K) : Integrable (fun w ↦ Real.log ‖z - w‖) μ := by
  have hc : ContinuousOn (fun w ↦ Real.log ‖z - w‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn.log fun w hw ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz).symm)
  have ha : ∀ᵐ w ∂μ, w ∈ K := ae_iff.mpr hμ
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hc.integrableOn_compact hK

/-- The planar logarithmic potential is harmonic off any compact carrier. -/
theorem harmonicOnNhd_logarithmicPotential (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    HarmonicOnNhd μ.logarithmicPotential Kᶜ := by
  have hk : ∀ z : ℂ, z ≠ 0 → HarmonicAt (fun x : ℂ ↦ Real.log ‖x‖) z :=
    fun z hz ↦ (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz
  rw [funext (logarithmicPotential_def μ)]
  simpa only [mul_one] using
    TauCeti.harmonicOnNhd_integral_comp_sub_mul hk hK hμ (integrable_const (1 : ℝ))

/-- Outside a ball carrying the measure, the error in the leading logarithmic term is
bounded by the mass times the ratio of the radius to the distance from the ball. -/
theorem abs_logarithmicPotential_sub_mul_log_norm_le {R : ℝ}
    (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    |μ.logarithmicPotential z - μ.real univ * Real.log ‖z‖| ≤
      R / (‖z‖ - R) * μ.real univ := by
  have hint := integrable_log_norm_sub_of_notMem (μ := μ) (isCompact_closedBall (0 : ℂ) R)
    (ae_iff.mp (by simpa using hμ)) (z := z) (by simpa using hz)
  rw [logarithmicPotential_def, ← smul_eq_mul, ← integral_const, ← integral_sub hint
    (integrable_const _), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hμ] with w hw
  have hlo : ‖z‖ - R ≤ ‖z - w‖ := (sub_le_sub_left hw _).trans (norm_sub_norm_le z w)
  rw [Real.norm_eq_abs, le_div_iff₀ (sub_pos.mpr hz), mul_comm]
  refine (Real.mul_abs_log_sub_log_le hlo (sub_le_self _ ((norm_nonneg w).trans hw))).trans ?_
  exact (abs_norm_sub_norm_le (z - w) z).trans (by simpa using hw)

/-- At infinity the planar potential differs from the total mass times `log ‖z‖` by
a term tending to zero. -/
theorem tendsto_logarithmicPotential_sub_mul_log_norm (hK : IsBounded K) (hμ : μ Kᶜ = 0) :
    Tendsto (fun z ↦ μ.logarithmicPotential z - μ.real univ * Real.log ‖z‖)
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hC⟩ := hK.exists_norm_le
  have hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R :=
    (ae_iff.mpr hμ : ∀ᵐ w ∂μ, w ∈ K).mono hC
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hsub : Tendsto (fun z : ℂ ↦ ‖z‖ - R) (cobounded ℂ) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) hnorm
  have hlim := (hsub.const_div_atTop R).mul_const (μ.real univ)
  rw [zero_mul] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [hnorm.eventually (eventually_gt_atTop R)] with z hz
  rw [Real.norm_eq_abs]
  exact abs_logarithmicPotential_sub_mul_log_norm_le hR hz

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

variable {μ : ProbabilityMeasure ℂ} {K : Set ℂ}

/-- Outside a compact carrier the extended potential is finite and equals the negative
of the planar Bochner potential. -/
theorem logPotential_eq_neg_logarithmicPotential_of_notMem (hK : IsCompact K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) {z : ℂ} (hz : z ∉ K) :
    μ.logPotential z = ↑(-(μ : Measure ℂ).logarithmicPotential z) :=
  μ.logPotential_eq_neg_measure_logarithmicPotential z
    (Measure.integrable_log_norm_sub_of_notMem hK hμ hz)
    (measure_mono_null (singleton_subset_iff.mpr hz) hμ)

/-- The real value of the extended potential is harmonic outside a compact carrier. -/
theorem harmonicOnNhd_logPotential (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0) :
    HarmonicOnNhd (fun z ↦ (μ.logPotential z).toReal) Kᶜ := by
  intro z hz
  refine (harmonicAt_congr_nhds ?_).mpr
    ((Measure.harmonicOnNhd_logarithmicPotential hK hμ).neg z hz)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
  simp [logPotential_eq_neg_logarithmicPotential_of_notMem hK hμ hw]

/-- At infinity the extended potential is asymptotic to `-log ‖z‖` with vanishing
additive error. -/
theorem tendsto_logPotential_add_log_norm (hK : IsBounded K) (hμ : (μ : Measure ℂ) Kᶜ = 0) :
    Tendsto (fun z ↦ (μ.logPotential z).toReal + Real.log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  have h := (Measure.tendsto_logarithmicPotential_sub_mul_log_norm hK hμ).neg
  rw [neg_zero] at h
  apply h.congr'
  rw [Metric.cobounded_eq_cocompact]
  have hcl := hK.isCompact_closure
  have hμcl := measure_mono_null (compl_subset_compl.mpr (subset_closure (s := K))) hμ
  filter_upwards [hcl.compl_mem_cocompact] with z hz
  simp [logPotential_eq_neg_logarithmicPotential_of_notMem hcl hμcl hz, sub_eq_add_neg, add_comm]

end MeasureTheory.ProbabilityMeasure
