/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Boundary estimates for logarithmic potentials

Near a point of a carrier with no atom, the logarithmic potential is bounded above by
its value at any nearest point of the carrier plus an arbitrarily small error.
This transfers upper bounds on a compact carrier to a neighbourhood, as needed to
apply the harmonic maximum principle on its complement.

The nearest-point estimate is Conway, *Functions of One Complex Variable II*,
Chapter 19, Lemma 5.9, p. 232. We use the metric triangle inequality and integrate
a bounded error against the measure, keeping the value at a pole in the extended reals.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [MetricSpace X]

-- At a pole of the comparison kernel the inequality holds even if the ratio is undefined.
private theorem neg_log_edist_le_add_min_div {z k a y : X}
    (hka : dist z k ≤ dist z a) (hky : dist z k ≤ dist z y) :
    -ENNReal.log (edist z y) ≤
      -ENNReal.log (edist k y) + ↑(min 1 (dist z a / dist z y)) := by
  by_cases h : k = y
  · simp [h]
  have hzy : 0 < dist z y := by
    by_contra! hle
    exact h (dist_le_zero.mp (by linarith [dist_triangle_left k y z]))
  have hky' := dist_pos.mpr h
  have hratio : dist k y / dist z y - 1 ≤ min 1 (dist z a / dist z y) := by
    have ht := dist_triangle k z y
    rw [dist_comm k z] at ht
    apply le_min
    · rw [sub_le_iff_le_add, div_le_iff₀ hzy]
      linarith
    · rw [sub_le_iff_le_add, ← div_self hzy.ne']
      rw [← add_div, div_le_div_iff_of_pos_right hzy]
      linarith
  have hl := (Real.log_le_sub_one_of_pos (div_pos hky' hzy)).trans hratio
  rw [Real.log_div hky'.ne' hzy.ne'] at hl
  simp only [edist_dist, ENNReal.log_ofReal_of_pos hzy, ENNReal.log_ofReal_of_pos hky',
    ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ProbabilityMeasure X}
  {K : Set X} {a : X}

private theorem tendsto_lintegral_min_div_dist (ha : (μ : Measure X) {a} = 0) :
    Tendsto (fun z ↦ ∫⁻ y, ENNReal.ofReal (min 1 (dist z a / dist z y)) ∂(μ : Measure X))
      (𝓝 a) (𝓝 0) := by
  have hne : ∀ᵐ y ∂(μ : Measure X), a ≠ y := by
    simpa [ae_iff, eq_comm] using ha
  have hzero : (∫⁻ _ : X, (0 : ℝ≥0∞) ∂(μ : Measure X)) = 0 := by simp
  rw [← hzero]
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ 1)
    (.of_forall fun z ↦ by fun_prop) (.of_forall fun z ↦ .of_forall fun y ↦ ?_)
    (by simp) ?_
  · exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
  filter_upwards [hne] with y hy
  have hc : ContinuousAt (fun z ↦ min 1 (dist z a / dist z y)) a := by
    fun_prop (disch := exact dist_ne_zero.mpr hy)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hc.tendsto

/-- Conway's nearest-point estimate. At a non-atom of a carrier, the potential nearby
exceeds its value at a nearest point by at most any prescribed positive error.
The estimate is uniform over all choices of nearest point. -/
theorem eventually_logPotential_le_logPotential_add_of_isMinOn
    (hμ : (μ : Measure X) Kᶜ = 0) (ha : a ∈ K) (hnull : (μ : Measure X) {a} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 a, ∀ k, IsMinOn (dist z) K k →
      μ.logPotential z ≤ μ.logPotential k + ε := by
  have hmem : ∀ᵐ y ∂(μ : Measure X), y ∈ K := ae_iff.mpr hμ
  filter_upwards [(tendsto_lintegral_min_div_dist hnull).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with z hz
  intro k hk
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    logPotential_def, logPotential_def]
  -- Compare the two integrals at the same truncation level before taking infima.
  refine le_iInf fun b ↦ EReal.sub_le_of_le_add ((iInf_le _ b).trans ?_)
  let e (y : X) := ENNReal.ofReal (min 1 (dist z a / dist z y))
  have he : Measurable e := by
    unfold e
    fun_prop
  let f (x y : X) := (-ENNReal.log (edist x y) - b).toENNReal
  have hint : ∫⁻ y, f z y ∂(μ : Measure X) ≤
      (∫⁻ y, f k y ∂(μ : Measure X)) + ENNReal.ofReal ε := by
    refine le_trans ?_ (add_le_add le_rfl hz.le)
    rw [← lintegral_add_right _ he]
    refine lintegral_mono_ae (hmem.mono fun y hy ↦ ?_)
    have h := EReal.sub_le_sub (neg_log_edist_le_add_min_div (hk ha) (hk hy))
      (le_refl (b : EReal))
    rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm] at h
    exact (EReal.toENNReal_le_toENNReal h).trans (by
      unfold e
      rw [← EReal.real_coe_toENNReal]
      exact EReal.toENNReal_add_le)
  have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hint
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hε.le] at hc
  rw [add_right_comm _ (b : EReal)]
  exact add_le_add_left hc _

/-- A real upper bound on a compact carrier holds with arbitrarily small loss
throughout a neighbourhood of the carrier. -/
theorem eventually_logPotential_le_add_nhdsSet (hK : IsCompact K)
    (hμ : (μ : Measure X) Kᶜ = 0) {M : ℝ} (hM : ∀ x ∈ K, μ.logPotential x ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝ˢ K, μ.logPotential z ≤ ↑(M + ε) := by
  refine eventually_nhdsSet_iff_forall.mpr fun a ha ↦ ?_
  have hnull : (μ : Measure X) {a} = 0 := by
    by_contra h
    exact (hM a ha).not_gt (μ.logPotential_eq_top_of_atom h ▸ EReal.coe_lt_top M)
  filter_upwards [eventually_logPotential_le_logPotential_add_of_isMinOn hμ ha hnull hε]
    with z hz
  have hdist : Continuous (dist z) := continuous_const.dist continuous_id
  obtain ⟨k, hk, hmin⟩ := hK.exists_isMinOn ⟨a, ha⟩ hdist.continuousOn
  rw [EReal.coe_add]
  exact (hz k hmin).trans (add_le_add (hM k hk) le_rfl)

end MeasureTheory.ProbabilityMeasure
