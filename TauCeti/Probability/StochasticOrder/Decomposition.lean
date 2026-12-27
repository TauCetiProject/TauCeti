/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.StochasticOrder.Basic

/-!
# Two decompositions of the increasing convex order

A comparison in increasing convex order factors into a usual stochastic comparison and
a convex comparison, in either order. For the usual step first, raise the smaller law to
a constant floor until the means agree. For the convex step first, replace an initial
part of the larger quantile by the pointwise minimum of the two quantiles.

## Main results

* `TauCeti.increasingConvexOrderLE_iff_exists_cdf_le_convexOrderLE`: usual order first.
* `TauCeti.increasingConvexOrderLE_iff_exists_convexOrderLE_cdf_le`: convex order first.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 4.A.6, p. 184.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- In increasing convex order between finite measures, either both or neither are
probability measures. Indeed, testing against constants shows the masses agree. -/
theorem IncreasingConvexOrderLE.isProbabilityMeasure_iff [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : IncreasingConvexOrderLE μ ν) :
    IsProbabilityMeasure μ ↔ IsProbabilityMeasure ν := by
  have hc (c : ℝ) : μ.real univ * c ≤ ν.real univ * c := by
    simpa only [integral_const, smul_eq_mul] using
      h.integral_le monotone_const (convexOn_const c convex_univ)
        (integrable_const c) (integrable_const c)
  rw [isProbabilityMeasure_iff_real, isProbabilityMeasure_iff_real,
    show μ.real univ = ν.real univ by linarith [hc 1, hc (-1)]]

open Filter Topology in
/-- Raising a random variable to a suitable constant floor realizes any prescribed
mean strictly above its original mean. -/
private theorem exists_integral_max_eq [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {m : ℝ} (hm : ∫ x, x ∂μ < m) : ∃ c : ℝ, ∫ x, max x c ∂μ = m := by
  let F (c : ℝ) := ∫ x, max x c ∂μ
  have hi (c : ℝ) : Integrable (fun x ↦ max x c) μ := hμ.sup (integrable_const c)
  have hL : LipschitzWith 1 F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro c d
    simp only [F, Real.dist_eq, NNReal.coe_one, one_mul, ← integral_sub (hi c) (hi d)]
    have hb : ∀ᵐ x ∂μ, ‖max x c - max x d‖ ≤ |c - d| := by
      filter_upwards with x
      rw [Real.norm_eq_abs, max_comm x c, max_comm x d]
      exact abs_max_sub_max_le_abs c d x
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const hb
  have hlim : Tendsto F atBot (𝓝 (∫ x, x ∂μ)) := by
    have hl := (tendsto_integral_max_sub_zero_atBot hμ).const_add (∫ x, x ∂μ)
    rw [add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun c ↦ ?_)
    have hp : Integrable (fun x ↦ max (c - x) 0) μ := ((integrable_const c).sub hμ).pos_part
    rw [← integral_add (f := fun x ↦ x) hμ hp]
    simp only [F, add_max_sub_zero_eq_max]
  apply mem_range_of_exists_le_of_exists_ge hL.continuous
  · obtain ⟨c, hc⟩ := (hlim.eventually (gt_mem_nhds hm)).exists
    exact ⟨c, hc.le⟩
  · refine ⟨m, ?_⟩
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const m) (hi m) (fun x ↦ le_max_right x m)

/-- **Decomposition of the increasing convex order.** A usual stochastic order step
followed by a convex order step is equivalent to increasing convex order
(Shaked–Shanthikumar, Theorem 4.A.6(a)). -/
theorem increasingConvexOrderLE_iff_exists_cdf_le_convexOrderLE [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable id μ) :
    IncreasingConvexOrderLE μ ν ↔ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      (∀ x, cdf ρ x ≤ cdf μ x) ∧ ConvexOrderLE ρ ν := by
  constructor
  · intro h
    have : IsProbabilityMeasure ν := h.isProbabilityMeasure_iff.mp inferInstance
    rcases h.integral_id_le.eq_or_lt with he | hlt
    · exact ⟨μ, inferInstance, μ.cdf_le_refl,
        convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq.mpr ⟨h, he⟩⟩
    obtain ⟨c, hc⟩ := exists_integral_max_eq hμ hlt
    let ρ := μ.map fun x ↦ max x c
    have hY : HasLaw (fun x ↦ max x c) ρ μ := ⟨by fun_prop, rfl⟩
    have hρ : IsProbabilityMeasure ρ := hY.isProbabilityMeasure_iff.mp inferInstance
    refine ⟨ρ, hρ, HasLaw.id.cdf_le_of_ae_le hY (ae_of_all _ fun x ↦ le_max_left x c),
      convexOrderLE_iff_stopLoss.mpr ⟨?_, h.integrable_right, ?_, fun t ↦ ?_⟩⟩
    · rw [integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
      exact hμ.sup (integrable_const c)
    · rw [integral_map (by fun_prop) (by fun_prop)]
      exact hc
    · rw [integral_map (by fun_prop) (by fun_prop)]
      rcases le_total c t with hct | htc
      · have he (x : ℝ) : max (max x c - t) 0 = max (x - t) 0 := by
          rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr hct)]
        simp_rw [he]
        exact h.integral_max_sub_zero_le t
      · have he (x : ℝ) : max (max x c - t) 0 = max x c - t :=
          max_eq_left (sub_nonneg.mpr (htc.trans (le_max_right _ _)))
        simp_rw [he]
        rw [integral_sub (f := fun x ↦ max x c) (hμ.sup (integrable_const c)) (integrable_const t),
          hc, integral_const, probReal_univ, one_smul]
        have hν := h.integrable_right
        have hb := integral_mono (hν.sub (integrable_const t))
          (hν.sub (integrable_const t)).pos_part (fun x ↦ le_max_left (x - t) 0)
        simpa only [Pi.sub_apply, id_eq, integral_sub (f := fun x ↦ x) hν (integrable_const t),
          integral_const, probReal_univ, one_smul] using hb
  · rintro ⟨ρ, hρ, hs, hc⟩
    have : IsProbabilityMeasure ν := hc.increasingConvexOrderLE.isProbabilityMeasure_iff.mp
      inferInstance
    exact (increasingConvexOrderLE_of_cdf_le hs hμ hc.integrable_left).trans
      hc.increasingConvexOrderLE

/-- Splice the minimum of two integrable quantiles to the second one. Moving the cut
continuously from 0 to 1 gives a splice with the same mean as the first law. -/
private theorem exists_quantile_cut [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IncreasingConvexOrderLE μ ν) :
    ∃ t : ℝ, let R := fun u ↦ if u ≤ t then min (ν.quantile u) (μ.quantile u) else ν.quantile u
             IntegrableOn R (Ioo 0 1) ∧ ∫ u in Ioo 0 1, R u = ∫ x, x ∂μ := by
  let U := volume.restrict (Ioo (0 : ℝ) 1)
  let D (u : ℝ) := ν.quantile u - min (ν.quantile u) (μ.quantile u)
  let R (t u : ℝ) := if u ≤ t then min (ν.quantile u) (μ.quantile u) else ν.quantile u
  have hμ : Integrable μ.quantile U := μ.integrableOn_quantile_iff.mpr h.integrable_left
  have hν : Integrable ν.quantile U := ν.integrableOn_quantile_iff.mpr h.integrable_right
  have hD : Integrable D U := hν.sub (hν.inf hμ)
  have hr (t : ℝ) : R t = ν.quantile - (Iic t).indicator D := by
    ext u
    by_cases hu : u ≤ t <;> simp [R, D, hu]
  have hi (t : ℝ) : Integrable (R t) U := by
    rw [hr]
    exact hν.sub (hD.indicator measurableSet_Iic)
  have hc : Continuous (fun t ↦ ∫ u, R t u ∂U) := by
    have he (t : ℝ) : ∫ u, R t u ∂U = (∫ u, ν.quantile u ∂U) - ∫ u in Iic t, D u ∂U := by
      rw [hr, integral_sub' hν (hD.indicator measurableSet_Iic),
        integral_indicator measurableSet_Iic]
    simp_rw [he]
    exact continuous_const.sub hD.continuous_integral_Iic
  have hlo : ∫ u, R 1 u ∂U ≤ ∫ x, x ∂μ := by
    rw [← μ.setIntegral_quantile_eq_integral]
    apply integral_mono_ae (hi 1) hμ
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
      simp only [R, ite_eq_left hu.2.le]
      exact min_le_right _ _
  have hhi : ∫ x, x ∂μ ≤ ∫ u, R 0 u ∂U := by
    refine h.integral_id_le.trans_eq (ν.setIntegral_quantile_eq_integral.symm.trans ?_)
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
      simp [R, not_le.mpr hu.1])
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc ⟨hlo, hhi⟩
  exact ⟨t, hi t, ht⟩

private theorem monotoneOn_quantile_cut (μ ν : Measure ℝ) (t : ℝ) :
    MonotoneOn (fun u ↦ if u ≤ t then min (ν.quantile u) (μ.quantile u) else ν.quantile u)
      (Ioo 0 1) := by
  intro u hu v hv huv
  have hq := ν.monotoneOn_quantile hu hv huv
  by_cases hv' : v ≤ t
  · simpa only [ite_eq_left hv', ite_eq_left (huv.trans hv')] using
      min_le_min hq (μ.monotoneOn_quantile hu hv huv)
  · simp only [ite_eq_right hv']
    split
    · exact (min_le_left _ _).trans hq
    · exact hq

/-- **Convex step first.** A convex order step followed by a usual stochastic order
step is equivalent to increasing convex order (Shaked–Shanthikumar, Theorem 4.A.6(b)). -/
theorem increasingConvexOrderLE_iff_exists_convexOrderLE_cdf_le [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    IncreasingConvexOrderLE μ ν ↔ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ConvexOrderLE μ ρ ∧ ∀ x, cdf ν x ≤ cdf ρ x := by
  constructor
  · intro h
    have : IsProbabilityMeasure μ := h.isProbabilityMeasure_iff.mpr inferInstance
    obtain ⟨t, hi, ht⟩ := exists_quantile_cut h
    let U := volume.restrict (Ioo (0 : ℝ) 1)
    let R (u : ℝ) := if u ≤ t then min (ν.quantile u) (μ.quantile u) else ν.quantile u
    have hle (u : ℝ) : R u ≤ ν.quantile u := by
      unfold R
      split <;> simp
    have hmono : MonotoneOn R (Ioo 0 1) := monotoneOn_quantile_cut μ ν t
    let ρ := U.map R
    have : IsProbabilityMeasure U := ⟨by simp [U]⟩
    have hρ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
    have hq : ρ.quantile =ᵐ[U] R := Measure.quantile_map_volume_Ioo_ae hmono
    have hρq : IntegrableOn ρ.quantile (Ioo 0 1) := hi.congr hq.symm
    have hiρ := ρ.integrableOn_quantile_iff.mp hρq
    have hm := ht.symm.trans ((integral_congr_ae hq.symm).trans ρ.setIntegral_quantile_eq_integral)
    refine ⟨ρ, hρ, convexOrderLE_iff_quantile.mpr ⟨h.integrable_left, hiρ, hm, ?_⟩,
      ρ.measurePreserving_quantile.hasLaw.cdf_le_of_ae_le ν.measurePreserving_quantile.hasLaw
        (hq.mono fun u hu ↦ hu.trans_le (hle u))⟩
    intro p hp
    rcases le_total p t with hpt | htp
    · have hs : Ioo 0 p ⊆ Ioo 0 (1 : ℝ) := Ioo_subset_Ioo_right hp.2
      apply setIntegral_mono_ae_restrict (hρq.mono_set hs)
        ((μ.integrableOn_quantile_iff.mpr h.integrable_left).mono_set hs)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hq,
        ae_restrict_mem measurableSet_Ioo] with u hu hu'
      apply hu.trans_le
      simp only [R, ite_eq_left (hu'.2.le.trans hpt)]
      exact min_le_right _ _
    · have he : ∫ u in Ioo p 1, ρ.quantile u = ∫ u in Ioo p 1, ν.quantile u := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hp.1) hq,
          ae_restrict_mem measurableSet_Ioo] with u hu hu'
        simpa only [R, ite_eq_right (not_le.mpr (htp.trans_lt hu'.1))] using hu
      linarith [h.setIntegral_quantile_le p,
        Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral h.integrable_left p,
        Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral hiρ p]
  · rintro ⟨ρ, hρ, hc, hs⟩
    have : IsProbabilityMeasure μ := hc.increasingConvexOrderLE.isProbabilityMeasure_iff.mpr
      inferInstance
    exact hc.increasingConvexOrderLE.trans
      (increasingConvexOrderLE_of_cdf_le hs hc.integrable_right hν)

end TauCeti
