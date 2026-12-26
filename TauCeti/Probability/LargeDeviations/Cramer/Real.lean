/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.LargeDeviations.Chernoff
import TauCeti.Probability.LargeDeviations.Cramer
import TauCeti.Probability.LargeDeviations.Cramer.LowerBound

/-!
# Cramér's theorem on the real line and the tail limit

Let `ν` be a probability law on `ℝ` and let `M_n` be the mean of `n + 1` independent observations
from `ν`, with law `ν.sampleMeanLaw n`. With no moment assumption, the laws of `M_n` satisfy the
large deviation principle at the inverse speed `(n + 1)⁻¹` with the Cramér rate
`I = legendreRate ν.logMGF`, which is convex. The rate need not be good: for the Cauchy law it is
identically `0`.

If `ν` is integrable, then for every `x` that is at least the mean, the upper tail has an exact
exponential rate: `(n + 1)⁻¹ log P(M_n ≥ x) → -I x`. The half-line `[x, ∞)` is closed, so the
principle gives the upper bound only. For the lower bound there are two cases.

* If `I` is finite at some point beyond `x`, then `inf_{y > x} I y ≤ I x` as `I` is convex, and the
  bound for the open half-line `(x, ∞)` is enough.
* Otherwise `ν` has no mass beyond `x`, by Chernoff's bound for one observation. Then `x` is the
  essential supremum of `ν`, `P(M_n ≥ x) ≥ ν {x} ^ (n + 1)`, and `I x ≥ -log ν {x}`, by letting
  the slope tend to `∞`.

## Main results

* `MeasureTheory.Measure.hasLDP_sampleMeanLaw_real`: Cramér's theorem on `ℝ`.
* `MeasureTheory.Measure.tendsto_log_sampleMeanLaw_Ici`: the Cramér–Chernoff limit.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.2.3 and Corollary 2.2.19.
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021,
  Theorem 24.3.
* R. Cerf and P. Petit, *A short proof of Cramér's theorem in ℝ*, Amer. Math. Monthly 118 (2011),
  arXiv:1002.3496, for the tail limit by the same cases at the essential supremum.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **Cramér's theorem on the real line.** For every probability law `ν` on `ℝ`, with no moment
assumption, the laws of the means of `n + 1` independent observations satisfy the large deviation
principle at the inverse speed `(n + 1)⁻¹` with the rate `legendreRate ν.logMGF`. The rate is convex
(`TauCeti.Probability.convex_epigraph_legendreRate`) and need not be good. -/
theorem hasLDP_sampleMeanLaw_real (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) ν.sampleMeanLaw (legendreRate ν.logMGF) where
  lowerSemicontinuous := lowerSemicontinuous_legendreRate _
  lower_bound _ hG := neg_biInf_legendreRate_le_liminf_sampleMeanLaw prob_le_one hG
  upper_bound F _ := limsup_coe_mul_log_sampleMeanLaw_le ν F

/-- At a point beyond which `ν` has no mass, the Cramér rate is at least `-log ν {x}`: the moments
`∫ exp (t (y - x)) dν(y)` tend to `ν {x}` as `t → ∞`. -/
private theorem neg_legendreRate_le_log_measure_Ici {ν : Measure ℝ} [IsFiniteMeasure ν] {x : ℝ}
    (hx : ν (Ioi x) = 0) : -(legendreRate ν.logMGF x : EReal) ≤ ENNReal.log (ν (Ici x)) := by
  have hae : ∀ᵐ y ∂ν, y ≤ x := by
    rw [ae_iff]
    simpa [Ioi] using hx
  have hle (t : ℕ) : -(legendreRate ν.logMGF x : EReal) ≤
      ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (t * (y - x))) ∂ν) := by
    refine EReal.neg_le.1 (le_trans ?_ (sub_le_coe_legendreRate ν.logMGF (t : ℝ) x))
    have h : ∫⁻ y, ENNReal.ofReal (Real.exp ⟪(t : ℝ), y⟫) ∂ν =
        ENNReal.ofReal (Real.exp (t * x / 1)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (t * (y - x))) ∂ν := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Real.inner_apply]
      ring_nf
    have hlog := ENNReal.coe_mul_log_ofReal_exp_div_mul one_pos (t * x)
      (∫⁻ y, ENNReal.ofReal (Real.exp (t * (y - x))) ∂ν)
    simp only [NNReal.coe_one, EReal.coe_one, one_mul] at hlog
    rw [logMGF_def, h, hlog, Real.inner_apply]
    generalize ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (t * (y - x))) ∂ν) = a
    generalize (t : ℝ) * x = c
    induction a with
    | bot => simp
    | top => simp
    | coe a => exact_mod_cast (by linarith : -a ≤ c - (c + a))
  have hlim : Tendsto (fun t : ℕ ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (t * (y - x))) ∂ν) atTop
      (𝓝 (∫⁻ y, (Ici x).indicator 1 y ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun _ ↦ by fun_prop)
      (fun t ↦ ?_) (by simp) ?_
    · filter_upwards [hae] with y hy
      exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos t.cast_nonneg (sub_nonpos.2 hy)))
    · filter_upwards [hae] with y hy
      rcases hy.eq_or_lt with rfl | hy
      · simp
      · have h : Tendsto (fun t : ℕ ↦ (t : ℝ) * (y - x)) atTop atBot :=
          tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 hy)
        simpa [hy.not_ge] using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h)
  rw [lintegral_indicator_one measurableSet_Ici] at hlim
  exact ge_of_tendsto' ((ENNReal.continuous_log.tendsto _).comp hlim) hle

/-- If the Cramér rate is finite at some point beyond `x`, then its infimum over `(x, ∞)` is at most
its value at `x`, by convexity. -/
private theorem biInf_Ioi_legendreRate_le {Λ : ℝ → EReal} {x y : ℝ} (hxy : x < y)
    (hy : legendreRate Λ y ≠ ∞) : ⨅ z ∈ Ioi x, legendreRate Λ z ≤ legendreRate Λ x := by
  by_cases hx : legendreRate Λ x = ∞
  · simp [hx]
  have hbound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ((⨅ z ∈ Ioi x, legendreRate Λ z : ℝ≥0∞) : EReal) ≤
      (((1 - s) * (legendreRate Λ x).toReal + s * (legendreRate Λ y).toReal : ℝ) : EReal) := by
    have h := le_coe_of_convex_epigraph (f := fun z ↦ (legendreRate Λ z : EReal))
      (convex_epigraph_legendreRate Λ) (x := x) (y := y) (by simpa using hx) (by simpa using hy)
      (sub_nonneg.2 hs.2.le) hs.1.le (by ring)
    simp only [EReal.toReal_coe_ennreal] at h
    refine le_trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ ?_)) h
    rw [mem_Ioi, smul_eq_mul, smul_eq_mul]
    nlinarith [hs.1]
  have hlim : Tendsto (fun s : ℝ ↦
      (((1 - s) * (legendreRate Λ x).toReal + s * (legendreRate Λ y).toReal : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (legendreRate Λ x)) := by
    have hc : Continuous fun s : ℝ ↦
        (((1 - s) * (legendreRate Λ x).toReal + s * (legendreRate Λ y).toReal : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [EReal.coe_ennreal_toReal hx] using h
  refine EReal.coe_ennreal_le_coe_ennreal_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using hbound s hs

/-- **The Cramér–Chernoff limit.** For an integrable probability law `ν` on `ℝ` and `x` at least its
mean, the probabilities that the mean `M_n` of `n + 1` independent observations is at least `x`
satisfy `(n + 1)⁻¹ log P(M_n ≥ x) → -legendreRate ν.logMGF x`. -/
theorem tendsto_log_sampleMeanLaw_Ici (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {x : ℝ} (hx : ∫ y, y ∂ν ≤ x) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) * ENNReal.log (ν.sampleMeanLaw n (Ici x)))
      atTop (𝓝 (-(legendreRate ν.logMGF x : EReal))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (by isBoundedDefault)
    (.of_forall (log_sampleMeanLaw_Ici_le ν hν hx)))
  by_cases h : ∃ y > x, legendreRate ν.logMGF y ≠ ∞
  · -- The rate is finite beyond `x`: use the bound for the open half-line.
    obtain ⟨y, hxy, hy⟩ := h
    calc -(legendreRate ν.logMGF x : EReal)
        ≤ -((⨅ z ∈ Ioi x, legendreRate ν.logMGF z : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
            (biInf_Ioi_legendreRate_le hxy hy))
      _ ≤ _ := (hasLDP_sampleMeanLaw_real ν).lower_bound _ isOpen_Ioi
      _ ≤ _ := by
          simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
            TauCeti.ENNReal.liminf_coe_mul_log_mono (l := atTop)
              (ε := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹)
              (.of_forall fun n ↦ measure_mono (μ := ν.sampleMeanLaw n) Ioi_subset_Ici_self)
  -- Otherwise there is no mass beyond `x`, by Chernoff's bound for one observation.
  push Not at h
  have hzero : ν (Ioi x) = 0 := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto x
    rw [← iUnion_Ici_eq_Ioi_of_lt_of_tendsto hu hlim, measure_iUnion_null_iff]
    intro k
    have hC := log_sampleMeanLaw_Ici_le ν hν (hx.trans (hu k).le) 0
    rw [h _ (hu k)] at hC
    simpa using hC
  refine le_liminf_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_)
  refine (neg_legendreRate_le_log_measure_Ici hzero).trans ?_
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ENNReal.log (ν (Ici x))
      = (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) * ENNReal.log (ν (Ici x) ^ (n + 1)) := by
        rw [ENNReal.log_pow, ← EReal.coe_coe_eq_natCast, ← mul_assoc, ← EReal.coe_mul,
          inv_mul_cancel₀ hn, EReal.coe_one, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (pow_measure_le_sampleMeanLaw_of_convex ν (convex_Ici x) n))
        (EReal.coe_nonneg.2 (by positivity))

end MeasureTheory.Measure
