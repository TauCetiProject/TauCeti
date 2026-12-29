/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Renewal.Excess.LastRenewal
import TauCeti.Analysis.Asymptotics.RegularVariation.MassFunction
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Renewal.Integrated

/-!
# The Dynkin–Lamperti theorem and the generalized arcsine law

Let `T 0, T 1, …` be independent nonnegative increments with common law `F`, whose tail
`F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, so that the increments have infinite
mean. Let `G t = arrival T (renewalCountNat T t)` be the last renewal at or before `t` and
`E t = renewalExcess T t` the time from `t` to the next one. Both are then of order `t`, and the
Dynkin–Lamperti theorem gives their joint limit law:

```text
P(G t ≤ s t, E t > v t) → sin(πα)/π ∫₀ˢ w ^ (α - 1) (1 + v - w) ^ (-α) dw,   0 ≤ s ≤ 1, 0 ≤ v.
```

For `v = 0` this says that `G t / t` converges in distribution to the Beta law `B(α, 1 - α)`, the
*generalized arcsine law*; for `α = 1/2` it is the arcsine law. For `s = 1` it gives the limit law
of `E t / t`. By contrast, for increments of finite positive mean `t - G t` and `E t` stay bounded
in probability.

By the decomposition at the last renewal the probability is an integral of the tail
`F((t (1 + v) - r, ∞))` over `r ≤ s t` against the renewal measure, whose mass function is regularly
varying with index `α` by the integrated renewal theorem.

## Main results

* `TauCeti.Probability.tendsto_measureReal_lastRenewal_le_lt_renewalExcess`: the Dynkin–Lamperti
  theorem.
* `TauCeti.Probability.tendsto_measureReal_mul_lt_renewalExcess`: the limit law of the excess.
* `TauCeti.Probability.tendsto_measureReal_lastRenewal_le_betaMeasure`,
  `TauCeti.Probability.tendstoInDistribution_lastRenewal_div`: the generalized arcsine law, for
  distribution functions and as convergence in distribution.
* `TauCeti.Probability.tendstoInDistribution_lastRenewal_div_arcsineMeasure`: the arcsine law, for
  `α = 1/2`.

## References

* E. B. Dynkin, *Some limit theorems for sums of independent random variables with infinite
  mathematical expectations*, Selected Translations in Mathematical Statistics and Probability 1
  (1961), 171–189.
* J. Lamperti, *Some limit theorems for stochastic processes*, Journal of Mathematics and
  Mechanics 7 (1958), 433–448.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Real

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {α : ℝ}

/-- Increments with a regularly varying tail do not vanish almost surely. -/
private theorem measure_eq_zero_lt_one [IsProbabilityMeasure P] (hT : AEMeasurable (T 0) P)
    {ρ : ℝ} (hF : IsRegularlyVarying ρ (tailFn (P.map (T 0)))) :
    P {ω | T 0 ω = 0} < 1 := by
  refine prob_le_one.lt_of_ne fun h ↦ ?_
  have h0 := hF.pos_of_antitone (antitone_tailFn _) ((0 : ℝ≥0) : ℝ)
  rw [(hasLaw_dirac_of_prob_eq_one hT h).map_eq] at h0
  simp at h0

/-- Almost surely the last renewal at or before `t` is at most `t` and the excess at `t` is
positive. -/
private theorem ae_lastRenewal_le_and_renewalExcess_pos (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) {ρ : ℝ}
    (hF : IsRegularlyVarying ρ (tailFn (P.map (T 0)))) :
    ∀ᵐ ω ∂P, ∀ t, arrival T (renewalCountNat T t ω) ω ≤ t ∧ 0 < renewalExcess T t ω := by
  have := hindep.isProbabilityMeasure
  filter_upwards [ae_tendsto_arrival_atTop hindep hid
    (measure_eq_zero_lt_one (hid 0).aemeasurable_fst hF)] with ω hω t
  exact ⟨arrival_renewalCountNat_le hω t, renewalExcess_pos hω t⟩

/-- The decomposition at the last renewal, at scale `t`. -/
private theorem measureReal_lastRenewal_eq_integral_div_mul (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {s : ℝ≥0} (hs : s ≤ 1) (v : ℝ≥0) {t : ℝ≥0}
    (ht : 0 < t) :
    P.real {ω | arrival T (renewalCountNat T t ω) ω ≤ s * t ∧ v * t < renewalExcess T t ω} =
      (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, tailFn (P.map (T 0)) (t * (1 + v - p / t)) /
        tailFn (P.map (T 0)) t ∂(P.map (T 0)).renewalMeasure) * tailFn (P.map (T 0)) t := by
  have := hindep.isProbabilityMeasure
  have hpos := hF.pos_of_antitone (antitone_tailFn _) t
  have hst : s * t ≤ t := mul_le_of_le_one_left' hs
  have hset : {p : ℝ≥0 | (p : ℝ) ≤ t * s} = Iic (s * t) := by
    ext p
    simp only [mem_ofPred_eq, mem_Iic, ← NNReal.coe_le_coe, NNReal.coe_mul, mul_comm]
  rw [measureReal_lastRenewal_le_lt_renewalExcess hindep hid hst, hset, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Iic fun p hp ↦ ?_
  rw [div_mul_cancel₀ _ hpos.ne', ← tailFn_coe]
  congr 1
  push_cast [NNReal.coe_sub (le_trans hp hst)]
  field_simp
  ring

/-- **The Dynkin–Lamperti theorem.** For independent nonnegative increments whose common law has a
regularly varying tail of index `-α`, `0 < α < 1`, and for `0 ≤ s ≤ 1` and `0 ≤ v`, the
probability that the last renewal at or before `t` is at most `s t` and the excess at `t` exceeds
`v t` tends to `sin(πα)/π ∫₀ˢ w ^ (α - 1) (1 + v - w) ^ (-α) dw` as `t → ∞`. -/
theorem tendsto_measureReal_lastRenewal_le_lt_renewalExcess (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {s v : ℝ} (hs : s ∈ Icc 0 1)
    (hv : 0 ≤ v) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | (arrival T (renewalCountNat T t ω) ω : ℝ) ≤ s * t ∧
        v * t < renewalExcess T t ω}) atTop
      (𝓝 (Real.sin (π * α) / π * ∫ w in (0 : ℝ)..s, w ^ (α - 1) * (1 + v - w) ^ (-α))) := by
  have := hindep.isProbabilityMeasure
  rcases (by linarith [hs.2] : 0 ≤ 1 + v - s).eq_or_lt' with hsv | hsv
  · -- For `s = 1` and `v = 0` the event has probability one, and the limit is `1`.
    obtain rfl : v = 0 := by linarith [hs.2]
    obtain rfl : s = 1 := by linarith
    have hint := integral_rpow_mul_one_sub_rpow hα.1 (sub_pos.2 hα.2)
    simp only [sub_sub_cancel_left] at hint
    simp only [add_zero, hint, ← inv_div π, ← beta_self_one_sub, zero_mul, one_mul,
      inv_mul_cancel₀ (beta_pos hα.1 (sub_pos.2 hα.2)).ne']
    refine tendsto_const_nhds.congr fun t ↦
      ((measureReal_congr (eventuallyEqSet_univ.2 ?_)).trans probReal_univ).symm
    filter_upwards [ae_lastRenewal_le_and_renewalExcess_pos hindep hid hF] with ω hω
    exact_mod_cast hω t
  lift s to ℝ≥0 using hs.1
  lift v to ℝ≥0 using hv
  -- The ratios of tails converge uniformly, as `1 + v - w` stays in a compact part of `(0, ∞)`.
  have hunif : TendstoUniformlyOn
      (fun t w ↦ tailFn (P.map (T 0)) (t * (1 + v - w)) / tailFn (P.map (T 0)) t)
      (fun w ↦ (1 + v - w) ^ (-α)) atTop (Icc 0 (s : ℝ)) :=
    ((hF.tendstoUniformlyOn (b := 1 + v) (measurable_tailFn _) hsv).comp fun w ↦ 1 + v - w).mono
      fun w hw ↦ ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hlim := (Measure.isRegularlyVarying_massFunction_renewalMeasure _ hα.2
    hF).tendsto_setIntegral_comp_div_div_massFunction hα.1 s.coe_nonneg
      (.of_forall fun t ↦ (((measurable_tailFn _).comp (by fun_prop)).div_const
        _).aestronglyMeasurable)
      (ContinuousOn.rpow_const (by fun_prop) fun w hw ↦ .inl (by linarith [hw.2])) hunif
  have hprod := (hlim.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).mul
    (Measure.tendsto_renewalMeasure_real_Iic_mul_tailFn _ hα.2 hF)
  have hconst : (∫ w in (0 : ℝ)..s, (1 + v - w) ^ (-α) * (α * w ^ (α - 1))) *
      (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹ =
        Real.sin (π * α) / π * ∫ w in (0 : ℝ)..s, w ^ (α - 1) * (1 + v - w) ^ (-α) := by
    have hΓ : (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹ * α = Real.sin (π * α) / π := by
      rw [add_comm, Real.Gamma_add_one hα.1.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub, mul_inv,
        inv_div, mul_right_comm, inv_mul_cancel₀ hα.1.ne', one_mul]
    rw [← hΓ, mul_assoc, ← intervalIntegral.integral_const_mul α, mul_comm]
    congr 2 with w
    ring
  rw [hconst] at hprod
  refine hprod.congr' ?_
  have hmass := (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually
    (Measure.isRegularlyVarying_massFunction_renewalMeasure _ hα.2 hF).eventually_pos
  filter_upwards [hmass, eventually_gt_atTop 0] with t hVt ht
  have hevent := measureReal_lastRenewal_eq_integral_div_mul hindep hid hF
    (by exact_mod_cast hs.2) v ht
  simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul] at hevent
  simp only [id, massFunction_coe] at hVt
  simp only [hevent, Function.comp_apply, id, massFunction_coe]
  field_simp

/-- **The limit law of the excess.** For independent nonnegative increments whose common law has a
regularly varying tail of index `-α`, `0 < α < 1`, and for `0 ≤ v`, the probability that the excess
at `t` exceeds `v t` tends to `sin(πα)/π ∫_v^∞ y ^ (-α) / (1 + y) dy` as `t → ∞`. -/
theorem tendsto_measureReal_mul_lt_renewalExcess (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | v * t < renewalExcess T t ω}) atTop
      (𝓝 (Real.sin (π * α) / π * ∫ y in Ioi v, y ^ (-α) / (1 + y))) := by
  have hint := integral_rpow_mul_one_add_sub_rpow_eq_mul_integral_Ioi (1 - α) α hv
  simp only [sub_add_cancel, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one, ← div_eq_mul_inv,
    sub_sub_cancel_left] at hint
  rw [← hint]
  refine (tendsto_measureReal_lastRenewal_le_lt_renewalExcess hindep hid hα hF
    ⟨zero_le_one, le_rfl⟩ hv).congr fun t ↦ measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_lastRenewal_le_and_renewalExcess_pos hindep hid hF] with ω hω
  simpa using fun _ ↦ (hω t).1

/-- **The generalized arcsine law**, for distribution functions. For independent nonnegative
increments whose common law has a regularly varying tail of index `-α`, `0 < α < 1`, the
probability that the last renewal at or before `t` is at most `s t` tends, for every real `s`, to
the mass that the Beta law `B(α, 1 - α)` gives to `(-∞, s]`. -/
theorem tendsto_measureReal_lastRenewal_le_betaMeasure (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) (s : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | (arrival T (renewalCountNat T t ω) ω : ℝ) ≤ s * t}) atTop
      (𝓝 ((betaMeasure α (1 - α)).real (Iic s))) := by
  have := hindep.isProbabilityMeasure
  have hα' : 0 < 1 - α := sub_pos.2 hα.2
  have hae := ae_lastRenewal_le_and_renewalExcess_pos hindep hid hF
  rw [measureReal_Iic_betaMeasure hα.1 hα']
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [regularizedIncompleteBeta_eq_zero_of_neg _ _ hs0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hneg : s * t < 0 := mul_neg_of_neg_of_pos hs0 ht
    simp [(hneg.trans_le (NNReal.coe_nonneg _)).not_ge]
  rcases le_or_gt s 1 with hs1 | hs1
  · -- The event `0 < E t` has probability one, so this is the case `v = 0` of the theorem.
    have hlim := tendsto_measureReal_lastRenewal_le_lt_renewalExcess hindep hid hα hF
      ⟨hs0, hs1⟩ le_rfl
    rw [regularizedIncompleteBeta_def_of_mem_Icc hα.1 hα' ⟨hs0, hs1⟩, div_eq_inv_mul,
      beta_self_one_sub, inv_div]
    simp only [add_zero, zero_mul, sub_sub_cancel_left] at hlim ⊢
    refine hlim.congr fun t ↦ measureReal_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with ω hω
    simpa using fun _ ↦ (hω t).2
  · rw [regularizedIncompleteBeta_eq_one_of_one_le hα.1.le hα' hs1.le]
    refine tendsto_const_nhds.congr fun t ↦
      ((measureReal_congr (eventuallyEqSet_univ.2 ?_)).trans probReal_univ).symm
    filter_upwards [hae] with ω hω
    exact (NNReal.coe_le_coe.2 (hω t).1).trans (le_mul_of_one_le_left t.coe_nonneg hs1.le)

/-- **The generalized arcsine law.** For independent nonnegative increments whose common law has a
regularly varying tail of index `-α`, `0 < α < 1`, the last renewal at or before `t`, divided by
`t`, converges in distribution to the Beta law `B(α, 1 - α)` as `t → ∞`. -/
theorem tendstoInDistribution_lastRenewal_div [IsProbabilityMeasure P] (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) :
    haveI := isProbabilityMeasureBeta hα.1 (sub_pos.2 hα.2)
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (arrival T (renewalCountNat T t ω) ω : ℝ) / t) atTop
      id (fun _ ↦ P) (betaMeasure α (1 - α)) := by
  have := isProbabilityMeasureBeta hα.1 (sub_pos.2 hα.2)
  have hmeas (t : ℝ≥0) :
      AEMeasurable (fun ω ↦ (arrival T (renewalCountNat T t ω) ω : ℝ) / t) P :=
    (aemeasurable_arrival_renewalCountNat (fun n ↦ (hid n).aemeasurable_fst)
      t).coe_nnreal_real.div_const _
  refine .of_tendsto_cdf hmeas aemeasurable_id fun s ↦ ?_
  rw [Measure.map_id, cdf_eq_real]
  refine (tendsto_measureReal_lastRenewal_le_betaMeasure hindep hid hα hF s).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Measure.cdf_map P _ (hmeas t)]
  simp only [preimage, mem_Iic, div_le_iff₀ (NNReal.coe_pos.2 ht)]

/-- **The arcsine law for the last renewal.** For independent nonnegative increments whose common
law has a regularly varying tail of index `-1/2`, the last renewal at or before `t`, divided by `t`,
converges in distribution to the arcsine law as `t → ∞`. -/
theorem tendstoInDistribution_lastRenewal_div_arcsineMeasure [IsProbabilityMeasure P]
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hF : IsRegularlyVarying (-(1 / 2)) (tailFn (P.map (T 0)))) :
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (arrival T (renewalCountNat T t ω) ω : ℝ) / t) atTop
      id (fun _ ↦ P) arcsineMeasure := by
  have h := tendstoInDistribution_lastRenewal_div hindep hid ⟨by norm_num, by norm_num⟩ hF
  convert h using 1
  rw [arcsineMeasure_eq_betaMeasure, sub_half]

end TauCeti.Probability
