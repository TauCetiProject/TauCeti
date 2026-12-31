/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.RandomWalk.LastZero
public import TauCeti.Probability.RandomWalk.TimePositive
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Arcsine.Cdf
import TauCeti.Probability.Distributions.BetaBinomial.DiscreteArcsine
import TauCeti.Probability.Distributions.BetaBinomial.Limit

/-!
# The arcsine laws of the simple random walk

For a simple random walk on the integers, the time `lastZero ξ (2 * n)` of the last visit to `0`
up to time `2 * n` and the time `timePositive ξ (2 * n)` spent positive up to time `2 * n` have the
same law: each is twice a beta-binomial variable with `n` trials and shapes `1 / 2`. Divided by
`2 * n`, both converge in distribution to the arcsine law on `[0, 1]`, whose distribution function
is `x ↦ 2 / π * arcsin √x`.

The arcsine density is smallest at `1 / 2` and unbounded near `0` and `1`. So over a long time
interval the walk is more likely to spend almost all of the time on one side of `0` than to divide
it evenly, although the steps are symmetric.

The limit comes from the beta-binomial form of the laws: a beta-binomial frequency is a success
frequency with a random success probability of beta law, here `Beta(1 / 2, 1 / 2)`, the arcsine
law, and such frequencies converge to the success probability.

## Main statements

* `TauCeti.Probability.IsSimpleRandomWalk.hasLaw_lastZero`,
  `TauCeti.Probability.IsSimpleRandomWalk.hasLaw_timePositive`: the common law of the last zero
  and of the time spent positive.
* `TauCeti.Probability.IsSimpleRandomWalk.ae_even_timePositive`: the time spent positive up to
  an even horizon is almost surely even.
* `TauCeti.Probability.IsSimpleRandomWalk.tendstoInDistribution_lastZero_div`,
  `TauCeti.Probability.IsSimpleRandomWalk.tendstoInDistribution_timePositive_div`: the arcsine
  laws, as convergence in distribution.
* `TauCeti.Probability.IsSimpleRandomWalk.tendsto_measureReal_lastZero_le`,
  `TauCeti.Probability.IsSimpleRandomWalk.tendsto_measureReal_timePositive_le`: the arcsine laws,
  as limits of distribution functions.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorems 4.9.5 and 4.9.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A variable whose masses at the even numbers `2 * k`, `k ≤ n`, are those of the discrete arcsine
law is twice a beta-binomial variable with shapes `1 / 2`: these masses already add up to `1`. -/
private theorem hasLaw_two_mul_betaBinomialMeasure_half [IsProbabilityMeasure P] {T : Ω → ℕ} {n : ℕ}
    (hT : AEMeasurable T P)
    (h : ∀ k ≤ n, P {ω | T ω = 2 * k} =
      k.centralBinom / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k))) :
    HasLaw T ((betaBinomialMeasure n (1 / 2) (1 / 2)).map (2 * ·)) P := by
  have hν := isProbabilityMeasure_betaBinomialMeasure (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) n
  refine ⟨hT, (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.2 fun s hs ↦ ?_)).symm⟩
  rw [← Measure.tsum_indicator_apply_singleton _ s hs,
    ← Measure.tsum_indicator_apply_singleton _ s hs]
  refine tsum_le_tsum fun j ↦ Set.indicator_le_indicator ?_
  rw [Measure.map_apply (measurable_const_mul 2) (measurableSet_singleton j)]
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hpre : (2 * · : ℕ → ℕ) ⁻¹' {2 * k} = {k} := by ext; simp
    rw [hpre]
    by_cases hk : k ≤ n
    · rw [betaBinomialMeasure_half_singleton hk, ← h k hk,
        Measure.map_apply_of_aemeasurable hT (measurableSet_singleton _)]
      rfl
    · rw [not_not.1 fun h0 ↦ hk
        ((betaBinomialMeasure_singleton_ne_zero_iff (by norm_num) (by norm_num) n k).1 h0)]
      exact zero_le
  · have hpre : (2 * · : ℕ → ℕ) ⁻¹' {2 * k + 1} = ∅ := by ext; simp; omega
    simp [hpre]

/-- Twice a beta-binomial variable with `n` trials and shapes `1 / 2`, divided by `2 * n`,
converges in distribution to the arcsine law. -/
private theorem tendstoInDistribution_div_arcsineMeasure [IsProbabilityMeasure P] {T : ℕ → Ω → ℕ}
    (hT : ∀ n, HasLaw (T n) ((betaBinomialMeasure n (1 / 2) (1 / 2)).map (2 * ·)) P) :
    TendstoInDistribution (fun n ω ↦ (T n ω : ℝ) / (2 * n)) atTop id (fun _ ↦ P)
      arcsineMeasure := by
  have (n : ℕ) := isProbabilityMeasure_betaBinomialMeasure (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) n
  have hZ : HasLaw id (betaMeasure (1 / 2) (1 / 2)) arcsineMeasure :=
    arcsineMeasure_eq_betaMeasure ▸ .id
  have hm (n : ℕ) : Measurable fun k : ℕ ↦ (k : ℝ) / (2 * n) := measurable_from_nat
  refine (hZ.tendstoInDistribution_betaBinomialMeasure
    (P := fun n ↦ betaBinomialMeasure n (1 / 2) (1 / 2)) fun _ ↦ .id).congr_map
    (fun n ↦ (hm n).comp_aemeasurable (hT n).aemeasurable) aemeasurable_id (.of_forall fun n ↦ ?_)
    rfl
  have := AEMeasurable.map_map_of_aemeasurable (hm n).aemeasurable (hT n).aemeasurable
  rw [Function.comp_def] at this
  rw [← this, (hT n).map_eq, Measure.map_map (hm n) (measurable_const_mul 2)]
  congr 1
  ext k
  simp [mul_div_mul_left]

/-- The distribution functions in `tendstoInDistribution_div_arcsineMeasure`. -/
private theorem tendsto_measureReal_le_arcsin [IsProbabilityMeasure P] {T : ℕ → Ω → ℕ}
    (hT : ∀ n, HasLaw (T n) ((betaBinomialMeasure n (1 / 2) (1 / 2)).map (2 * ·)) P) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (T n ω : ℝ) ≤ 2 * n * x}) atTop
      (𝓝 (2 / Real.pi * Real.arcsin √x)) := by
  have h := tendstoInDistribution_div_arcsineMeasure hT
  have : NullSingletonClass (arcsineMeasure.map id) := by rw [Measure.map_id]; infer_instance
  have hcdf := h.tendsto_cdf x
  rw [Measure.map_id, cdf_arcsineMeasure_eq] at hcdf
  refine hcdf.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (0 : ℝ) < 2 * n := by positivity
  rw [Measure.cdf_map _ _ (h.forall_aemeasurable n)]
  congr 1
  ext ω
  simp [div_le_iff₀' hn']

namespace IsSimpleRandomWalk

variable {ξ : ℕ → Ω → ℤ}

/-- **The law of the last zero.** The last zero of a simple random walk up to time `2 * n` has the
law of twice a beta-binomial variable with `n` trials and shapes `1 / 2`. -/
theorem hasLaw_lastZero (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (lastZero ξ (2 * n)) ((betaBinomialMeasure n (1 / 2) (1 / 2)).map (2 * ·)) P :=
  have := (h.hasLaw 0).isProbabilityMeasure
  hasLaw_two_mul_betaBinomialMeasure_half
    (aemeasurable_lastZero fun i _ ↦ (h.hasLaw i).aemeasurable)
    fun _ hk ↦ h.measure_lastZero_eq_centralBinom hk

/-- **The law of the time spent positive.** The time a simple random walk spends positive up to time
`2 * n` has the law of twice a beta-binomial variable with `n` trials and shapes `1 / 2`, the same
law as the last zero. -/
theorem hasLaw_timePositive (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (timePositive ξ (2 * n)) ((betaBinomialMeasure n (1 / 2) (1 / 2)).map (2 * ·)) P :=
  have := (h.hasLaw 0).isProbabilityMeasure
  hasLaw_two_mul_betaBinomialMeasure_half (h.aemeasurable_timePositive _)
    fun _ hk ↦ h.measure_timePositive_eq_centralBinom hk

/-- Almost surely, the time a simple random walk spends positive up to time `2 * n` is even. -/
theorem ae_even_timePositive (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    ∀ᵐ ω ∂P, Even (timePositive ξ (2 * n) ω) := by
  rw [(h.hasLaw_timePositive n).ae_iff Measurable.of_discrete,
    ae_map_iff (measurable_const_mul 2).aemeasurable MeasurableSet.of_discrete]
  exact .of_forall even_two_mul

/-- **The arcsine law for the last zero** (Durrett, Theorem 4.9.5). The last zero of a simple random
walk up to time `2 * n`, divided by `2 * n`, converges in distribution to the arcsine law on
`[0, 1]`. -/
theorem tendstoInDistribution_lastZero_div [IsProbabilityMeasure P] (h : IsSimpleRandomWalk P ξ) :
    TendstoInDistribution (fun n ω ↦ (lastZero ξ (2 * n) ω : ℝ) / (2 * n)) atTop id (fun _ ↦ P)
      arcsineMeasure :=
  tendstoInDistribution_div_arcsineMeasure h.hasLaw_lastZero

/-- **The arcsine law for the time spent positive** (Durrett, Theorem 4.9.6). The time a simple
random walk spends positive up to time `2 * n`, divided by `2 * n`, converges in distribution to
the arcsine law on `[0, 1]`. -/
theorem tendstoInDistribution_timePositive_div [IsProbabilityMeasure P]
    (h : IsSimpleRandomWalk P ξ) :
    TendstoInDistribution (fun n ω ↦ (timePositive ξ (2 * n) ω : ℝ) / (2 * n)) atTop id
      (fun _ ↦ P) arcsineMeasure :=
  tendstoInDistribution_div_arcsineMeasure h.hasLaw_timePositive

/-- The probability that the last zero of a simple random walk up to time `2 * n` is at most
`2 * n * x` converges to `2 / π * arcsin √x`. This is `0` for `x ≤ 0` and `1` for `x ≥ 1`. -/
theorem tendsto_measureReal_lastZero_le (h : IsSimpleRandomWalk P ξ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (lastZero ξ (2 * n) ω : ℝ) ≤ 2 * n * x}) atTop
      (𝓝 (2 / Real.pi * Real.arcsin √x)) :=
  have := (h.hasLaw 0).isProbabilityMeasure
  tendsto_measureReal_le_arcsin h.hasLaw_lastZero x

/-- The probability that a simple random walk spends at most `2 * n * x` units of time positive up
to time `2 * n` converges to `2 / π * arcsin √x`. This is `0` for `x ≤ 0` and `1` for `x ≥ 1`. -/
theorem tendsto_measureReal_timePositive_le (h : IsSimpleRandomWalk P ξ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (timePositive ξ (2 * n) ω : ℝ) ≤ 2 * n * x}) atTop
      (𝓝 (2 / Real.pi * Real.arcsin √x)) :=
  have := (h.hasLaw 0).isProbabilityMeasure
  tendsto_measureReal_le_arcsin h.hasLaw_timePositive x

end IsSimpleRandomWalk

end TauCeti.Probability
