/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Bernoulli.LikelihoodRatio
import TauCeti.InformationTheory.Hellinger.Kakutani
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Martingale.DensityProcess.InfinitePi
import TauCeti.Probability.ProductMeasure.AlmostEverywhere
import TauCeti.Probability.StrongLaw
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Infinitely many tosses of two coins

Consider two coins, which give `true` with probabilities `p` and `q`. After `n` tosses `x`, their
likelihood ratio is `∏ i < n, bernoulliLikelihoodRatio p q (x i)`, with factors `p / q` and
`(1 - p) / (1 - q)`. For `0 < q < 1` it is the density of the first `n` tosses of the first coin
with respect to those of the second one.

## Main results

* `TauCeti.infinitePi_bernoulliMeasure_mutuallySingular_iff`: the laws of infinitely many tosses of
  the two coins are mutually singular exactly when `p ≠ q`.
* `TauCeti.ae_tendsto_prod_bernoulliLikelihoodRatio_zero` and
  `TauCeti.ae_tendsto_prod_bernoulliLikelihoodRatio_top`: if `p ≠ q`, the likelihood ratio tends to
  `0` almost surely for the second coin and to `∞` almost surely for the first one.
* `TauCeti.ae_tendsto_log_prod_bernoulliLikelihoodRatio_div`: if `0 < p < 1` and `0 < q < 1`, then
  for tosses of a coin of parameter `r` the logarithm of the likelihood ratio divided by `n` tends
  almost surely to `r log (p / q) + (1 - r) log ((1 - p) / (1 - q))`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2, for the dichotomy.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory
open TauCeti.MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal Topology unitInterval

namespace TauCeti

variable {p q : I}

/-- The laws of infinitely many tosses of two coins are mutually singular exactly when the coins
have different parameters. -/
theorem infinitePi_bernoulliMeasure_mutuallySingular_iff {ι : Type*} [Infinite ι] :
    infinitePi (fun _ : ι ↦ Ber(true, false, p)) ⟂ₘ
      infinitePi (fun _ : ι ↦ Ber(true, false, q)) ↔ p ≠ q := by
  rw [infinitePi_const_mutuallySingular_iff, not_iff_not]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ rfl⟩
  simpa [measureReal_bernoulliMeasure_singleton] using congrArg (fun m ↦ m.real {true}) h

/-- If the coins have different parameters, the likelihood ratio of the first `n` tosses, of the
coin of parameter `p` to that of parameter `q`, tends to `0` almost surely for the latter. -/
theorem ae_tendsto_prod_bernoulliLikelihoodRatio_zero (hpq : p ≠ q) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)),
      Tendsto (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop (𝓝 0) := by
  by_cases hac : (q = 0 → p = 0) ∧ (q = 1 → p = 1)
  · exact (infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_zero
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      fun _ ↦ (withDensity_bernoulliLikelihoodRatio hac.1 hac.2).symm).1
        (infinitePi_bernoulliMeasure_mutuallySingular_iff.2 hpq)
  -- Otherwise the coin of parameter `q` always gives the same result, and the factors are all
  -- equal to some `c < 1`.
  rcases not_and_or.1 hac with h | h
  · obtain ⟨rfl, hp⟩ := Classical.not_imp.1 h
    have hc : bernoulliLikelihoodRatio p 0 false < 1 := by
      simpa using unitInterval.pos_iff_ne_zero.2 hp
    simpa [infinitePi_dirac, ae_dirac_eq] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  · obtain ⟨rfl, hp⟩ := Classical.not_imp.1 h
    have hc : bernoulliLikelihoodRatio p 1 true < 1 := by
      simpa using unitInterval.lt_one_iff_ne_one.2 hp
    simpa [infinitePi_dirac, ae_dirac_eq] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc

/-- If the coins have different parameters, the likelihood ratio of the first `n` tosses, of the
coin of parameter `p` to that of parameter `q`, tends to `∞` almost surely for the former. -/
theorem ae_tendsto_prod_bernoulliLikelihoodRatio_top (hpq : p ≠ q) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, p)),
      Tendsto (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop (𝓝 ∞) := by
  filter_upwards [ae_tendsto_prod_bernoulliLikelihoodRatio_zero hpq.symm,
    ae_forall_eval_infinitePi fun _ ↦ ae_bernoulliLikelihoodRatio_ne_zero p q] with x hx hx0
  -- The likelihood ratio is the inverse of the one with the two coins exchanged.
  have hinv (t : Bool) := inv_bernoulliLikelihoodRatio hpq.symm t
  have hx' := (continuous_inv.tendsto _).comp hx
  rw [ENNReal.inv_zero] at hx'
  refine hx'.congr fun n ↦ ?_
  rw [Function.comp_apply, ENNReal.prod_inv_distrib]
  · exact Finset.prod_congr rfl fun i _ ↦ hinv (x i)
  · exact fun i _ j _ _ ↦ .inr fun h ↦ hx0 j (by rw [← hinv, h, ENNReal.inv_top])

/-- If `0 < p < 1` and `0 < q < 1`, then for tosses of a coin of parameter `r` the logarithm of the
density of the first `n` tosses, divided by `n`, tends almost surely to
`r log (p / q) + (1 - r) log ((1 - p) / (1 - q))`. -/
theorem ae_tendsto_log_prod_bernoulliLikelihoodRatio_div (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (r : I) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, r)),
      Tendsto (fun n : ℕ ↦
          Real.log (∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)).toReal / n) atTop
        (𝓝 (r * Real.log (p / q) + (1 - r) * Real.log ((1 - p) / (1 - q)))) := by
  have hp0' : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hq0' : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.2 hq0
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hq1)
  have ht : (bernoulliLikelihoodRatio p q true).toReal = p / q := by
    simp [ENNReal.toReal_div, hp0'.le, hq0'.le]
  have hf : (bernoulliLikelihoodRatio p q false).toReal = (1 - p) / (1 - q) := by
    simp [ENNReal.toReal_div, hp1'.le, hq1'.le]
  have hne (t : Bool) : (bernoulliLikelihoodRatio p q t).toReal ≠ 0 := by
    cases t
    · exact hf ▸ (div_pos hp1' hq1').ne'
    · exact ht ▸ (div_pos hp0' hq0').ne'
  have hlln := strong_law_ae_infinitePi Ber(true, false, r)
    (f := fun t ↦ Real.log (bernoulliLikelihoodRatio p q t).toReal) .of_finite
  rw [integral_bernoulliMeasure, ht, hf, smul_eq_mul, smul_eq_mul] at hlln
  filter_upwards [hlln] with x hx
  refine hx.congr fun n ↦ ?_
  rw [ENNReal.toReal_prod, Real.log_prod fun i _ ↦ hne (x i), smul_eq_mul, inv_mul_eq_div]

end TauCeti
