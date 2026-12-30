/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Bernoulli
public import TauCeti.InformationTheory.RenyiDivergence.OneHalf
import TauCeti.InformationTheory.Hellinger.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Testing a fair coin against a biased coin

The laws `Ber (1/2)` and `Ber (1/4)` on `Bool` have Hellinger affinity `ρ = √(1/8) + √(3/8)`, about
`0.9659`, and the Rényi divergence of order `1/2` of the first from the second is `-2 log ρ`, about
`0.0693`. The least sum of the two error probabilities of a test between the two coins from `n`
tosses therefore lies between `ρ ^ (2 n) / 2` and `ρ ^ n`. For one toss it is `3/4`, and the bounds
are about `0.4665` and `0.9659`.

The coins that always give heads and always give tails show that the formula for the Rényi
divergence of Bernoulli laws needs its hypothesis: their divergence of order `1/2` is `∞`.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RenyiDivergenceExamples

/-- The law of a coin that gives `true` with probability `1/4`. -/
noncomputable def quarterCoin : Measure Bool := Ber(true, false, ⟨1 / 4, by norm_num, by norm_num⟩)

/-- The law of a fair coin. -/
noncomputable def fairCoin : Measure Bool := Ber(true, false, unitInterval.half)

/-- The law of the biased coin is the Bernoulli law of parameter `1/4`. -/
theorem quarterCoin_def :
    quarterCoin = Ber(true, false, ⟨1 / 4, by norm_num, by norm_num⟩) := by
  rw [quarterCoin]

/-- The law of the fair coin is the Bernoulli law of parameter `1/2`. -/
theorem fairCoin_def : fairCoin = Ber(true, false, unitInterval.half) := by
  rw [fairCoin]

instance : IsProbabilityMeasure quarterCoin := by rw [quarterCoin_def]; infer_instance

instance : IsProbabilityMeasure fairCoin := by rw [fairCoin_def]; infer_instance

/-- The Hellinger affinity of the two coins. -/
theorem hellingerAffinity_fairCoin_quarterCoin :
    hellingerAffinity fairCoin quarterCoin = √(1 / 8) + √(3 / 8) := by
  rw [fairCoin_def, quarterCoin_def,
    hellingerAffinity_bernoulliMeasure (measurableSet_singleton true) rfl (by simp)]
  norm_num

/-- The Rényi divergence of order `1/2` of the fair coin from the biased coin. -/
theorem toReal_renyiDiv_one_half_fairCoin_quarterCoin :
    (renyiDiv (1 / 2) fairCoin quarterCoin).toReal = -2 * log (√(1 / 8) + √(3 / 8)) := by
  rw [toReal_renyiDiv_one_half_eq_neg_two_mul_log_hellingerAffinity,
    hellingerAffinity_fairCoin_quarterCoin]

/-- The overlap of the laws of `n` tosses is at most `ρ ^ n`. -/
example (n : ℕ) :
    1 - tvDist (Measure.pi fun _ : Fin n ↦ fairCoin) (Measure.pi fun _ : Fin n ↦ quarterCoin) / 2 ≤
      (√(1 / 8) + √(3 / 8)) ^ n := by
  refine (one_sub_tvDist_pi_div_two_le_exp_neg_renyiDiv_one_half_div_two (Fin n)).trans_eq ?_
  rw [toReal_renyiDiv_one_half_fairCoin_quarterCoin, Fintype.card_fin,
    show -(n * (-2 * log (√(1 / 8) + √(3 / 8)))) / 2 = n * log (√(1 / 8) + √(3 / 8)) by ring,
    exp_natCast_mul, exp_log (by positivity)]

/-- The overlap of the laws of `n` tosses is at least `ρ ^ (2 n) / 2`. -/
example (n : ℕ) :
    (√(1 / 8) + √(3 / 8)) ^ (2 * n) / 2 ≤
      1 - tvDist (Measure.pi fun _ : Fin n ↦ fairCoin)
        (Measure.pi fun _ : Fin n ↦ quarterCoin) / 2 := by
  have h : ¬fairCoin ⟂ₘ quarterCoin := by
    rw [← hellingerAffinity_pos_iff, hellingerAffinity_fairCoin_quarterCoin]
    positivity
  refine le_of_eq_of_le ?_ (half_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_pi_div_two (Fin n) h)
  rw [toReal_renyiDiv_one_half_fairCoin_quarterCoin, Fintype.card_fin,
    show -(n * (-2 * log (√(1 / 8) + √(3 / 8)))) =
      (2 * n : ℕ) * log (√(1 / 8) + √(3 / 8)) by push_cast; ring,
    exp_natCast_mul, exp_log (by positivity)]

/-- The coins that always give `false` and always give `true` have infinite divergence. -/
example : renyiDiv (1 / 2) Ber(true, false, 0) Ber(true, false, 1) = ⊤ := by
  rw [renyiDiv_eq_top_iff_mutuallySingular (by norm_num) (by norm_num),
    Probability.mutuallySingular_bernoulliMeasure_iff (measurableSet_singleton true) rfl
      (by simp)]
  simp

end TauCeti.RenyiDivergenceExamples
