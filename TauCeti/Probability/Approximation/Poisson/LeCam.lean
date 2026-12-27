/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Approximation.Poisson.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Distributions.Poisson.TotalVariation

/-!
# Le Cam's inequality

The Bernoulli law on `{0, 1}` has more mass at `1` than the Poisson law of the same positive
mean. This excess accounts for all the disagreement in `bernoulliPoissonCoupling`, so the
coupling is optimal. Taking independent copies with possibly different success probabilities
and summing the coordinates gives Le Cam's bound for the Poisson-binomial law. For equal success
probabilities this compares `Bin(n, p)` with the Poisson law of mean `n p`; changing the mean of
the Poisson law to any other `r` costs at most `2 |n p - r|`.

We use the normalization in which the total variation distance between probability measures
is at most two. The sum laws are `map_sum_pi_bernoulliMeasure` and `map_sum_pi_poissonMeasure`.

## References

* L. Le Cam, *An approximation theorem for the Poisson binomial distribution*,
  Pacific Journal of Mathematics 10 (1960), 1181–1197, Theorem 1, p. 1183.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace TauCeti.Probability

/-- The exact total variation distance between a Bernoulli law on the natural numbers and
the Poisson law with the same mean. It is twice the probability of disagreement under
`bernoulliPoissonCoupling`. -/
@[simp] theorem tvDist_bernoulliMeasure_poissonMeasure (p : I) :
    tvDist (bernoulliMeasure (1 : ℕ) 0 p) (poissonMeasure (unitInterval.toNNReal p)) =
      2 * ((p : ℝ) * (1 - Real.exp (-(p : ℝ)))) := by
  have hc := isCoupling_bernoulliPoissonCoupling p
  have h := abs_measureReal_sub_le_tvDist_div_two hc.measure_univ_eq {1}
  rw [bernoulliMeasure_real_apply_singleton_left p one_ne_zero,
    ← bernoulliPoissonCoupling_real_setOf_ne_eq_sub] at h
  rw [← bernoulliPoissonCoupling_real_setOf_ne]
  exact le_antisymm hc.tvDist_le_two_mul_measureReal_ne (by linarith [(le_abs_self _).trans h])

/-- **Le Cam's inequality**. The total variation distance between the law of the sum of
independent Bernoulli trials and the Poisson law of the same mean is at most twice the sum
of the squared success probabilities. This includes empty families and zero rates. -/
theorem tvDist_poissonBinomialMeasure_le_two_mul_sum_sq {ι : Type*} [Fintype ι] (p : ι → I) :
    tvDist (poissonBinomialMeasure p) (poissonMeasure (∑ i, unitInterval.toNNReal (p i))) ≤
      2 * ∑ i, (p i : ℝ) ^ 2 := by
  rw [← map_sum_pi_bernoulliMeasure p,
    ← map_sum_pi_poissonMeasure (fun i ↦ unitInterval.toNNReal (p i))]
  refine (tvDist_map_le _ _ (by fun_prop)).trans ?_
  refine (tvDist_pi_le_two_mul_sum_measureReal_ne
    (fun i ↦ isCoupling_bernoulliPoissonCoupling (p i))).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  rw [bernoulliPoissonCoupling_real_setOf_ne_eq_sub]
  have h := abs_poissonMeasure_real_singleton_one_sub_le (unitInterval.toNNReal (p i))
  rw [unitInterval.coe_toNNReal, abs_sub_comm] at h
  exact (le_abs_self _).trans h

/-- **Le Cam's inequality for binomial laws.** The total variation distance between `Bin(n, p)`
and the Poisson law of mean `r` is at most `2 (n p² + |n p - r|)`. The second term vanishes when
the means agree, `r = n p`. -/
theorem tvDist_binomial_poissonMeasure_le (n : ℕ) (p : I) (r : ℝ≥0) :
    tvDist (binomial n p) (poissonMeasure r) ≤ 2 * (n * (p : ℝ) ^ 2 + |n * (p : ℝ) - r|) := by
  have hlecam := tvDist_poissonBinomialMeasure_le_two_mul_sum_sq fun _ : Fin n ↦ p
  simp only [poissonBinomialMeasure_const, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hlecam
  have hmean := tvDist_poissonMeasure_le (n * unitInterval.toNNReal p) r
  simp only [NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal] at hmean
  linarith [tvDist_triangle (binomial n p) (poissonMeasure (n * unitInterval.toNNReal p))
    (poissonMeasure r), Real.one_sub_le_exp_neg |n * (p : ℝ) - r|]

end TauCeti.Probability
