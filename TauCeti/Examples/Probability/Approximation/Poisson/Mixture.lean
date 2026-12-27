/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Approximation.Poisson.ChenStein
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Approximation.Poisson.Mixture
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Measurability

/-!
# Examples of Poisson approximation for mixtures of independent indicators

* Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each. The mean number
  of heads is `3/5`, and its law is within `2 (1 - e^(-3/5)) / 5 < 0.181` of `Po(3/5)`.
* Two equal fair indicators, that is, two tosses of a coin whose bias is `0` or `1`, with
  probability `1/2` each. Their number of heads is `0` or `2`, and the bound is `2 (1 - e^(-1))`.
  Here the dependence is as strong as possible, and the bound is far from small.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal unitInterval

namespace TauCeti.Examples.PoissonMixture

/-- The mixed binomial law of a coin whose bias is `a` or `b` with probability `1/2` each. -/
private theorem tvDist_two_point_le (a b : I) (n : ℕ) {m : ℝ≥0} (hm : ((a : ℝ) + b) / 2 = m) :
    tvDist ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial n q)
      (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m))) * ((n - 1) * (((a : ℝ) - b) ^ 2 / 4) / m + m) := by
  have h := tvDist_bind_binomial_le (π := bernoulliMeasure a b unitInterval.half) (q := id)
    aemeasurable_id (m := m) (by
      rw [integral_bernoulliMeasure, ← hm]
      simp only [unitInterval.coe_half, id_eq, smul_eq_mul]
      ring) n
  rw [TauCeti.Probability.variance_bernoulliMeasure] at h
  refine h.trans_eq ?_
  simp only [unitInterval.coe_half, id_eq]
  ring

/-- Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each: the law of the
number of heads is within `0.181` of `Po(3/5)`. -/
theorem tvDist_four_tosses_lt (a b : I) (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    tvDist ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial 4 q)
      (poissonMeasure (3 / 5)) < 0.181 := by
  have h := tvDist_two_point_le a b 4 (m := 3 / 20) (by rw [ha, hb]; norm_num)
  have hrate : ((4 : ℕ) * (3 / 20) : ℝ≥0) = 3 / 5 := by ext; norm_num
  rw [hrate, ha, hb] at h
  refine h.trans_lt ?_
  -- `e^(-3/5) > 0.5475`, because `e^3 < 0.5475^(-5)`
  have hexp : (0.5475 : ℝ) < Real.exp (-(3 / 5)) := by
    refine lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * -(3 / 5) = -((3 : ℕ) * 1) by norm_num,
      Real.exp_neg, Real.exp_natCast_mul, lt_inv_comm₀ (by norm_num) (by positivity)]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num)
  push_cast
  norm_num at hexp ⊢
  linarith

/-- Two equal fair indicators: their number of successes is `0` or `2` with probability `1/2` each,
and its law is within `2 (1 - e^(-1))` of `Po(1)`. -/
theorem tvDist_two_equal_indicators_le :
    tvDist (bernoulliMeasure 2 0 unitInterval.half) (poissonMeasure 1) ≤
      2 * (1 - Real.exp (-1)) := by
  have h := tvDist_two_point_le 1 0 2 (m := 1 / 2) (by norm_num)
  have hrate : ((2 : ℕ) * (1 / 2) : ℝ≥0) = 1 := by ext; norm_num
  have hlaw : ((bernoulliMeasure (1 : I) 0 unitInterval.half).bind fun q ↦ binomial 2 q) =
      bernoulliMeasure 2 0 unitInterval.half := by
    have hmeas : Measurable fun q : I ↦ binomial 2 q := by fun_prop
    ext s hs
    rw [Measure.bind_apply hs hmeas.aemeasurable, bernoulliMeasure_def, bernoulliMeasure_def,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac]
    simp
  rw [hrate, hlaw] at h
  refine h.trans_eq ?_
  norm_num

end TauCeti.Examples.PoissonMixture
