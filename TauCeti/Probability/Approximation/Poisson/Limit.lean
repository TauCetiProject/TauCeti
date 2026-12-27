/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.InfinitelyDivisible.IidArray

/-!
# The Poisson limit theorem

If `n * p n → r`, then the number of successes in `n` independent trials of success probability
`p n` converges in distribution to the Poisson law of mean `r`
(`Filter.Tendsto.tendstoInDistribution_sum_bernoulliMeasure`). The usual choice is `p n = r / n`
(`TauCeti.tendstoInDistribution_sum_bernoulliMeasure_div`). In characteristic functions this is
`(1 + p n * (exp (i t) - 1)) ^ n → exp (r * (exp (i t) - 1))`. The trials are the coordinates of the
product space `Fin n → ℝ` under `Measure.pi`.

Mathlib's `ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop` is the convergence of the
binomial probabilities at each integer; here the laws of the sums converge weakly.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped NNReal Topology unitInterval

/-- **The Poisson limit theorem.** If `n * p n → r`, then the sum of `n` independent draws from the
Bernoulli law on `{0, 1}` of parameter `p n` converges in distribution to the Poisson law of mean
`r`. The mean `r` may be `0`, and then the limit is the point mass at `0`. -/
theorem Filter.Tendsto.tendstoInDistribution_sum_bernoulliMeasure {p : ℕ → I} {r : ℝ≥0}
    (h : Tendsto (fun n ↦ (n * p n : ℝ)) atTop (𝓝 r)) :
    TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ Ber((1 : ℝ), 0, p n)) Po(ℝ, r) := by
  refine tendstoInDistribution_iid_iff_tendsto_charFun_pow.2 fun t ↦ ?_
  rw [charFun_map_cast_poissonMeasure]
  -- the characteristic function of `Ber(1, 0, p n)` is `1 + p n * (exp (i t) - 1)`
  have hg : Tendsto (fun n : ℕ ↦ n * ((p n : ℂ) * (Complex.exp (t * Complex.I) - 1))) atTop
      (𝓝 (r * (Complex.exp (t * Complex.I) - 1))) := by
    simpa [mul_assoc] using h.ofReal.mul_const (Complex.exp (t * Complex.I) - 1)
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto hg).congr fun n ↦ ?_
  rw [Probability.charFun_bernoulliMeasure]
  ring_nf

/-- **The Poisson limit theorem for the parameters `r / n`.** The sum of `n` independent draws from
the Bernoulli law on `{0, 1}` of parameter `r / n`, truncated to `[0, 1]`, converges in distribution
to the Poisson law of mean `r`. The truncation only matters for `n < r`. -/
theorem TauCeti.tendstoInDistribution_sum_bernoulliMeasure_div {r : ℝ≥0} :
    TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one (r / n)))
      Po(ℝ, r) := by
  refine Tendsto.tendstoInDistribution_sum_bernoulliMeasure (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ⌈r⌉₊, eventually_ne_atTop 0] with n hn hn0
  have hr : (r / n : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast Nat.ceil_le.1 hn) n.cast_nonneg
  rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, hr⟩]
  field_simp
