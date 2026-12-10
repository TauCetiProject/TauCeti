/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
import TauCeti.Probability.Distributions.Beta.Measurability
import TauCeti.Probability.Kernel.Posterior

/-!
# The beta–binomial conjugate update

With the prior `Beta(a, b)` on a success probability `p` and the binomial likelihood of `n` trials,
the posterior after `k ≤ n` successes is `Beta(a + k, b + n - k)`. On `(0, 1)` the beta density
times the binomial mass `C(n, k) p ^ k (1 - p) ^ (n - k)` is the constant
`c = C(n, k) B(a + k, b + n - k) / B(a, b)` times the beta density with the updated shapes, so the
beta law reweighted by the binomial mass of `k` is `c • Beta(a + k, b + n - k)`. Its total mass
`c` is the marginal mass of `k`, the beta-binomial mass, and Bayes' formula at the atom `k`
(`ProbabilityTheory.posterior_apply_eq_setLIntegral_div`) identifies Mathlib's posterior kernel
at every `k ≤ n`.

## Main results

* `TauCeti.Probability.withDensity_binomial_betaMeasure`: reweighting `Beta(a, b)` by the binomial
  mass of `k` gives `c • Beta(a + k, b + n - k)`.
* `TauCeti.Probability.posterior_binomial_betaMeasure`: the posterior of the binomial kernel
  under the prior `Beta(a, b)` at `k ≤ n` is `Beta(a + k, b + n - k)`.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin,
  *Bayesian Data Analysis*, 3rd ed., CRC Press, 2013, §2.4, p. 35.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- **Beta law reweighted by a binomial mass.** For positive shapes `a`, `b`, the beta law
`Beta(a, b)` with density the binomial mass `P(Bin(n, p) = k)` is
`c • Beta(a + k, b + n - k)` with `c = C(n, k) B(a + k, b + n - k) / B(a, b)`. For `k > n` both
sides vanish, since then `C(n, k) = 0`. -/
theorem withDensity_binomial_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    (betaMeasure a b).withDensity (fun p => binomial n (projIcc 0 1 zero_le_one p) {k}) =
      ENNReal.ofReal (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) •
        betaMeasure (a + k) (b + (n - k : ℕ)) := by
  have hak : 0 < a + k := by positivity
  have hbk : 0 < b + (n - k : ℕ) := by positivity
  have hg : Measurable fun p : ℝ => binomial n (projIcc 0 1 zero_le_one p) {k} :=
    (Measure.measurable_coe (measurableSet_singleton k)).comp (by fun_prop)
  rw [betaMeasure_eq_withDensity_ofReal a b, betaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_betaPDFReal a b).ennreal_ofReal hg,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext p
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : 0 < p ∧ p < 1
  · rw [binomial_singleton, projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩,
      ← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb p),
      ← ENNReal.ofReal_mul (by have := beta_pos ha hb; have := beta_pos hak hbk; positivity)]
    congr 1
    simp only [betaPDFReal, ite_eq_left hp]
    rw [add_sub_right_comm a, Real.rpow_add hp.1, Real.rpow_natCast, add_sub_right_comm b,
      Real.rpow_add (sub_pos.2 hp.2), Real.rpow_natCast]
    have := (beta_pos ha hb).ne'
    have := (beta_pos hak hbk).ne'
    field_simp
  · simp [betaPDFReal, hp]

/-- **Beta–binomial conjugacy.** With the prior `Beta(a, b)` on the success probability, `a`,
`b > 0`, and the binomial kernel of `n` trials (with the probability clamped to `[0, 1]`), the
posterior after `k ≤ n` successes is `Beta(a + k, b + n - k)`. For `k > n` the observation has
marginal mass `0` and the posterior is not determined there. -/
theorem posterior_binomial_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (π : Measure ℝ) [IsProbabilityMeasure π] (hπ : π = betaMeasure a b)
    (κ : Kernel ℝ ℕ) [IsMarkovKernel κ]
    (hκ : ∀ p, κ p = binomial n (Set.projIcc 0 1 zero_le_one p)) :
    ∀ k ≤ n, (κ†π) k = betaMeasure (a + k) (b + (n - k : ℕ)) := by
  intro k hk
  subst hπ
  have hak : 0 < a + k := by positivity
  have hbk : 0 < b + (n - k : ℕ) := by positivity
  set c := (n.choose k : ℝ) * beta (a + k) (b + (n - k : ℕ)) / beta a b
  have hc : 0 < c := by
    have := beta_pos ha hb
    have := beta_pos hak hbk
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    positivity
  have hdens : (betaMeasure a b).withDensity (fun p => κ p {k}) =
      ENNReal.ofReal c • betaMeasure (a + k) (b + (n - k : ℕ)) := by
    simp only [hκ]
    exact withDensity_binomial_betaMeasure ha hb n k
  have hset (s : Set ℝ) (hs : MeasurableSet s) :
      ∫⁻ p in s, κ p {k} ∂betaMeasure a b =
        ENNReal.ofReal c * betaMeasure (a + k) (b + (n - k : ℕ)) s := by
    rw [← withDensity_apply _ hs, hdens, smul_apply, smul_eq_mul]
  have hmarg : (κ ∘ₘ betaMeasure a b) {k} = ENNReal.ofReal c := by
    have := isProbabilityMeasureBeta hak hbk
    rw [Measure.bind_apply (measurableSet_singleton k) κ.measurable.aemeasurable,
      ← setLIntegral_univ, hset _ MeasurableSet.univ, measure_univ, mul_one]
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  ext s hs
  rw [posterior_apply_eq_setLIntegral_div (hmarg ▸ hc0) hs, hset s hs, hmarg,
    mul_comm, ENNReal.mul_div_cancel_right hc0 ENNReal.ofReal_ne_top]

end TauCeti.Probability
