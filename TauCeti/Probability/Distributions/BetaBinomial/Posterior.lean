/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
import TauCeti.Probability.Distributions.Beta.PowerBias
import TauCeti.Probability.Kernel.Posterior

/-!
# The beta–binomial conjugate update

With the prior `Beta(a, b)` on a success probability `p` and the binomial likelihood of `n` trials,
the posterior after `k ≤ n` successes is `Beta(a + k, b + n - k)`. On `(0, 1)` the beta density
times the binomial mass `C(n, k) p ^ k (1 - p) ^ (n - k)` is the constant
`c = C(n, k) B(a + k, b + n - k) / B(a, b)` times the beta density with the updated shapes
(`TauCeti.Probability.withDensity_rpow_mul_one_sub_rpow_betaMeasure`), so the beta law reweighted
by the binomial mass of `k` is `c • Beta(a + k, b + n - k)`. Its total mass `c` is the marginal
mass of `k`, the beta-binomial mass, and Bayes' formula at the atom `k`
(`ProbabilityTheory.posterior_apply_eq_of_withDensity_eq_smul`) identifies Mathlib's posterior
kernel at every `k ≤ n`.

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
  -- On `(0, 1)` the binomial mass of `k` is `C(n, k) p ^ k (1 - p) ^ (n - k)`.
  have hlik : (fun p => binomial n (projIcc 0 1 zero_le_one p) {k}) =ᵐ[betaMeasure a b]
      ENNReal.ofReal (n.choose k) •
        fun p => ENNReal.ofReal (p ^ (k : ℝ) * (1 - p) ^ ((n - k : ℕ) : ℝ)) := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with p hp
    simp [binomial_singleton, projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩, ENNReal.ofReal_mul,
      mul_assoc]
  rw [withDensity_congr_ae hlik, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_rpow_mul_one_sub_rpow_betaMeasure hak hbk, smul_smul,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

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
  have := isProbabilityMeasureBeta hak hbk
  have hc : ENNReal.ofReal (n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b) ≠ 0 := by
    have := beta_pos ha hb
    have := beta_pos hak hbk
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine posterior_apply_eq_of_withDensity_eq_smul hc ?_
  simp only [hκ]
  exact withDensity_binomial_betaMeasure ha hb n k

end TauCeti.Probability
