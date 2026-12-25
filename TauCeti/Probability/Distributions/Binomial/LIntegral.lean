/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Lower integrals against the binomial distribution

Mathlib computes Bochner integrals against `ProbabilityTheory.binomial n p` and its mean. This
file gives the `ℝ≥0∞`-valued counterparts, which apply to functions such as entropies that may be
infinite: a lower integral against `Bin(n, p)` is a binomially weighted finite sum, and the mean of
`Bin(n, p)` as a lower integral is `p n`. For `p = 1/2` the weights are `C(n, k) / 2ⁿ`.

## Main results

* `TauCeti.Probability.lintegral_binomial`: `∫⁻ k, g k ∂Bin(n, p)` as a finite weighted sum.
* `TauCeti.Probability.lintegral_natCast_binomial`: `∫⁻ k, k ∂Bin(n, p) = p n`.
* `TauCeti.Probability.lintegral_binomial_half`: `∫⁻ k, g k ∂Bin(n, 1/2) = 2⁻ⁿ ∑ₖ C(n, k) g k`.
* `TauCeti.Probability.lintegral_natCast_binomial_half`: `∫⁻ k, k ∂Bin(n, 1/2) = n / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

/-- Lower integrals against `Bin(n, p)` are the binomially weighted finite sums. -/
theorem lintegral_binomial (n : ℕ) (p : unitInterval) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂binomial n p =
      ∑ k ∈ Iic n, ENNReal.ofReal (n.choose k * p ^ k * (1 - p) ^ (n - k)) * g k := by
  rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The mean of `Bin(n, p)` as a lower integral: `∫⁻ k, k ∂Bin(n, p) = p n`. -/
theorem lintegral_natCast_binomial (n : ℕ) (p : unitInterval) :
    ∫⁻ k, (k : ℝ≥0∞) ∂binomial n p = ENNReal.ofReal p * n := by
  have hmean : ∫ k, (k : ℝ) ∂binomial n p = p * n :=
    integral_of_hasLaw_binomial (HasLaw.mk (by fun_prop) rfl)
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (unitInterval.nonneg p), ← hmean,
    ofReal_integral_eq_lintegral_ofReal (integrable_binomial _)
      (.of_forall fun k ↦ Nat.cast_nonneg k)]
  simp_rw [ENNReal.ofReal_natCast]

/-- Lower integrals against `Bin(n, 1/2)` are the sums weighted by `C(n, k) / 2ⁿ`. -/
theorem lintegral_binomial_half (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂binomial n unitInterval.half =
      ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ k ∈ range (n + 1), n.choose k * g k := by
  rw [lintegral_binomial, ← Nat.range_succ_eq_Iic, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hreal : (n.choose k : ℝ) * (unitInterval.half : ℝ) ^ k *
      (1 - (unitInterval.half : ℝ)) ^ (n - k) = n.choose k * ((2 : ℝ) ^ n)⁻¹ := by
    rw [unitInterval.coe_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (mem_range_succ_iff.1 hk), one_div, inv_pow]
  rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
  ring

/-- The mean of `Bin(n, 1/2)` as a lower integral: `∫⁻ k, k ∂Bin(n, 1/2) = n / 2`. -/
theorem lintegral_natCast_binomial_half (n : ℕ) :
    ∫⁻ k, (k : ℝ≥0∞) ∂binomial n unitInterval.half = n / 2 := by
  rw [lintegral_natCast_binomial, unitInterval.coe_half, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]

end TauCeti.Probability
