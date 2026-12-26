/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# The discrete arcsine law

The beta-binomial law with `n` trials and both shapes equal to `1 / 2` is the discrete arcsine
law: its mass at `k ≤ n` is `u k * u (n - k)`, where `u j = C(2 * j, j) / 4 ^ j` is the
probability that a simple random walk on the integers is at its starting point at time `2 * j`.

## Main statements

* `TauCeti.Probability.betaBinomialMeasure_half_real_singleton`,
  `TauCeti.Probability.betaBinomialMeasure_half_singleton`: the masses of the discrete arcsine law
  in terms of central binomial coefficients.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 6.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed.,
  Wiley, 1968, Chapter III, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat Real

namespace TauCeti.Probability

/-- The beta-binomial law with `n` trials and shapes `1 / 2` has mass
`C(2 * k, k) / 4 ^ k * C(2 * (n - k), n - k) / 4 ^ (n - k)` at `k ≤ n`. -/
theorem betaBinomialMeasure_half_real_singleton {n k : ℕ} (hk : k ≤ n) :
    (betaBinomialMeasure n (1 / 2) (1 / 2)).real {k} =
      k.centralBinom / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hΓ (j : ℕ) : Real.Gamma (1 / 2 + j) = j.centralBinom / 4 ^ j * j ! * √π := by
    rw [add_comm, Real.Gamma_nat_add_half_eq_factorial,
      ← Nat.centralBinom_mul_factorial_mul_factorial]
    push_cast
    field_simp
  have hchoose : ((k + m).choose k : ℝ) * k ! * m ! = (k + m)! := by
    exact_mod_cast Nat.choose_symm_add (a := k) (b := m) ▸
      Nat.add_choose_mul_factorial_mul_factorial k m
  rw [betaBinomialMeasure_real_singleton (by norm_num) (by norm_num), Nat.add_sub_cancel_left]
  simp only [beta]
  rw [Nat.cast_add, add_sub_cancel_left, hΓ, hΓ, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + k + (1 / 2 + m) = ((k + m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, ← hchoose, add_halves, Real.Gamma_one]
  have : ((k + m).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

/-- The `ENNReal` form of `TauCeti.Probability.betaBinomialMeasure_half_real_singleton`. -/
theorem betaBinomialMeasure_half_singleton {n k : ℕ} (hk : k ≤ n) :
    betaBinomialMeasure n (1 / 2) (1 / 2) {k} =
      k.centralBinom / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) := by
  have := isProbabilityMeasure_betaBinomialMeasure (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) n
  rw [← ofReal_measureReal, betaBinomialMeasure_half_real_singleton hk,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow]

end TauCeti.Probability
