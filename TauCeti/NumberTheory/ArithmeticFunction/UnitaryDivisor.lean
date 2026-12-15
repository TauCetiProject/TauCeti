/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Data.Nat.ExactDivisor

/-!
# The unitary divisor sum

`TauCeti.unitaryDivisorSum` is the unitary analogue of the ordinary divisor sum
`ArithmeticFunction.sigma 1`: it sums the divisors satisfying `TauCeti.Nat.IsExactDivisor`.
Its value at `1` is `1` (`TauCeti.unitaryDivisorSum_one`), and at a prime power
`p ^ a` with `0 < a` it is `p ^ a + 1` (`TauCeti.unitaryDivisorSum_prime_pow`).
It is bounded above by the ordinary divisor sum (`TauCeti.unitaryDivisorSum_le_sigma`).
-/

public section
namespace TauCeti

/-- The unitary divisor sum `σ*(n)` sums the divisors `d` of `n` coprime to `n / d`.
It is zero at `0`, since `Nat.divisors 0` is empty. -/
def unitaryDivisorSum : ArithmeticFunction ℕ :=
  ⟨fun n ↦ ∑ d ∈ n.divisors.filter (Nat.IsExactDivisor · n), d, by simp⟩

/-- The unitary divisor sum is the sum over divisors satisfying `Nat.IsExactDivisor`. -/
theorem unitaryDivisorSum_eq_sum_isExactDivisor (n : ℕ) :
    unitaryDivisorSum n = ∑ d ∈ n.divisors.filter (Nat.IsExactDivisor · n), d := by
  rw [unitaryDivisorSum, ArithmeticFunction.coe_mk]

/-- The unitary divisor sum at `1` is `1`. -/
@[simp]
theorem unitaryDivisorSum_one : unitaryDivisorSum 1 = 1 := by
  simp only [unitaryDivisorSum_eq_sum_isExactDivisor, Nat.divisors_one, Finset.filter_singleton,
    Nat.isExactDivisor_one, ite_true, Finset.sum_singleton]

/-- If `p` is prime and `0 < a`, then `unitaryDivisorSum (p ^ a) = p ^ a + 1`. -/
theorem unitaryDivisorSum_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    unitaryDivisorSum (p ^ a) = p ^ a + 1 := by
  have hne : p ^ a ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt ha.ne')
  rw [unitaryDivisorSum_eq_sum_isExactDivisor, Nat.divisors_filter_isExactDivisor_prime_pow hp,
    Finset.sum_insert, Finset.sum_singleton]
  simpa only [Finset.mem_singleton] using hne

/-- The sum over unitary divisors is at most the ordinary divisor sum `σ(n)`. -/
theorem unitaryDivisorSum_le_sigma (n : ℕ) :
    unitaryDivisorSum n ≤ ArithmeticFunction.sigma 1 n := by
  simp only [unitaryDivisorSum_eq_sum_isExactDivisor, ArithmeticFunction.sigma_apply, pow_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ ↦
    Nat.zero_le d

end TauCeti
