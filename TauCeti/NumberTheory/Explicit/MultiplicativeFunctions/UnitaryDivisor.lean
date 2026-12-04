/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.Data.Nat.ExactDivisor

/-!
# The unitary divisor sum

`TauCeti.unitaryDivisorSum` sums the natural divisors that are coprime to their complements.
`Nat.Prime.divisors_filter_coprime_div_pow` identifies those divisors at a prime power using
`TauCeti.Nat.isExactDivisor_iff_factorization`. This gives `TauCeti.unitaryDivisorSum_prime_pow`.
The bound `TauCeti.unitaryDivisorSum_le_sigma` compares the sum with `ArithmeticFunction.sigma 1`.
-/

public section

/-- For a prime `p`, the unitary divisors of `p ^ a` are `1` and `p ^ a`.
These coincide if `a = 0`. -/
theorem Nat.Prime.divisors_filter_coprime_div_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.filter (fun d ↦ d.Coprime (p ^ a / d)) = {p ^ a, 1} := by
  have hpow : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hcop⟩
    obtain ⟨b, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hexact : TauCeti.Nat.IsExactDivisor (p ^ b) (p ^ a) := ⟨hd, hcop⟩
    have hb : b = 0 ∨ b = a := by
      simpa only [Nat.factorization_pow_self hp] using
        ((TauCeti.Nat.isExactDivisor_iff_factorization hpow).mp hexact).2 p
    rcases hb with rfl | rfl
    · exact .inr (pow_zero p)
    · exact .inl rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨dvd_rfl, hpow⟩, (TauCeti.Nat.isExactDivisor_self hpow).coprime⟩
    · exact ⟨⟨one_dvd _, hpow⟩, TauCeti.Nat.isExactDivisor_one.coprime⟩

namespace TauCeti

/-- The unitary divisor sum `σ*(n)` sums the divisors `d` of `n` coprime to `n / d`.
It is zero at `0`, since `Nat.divisors 0` is empty. -/
def unitaryDivisorSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d ↦ d.Coprime (n / d)), d

/-- The filtered divisor sum computing `unitaryDivisorSum n`. -/
@[simp]
theorem unitaryDivisorSum_def (n : ℕ) :
    unitaryDivisorSum n = ∑ d ∈ n.divisors.filter (fun d ↦ d.Coprime (n / d)), d :=
  unitaryDivisorSum.eq_def n

/-- The unitary divisor sum at `1` is `1`. -/
theorem unitaryDivisorSum_one : unitaryDivisorSum 1 = 1 := by
  simp [unitaryDivisorSum_def, Finset.filter_singleton]

/-- If `p` is prime and `0 < a`, then `unitaryDivisorSum (p ^ a) = p ^ a + 1`. -/
theorem unitaryDivisorSum_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    unitaryDivisorSum (p ^ a) = p ^ a + 1 := by
  have hne : p ^ a ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt ha.ne')
  rw [unitaryDivisorSum_def, hp.divisors_filter_coprime_div_pow, Finset.sum_insert,
    Finset.sum_singleton]
  simpa only [Finset.mem_singleton] using hne

/-- The sum over unitary divisors is at most the ordinary divisor sum `σ(n)`. -/
theorem unitaryDivisorSum_le_sigma (n : ℕ) :
    unitaryDivisorSum n ≤ ArithmeticFunction.sigma 1 n := by
  simp only [unitaryDivisorSum_def, ArithmeticFunction.sigma_apply, pow_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ ↦
    Nat.zero_le d

end TauCeti
