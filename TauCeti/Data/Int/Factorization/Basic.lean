/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-!
# Factorization of integers

`Int.exists_eq_two_pow_mul_odd` writes a nonzero integer as `2 ^ k * m` with `m` odd, the integer
form of `Nat.exists_eq_two_pow_mul_odd`.

`Int.sum_primeFactors_mul_ite` splits a sum over the prime factors of `b * c` into a sum over the
prime factors of `c` and a sum over the prime factors of `b`.
-/

public section

namespace Int

/-- A nonzero integer is a power of two times an odd integer. -/
theorem exists_eq_two_pow_mul_odd {n : ℤ} (hn : n ≠ 0) :
    ∃ k : ℕ, ∃ m : ℤ, Odd m ∧ n = 2 ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (natAbs_ne_zero.2 hn)
  have hm' : Odd (m : ℤ) := by exact_mod_cast hm
  rcases natAbs_eq n with h' | h'
  · exact ⟨k, m, hm', by rw [h', h]; push_cast; ring⟩
  · exact ⟨k, -m, hm'.neg, by rw [h', h]; push_cast; ring⟩

/-- For nonzero integers `b` and `c`, summing `f` at the prime factors of `b * c` that divide `c`
and `g` at those that divide `b` gives the sum of `f` over the prime factors of `c` plus the sum of
`g` over the prime factors of `b`. -/
theorem sum_primeFactors_mul_ite {M : Type*} [AddCommMonoid M] {b c : ℤ} (hb : b ≠ 0)
    (hc : c ≠ 0) (f g : ℕ → M) :
    ∑ p ∈ (b * c).natAbs.primeFactors,
        ((if (p : ℤ) ∣ c then f p else 0) + if (p : ℤ) ∣ b then g p else 0) =
      (∑ p ∈ c.natAbs.primeFactors, f p) + ∑ p ∈ b.natAbs.primeFactors, g p := by
  have hfilter {n : ℤ} (hn : n ∣ b * c) :
      {p ∈ (b * c).natAbs.primeFactors | ((p : ℕ) : ℤ) ∣ n} = n.natAbs.primeFactors := by
    simpa only [Int.natCast_dvd] using
      Nat.primeFactors_filter_dvd_of_dvd (by simp [hb, hc]) (natAbs_dvd_natAbs.mpr hn)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    hfilter (dvd_mul_left c b), hfilter (dvd_mul_right b c)]

end Int
