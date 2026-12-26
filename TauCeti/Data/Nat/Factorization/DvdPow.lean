/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Divisibility of powers from prime divisors

If `0 < n ≤ 2 ^ j`, then every prime in `n` occurs to exponent at most `j`.
Thus `n` divides `m ^ j` whenever each prime dividing `n` divides `m`.

A number with bounded exponents at `2` and `3`, and exponents below `m ≤ j * k + 1` at the primes
`p ≥ 5`, each of which divides `N` at least `j` times when it divides the number, divides
`2 ^ a * 3 ^ b * N ^ k`.
-/

public section

namespace Nat

/-- If `n` is nonzero and at most `2 ^ j`, and every prime dividing `n` divides `m`,
then `n` divides `m ^ j`. -/
theorem dvd_pow_of_le_two_pow_of_forall_prime_dvd (n : ℕ) {m j : ℕ} (hn : n ≠ 0)
    (hj : n ≤ 2 ^ j) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : n ∣ m ^ j := by
  refine (dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases k with _ | k
  · simp
  have hle : n.factorization p ≤ j :=
    factorization_le_of_le_pow (hj.trans (Nat.pow_le_pow_left hp.two_le j))
  have hkj := ((hp.pow_dvd_iff_le_factorization hn).mp hpk).trans hle
  have hpm := h p hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk)
  exact (pow_dvd_pow p hkj).trans (pow_dvd_pow_of_dvd hpm j)

/-- Let `x` satisfy `¬ 2 ^ (a + 1) ∣ x` and `¬ 3 ^ (b + 1) ∣ x`, and let no `p ^ m` divide `x` for a
prime `p ≥ 5`, where `m ≤ j * k + 1`. If `p ^ j ∣ N` for every prime `p ≥ 5` dividing `x`, then
`x ∣ 2 ^ a * 3 ^ b * N ^ k`. -/
theorem dvd_two_pow_mul_three_pow_mul_pow {x N a b j k m : ℕ}
    (h₂ : ¬ 2 ^ (a + 1) ∣ x) (h₃ : ¬ 3 ^ (b + 1) ∣ x)
    (hm : ∀ p, p.Prime → 5 ≤ p → ¬ p ^ m ∣ x) (hmk : m ≤ j * k + 1)
    (hN : ∀ p, p.Prime → 5 ≤ p → p ∣ x → p ^ j ∣ N) : x ∣ 2 ^ a * 3 ^ b * N ^ k := by
  have hx : x ≠ 0 := fun h => h₂ (h ▸ dvd_zero _)
  rcases eq_or_ne (N ^ k) 0 with hNk | hNk
  · simp [hNk]
  have h23 : 2 ^ a * 3 ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero a two_ne_zero) (pow_ne_zero b three_ne_zero)
  refine (factorization_le_iff_dvd hx (mul_ne_zero h23 hNk)).1 fun p => ?_
  by_cases hp : p.Prime
  swap; · simp [factorization_eq_zero_of_not_prime _ hp]
  rw [factorization_mul h23 hNk, factorization_mul (pow_ne_zero a two_ne_zero)
    (pow_ne_zero b three_ne_zero), prime_two.factorization_pow, prime_three.factorization_pow,
    factorization_pow]
  simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.single_apply]
  have hv {y : ℕ} (hy : y ≠ 0) (i : ℕ) : p ^ i ∣ y ↔ i ≤ y.factorization p :=
    hp.pow_dvd_iff_le_factorization hy
  rcases eq_or_ne p 2 with rfl | hp2
  · have := (hv hx (a + 1)).not.1 h₂
    simp only [↓reduceIte]
    omega
  rcases eq_or_ne p 3 with rfl | hp3
  · have := (hv hx (b + 1)).not.1 h₃
    simp only [↓reduceIte]
    omega
  have h5 := hp.five_le_of_ne_two_of_ne_three hp2 hp3
  have := (hv hx m).not.1 (hm p hp h5)
  have hf : 1 ≤ x.factorization p → j * k ≤ k * N.factorization p := fun h => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hN0 : N ≠ 0 := fun h0 => hNk (by rw [h0, zero_pow hk])
    exact (Nat.mul_comm j k).le.trans (Nat.mul_le_mul_left k ((hv hN0 j).1
      (hN p hp h5 (by simpa using (hv hx 1).2 h))))
  simp only [hp2, hp3, ite_false]
  omega

end Nat
