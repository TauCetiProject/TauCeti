/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Squarefree

/-!
# Integers whose totient is a power of two

This file characterises the natural numbers `n` whose Euler totient `φ(n)` is a power of `2`:
they are exactly the numbers `n = 2ᵏ p₁ ⋯ p_r` with `p₁, …, p_r` distinct Fermat primes
`pᵢ = 2^{2^{mᵢ}} + 1` (the exponent `mᵢ = 0`, giving `pᵢ = 3`, is allowed). By the theorem of
Gauss and Wantzel this is the list of `n` for which the regular `n`-gon can be constructed with
ruler and compass, since `[ℚ(e^{2πi/n}) : ℚ] = φ(n)`.

The proof writes `n = 2ᵏ m` with `m` odd. If `φ(n)` is a power of `2`, then so are `φ(p) = p - 1`
and `φ(p²) = p (p - 1)` for every prime `p` with `p ∣ n`, resp. `p² ∣ n`, because `φ` preserves
divisibility. Hence `m` is squarefree, and each odd prime factor `p = 2ʲ + 1` of `n` has `j` a
power of `2` (Mathlib's `Nat.pow_of_pow_add_prime`), so it is a Fermat number. Conversely, the
totient is multiplicative on the coprime factors `2ᵏ` and `p₁ ⋯ p_r`, with
`φ(p₁ ⋯ p_r) = ∏ (pᵢ - 1) = ∏ 2^{2^{mᵢ}}`.

## Main results

* `Nat.totient_eq_two_pow_iff`: `φ(n)` is a power of `2` if and only if `n = 2ᵏ ∏_{p ∈ s} p` for
  a finite set `s` of Fermat primes.
* `Nat.Prime.exists_eq_fermatNumber_of_sub_one_eq_two_pow`: an odd prime `p` with `p - 1` a power
  of `2` is a Fermat number.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Theorem 20.13, p. 234.
* J. S. Milne, *Fields and Galois Theory*, version 5.10, 2022, proof of Theorem 5.12, p. 67.
-/

public section

namespace Nat

/-- If `φ(n)` is a power of `2` and the prime `p` divides `n`, then `p - 1` is a power of `2`. -/
private theorem exists_sub_one_eq_two_pow_of_dvd {n p j : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hn : φ n = 2 ^ j) : ∃ a, p - 1 = 2 ^ a := by
  have h := totient_dvd_of_dvd hpn
  rw [totient_prime hp, hn, dvd_prime_pow prime_two] at h
  obtain ⟨a, -, ha⟩ := h
  exact ⟨a, ha⟩

/-- If `φ(n)` is a power of `2`, then no odd prime `p` has `p² ∣ n`: otherwise
`φ(p²) = p (p - 1)` would divide a power of `2`. -/
private theorem not_mul_self_dvd_of_totient_eq_two_pow {n p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : φ n = 2 ^ j) : ¬p * p ∣ n := by
  intro hpn
  have h := totient_dvd_of_dvd hpn
  rw [← sq, totient_prime_pow_succ hp, pow_one, hn] at h
  exact hp2 ((prime_dvd_prime_iff_eq hp prime_two).1
    (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p (p - 1)) h)))

/-- An odd prime `p` for which `p - 1` is a power of `2` is a Fermat number
`p = 2^{2^m} + 1`. Both hypotheses are needed: `2 - 1 = 2⁰` and `9 - 1 = 2³`. -/
theorem Prime.exists_eq_fermatNumber_of_sub_one_eq_two_pow {p a : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : p - 1 = 2 ^ a) : ∃ m, p = fermatNumber m := by
  have hp' : p = 2 ^ a + 1 := by have := hp.two_le; omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp2 (by omega)
  obtain ⟨m, rfl⟩ := pow_of_pow_add_prime one_lt_two ha0 (hp' ▸ hp)
  exact ⟨m, hp'⟩

/-- The totient of a power of `2` is a power of `2`. -/
private theorem totient_two_pow_mem_powers (k : ℕ) : φ (2 ^ k) ∈ Submonoid.powers 2 := by
  cases k with
  | zero => simp
  | succ k => exact ⟨k, by simp [totient_prime_pow_succ prime_two]⟩

/-- **Integers whose totient is a power of `2`**: `φ(n)` is a power of `2` exactly when
`n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes `pᵢ = 2^{2^{mᵢ}} + 1`, `mᵢ ≥ 0` (the number theory
of the Gauss–Wantzel theorem; Stewart, *Galois Theory*, Theorem 20.13). The decomposition is
unique, since Fermat numbers are odd. For `n = 0` both sides fail, as `φ(0) = 0`. -/
theorem totient_eq_two_pow_iff (n : ℕ) :
    (∃ k : ℕ, φ n = 2 ^ k) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  constructor
  · rintro ⟨j, hj⟩
    have hn : n ≠ 0 := by
      rintro rfl
      exact pow_ne_zero j two_ne_zero (totient_zero ▸ hj).symm
    obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn
    -- An odd prime factor of `m` is not `2`.
    have hne {p : ℕ} (hpm : p ∣ m) : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpm)
    have hsq : Squarefree m := squarefree_iff_prime_squarefree.2 fun p hp hpm =>
      not_mul_self_dvd_of_totient_eq_two_pow hp (hne (dvd_trans (dvd_mul_right p p) hpm)) hj
        (dvd_mul_of_dvd_right hpm _)
    refine ⟨k, m.primeFactors, fun p hp => ⟨prime_of_mem_primeFactors hp, ?_⟩,
      by rw [prod_primeFactors_of_squarefree hsq]⟩
    have hpm := dvd_of_mem_primeFactors hp
    have hp := prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := exists_sub_one_eq_two_pow_of_dvd hp (dvd_mul_of_dvd_right hpm _) hj
    exact hp.exists_eq_fermatNumber_of_sub_one_eq_two_pow (hne hpm) ha
  · rintro ⟨k, s, hs, rfl⟩
    suffices h : φ (2 ^ k * ∏ p ∈ s, p) ∈ Submonoid.powers 2 by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, hj.symm⟩
    have hcop : Coprime (2 ^ k) (∏ p ∈ s, p) := Coprime.pow_left k <|
      Coprime.prod_right fun p hp => by
        obtain ⟨-, m, rfl⟩ := hs p hp
        exact coprime_two_left.2 (odd_fermatNumber m)
    have hprod : φ (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
      have hP : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).1.ne_zero
      rw [totient_eq_div_primeFactors_mul, primeFactors_prod fun p hp => (hs p hp).1,
        Nat.div_self (Nat.pos_of_ne_zero hP), one_mul]
    rw [totient_mul hcop, hprod]
    refine Submonoid.mul_mem _ (totient_two_pow_mem_powers k) (Submonoid.prod_mem _ fun p hp => ?_)
    obtain ⟨-, m, rfl⟩ := hs p hp
    exact ⟨2 ^ m, by simp [fermatNumber]⟩

end Nat
