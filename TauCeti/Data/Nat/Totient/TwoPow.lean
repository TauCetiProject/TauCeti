/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Squarefree
import TauCeti.Data.Nat.Totient

/-!
# Integers whose totient is a power of two

Euler's totient `φ(n)` is a power of two exactly when `n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes
`pᵢ = 2 ^ 2 ^ mᵢ + 1`. This is the number theory behind the theorem of Gauss and Wantzel: the
regular `n`-gon can be constructed with ruler and compass exactly when `φ(n)` is a power of two,
so exactly when `n` has this form.

The proof writes `n = 2ᵏ o` with `o` odd. If `φ(n)` is a power of two, then so is `φ(d)` for every
divisor `d` of `n`. For an odd prime `p ∣ n` this rules out `p² ∣ n`, since `p ∣ φ(p²)`, so `o` is
squarefree, and it makes `φ(p) = p - 1` a power of two, so `p` is a Fermat number
(`Nat.pow_of_pow_add_prime`). Conversely the totient is multiplicative on the coprime factors
`2ᵏ` and `p₁ ⋯ p_r`, and `φ(pᵢ) = 2 ^ 2 ^ mᵢ`.

## Main results

* `Nat.Prime.exists_eq_fermatNumber_iff`: a prime `p ≠ 2` is a Fermat number exactly when `p - 1`
  is a power of two.
* `Nat.totient_eq_two_pow_iff`: `φ(n)` is a power of two exactly when `n` is a power of two times a
  product of distinct Fermat primes.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Theorem 20.13, p. 234.
* J. S. Milne, *Fields and Galois Theory*, version 5.10, 2022, proof of Theorem 5.12, p. 67.
-/

public section

namespace Nat

/-- A prime `p ≠ 2` is a Fermat number `2 ^ 2 ^ m + 1` exactly when `p - 1` is a power of two. -/
theorem Prime.exists_eq_fermatNumber_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ m, p = fermatNumber m) ↔ ∃ k, p - 1 = 2 ^ k := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨2 ^ m, by simp [hm, fermatNumber]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hp' : p = 2 ^ k + 1 := by have := hp.two_le; omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hp2 hp'
  obtain ⟨m, rfl⟩ := pow_of_pow_add_prime one_lt_two hk0 (hp' ▸ hp)
  exact ⟨m, hp'⟩

/-- If `φ(n)` is a power of two, then an odd prime `p` dividing `n` divides it only once, and `p`
is a Fermat number. -/
private theorem not_sq_dvd_and_exists_eq_fermatNumber_of_totient_eq_two_pow {n k p : ℕ}
    (hk : n.totient = 2 ^ k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    ¬ p ^ 2 ∣ n ∧ ∃ m, p = fermatNumber m := by
  -- The totient of every divisor of `n` divides `φ(n) = 2 ^ k`, so it is a power of two.
  have hdvd : ∀ d, d ∣ n → ∃ j, d.totient = 2 ^ j := fun d hd ↦
    ((dvd_prime_pow prime_two).1 (hk ▸ totient_dvd_of_dvd hd)).imp fun _ ↦ And.right
  refine ⟨fun hpn2 ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hdvd _ hpn2
    rw [totient_prime_pow_succ hp 1, pow_one] at hj
    exact hp2 ((prime_dvd_prime_iff_eq hp prime_two).1
      (hp.dvd_of_dvd_pow (hj ▸ dvd_mul_right p (p - 1))))
  · obtain ⟨j, hj⟩ := hdvd p hpn
    rw [totient_prime hp] at hj
    exact (hp.exists_eq_fermatNumber_iff hp2).2 ⟨j, hj⟩

/-- **Integers whose totient is a power of two**: `φ(n)` is a power of two exactly when
`n = 2ᵏ p₁ ⋯ p_r` for distinct Fermat primes `pᵢ = 2 ^ 2 ^ mᵢ + 1`, where `mᵢ = 0` is allowed. -/
theorem totient_eq_two_pow_iff (n : ℕ) :
    (∃ k : ℕ, n.totient = 2 ^ k) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  constructor
  · rintro ⟨k, hk⟩
    have hn : n ≠ 0 := by
      rintro rfl
      rw [totient_zero] at hk
      exact pow_ne_zero k two_ne_zero hk.symm
    obtain ⟨a, o, ho, rfl⟩ := exists_eq_two_pow_mul_odd hn
    have hodd : ∀ p, p ∣ o → p ≠ 2 := by
      rintro p hpo rfl
      exact ho.not_two_dvd_nat hpo
    -- The odd part `o` is squarefree, so it is the product of its prime factors.
    have hsq : Squarefree o := squarefree_iff_prime_squarefree.2 fun p hp hpp ↦ by
      have hpo := dvd_of_mul_left_dvd hpp
      refine (not_sq_dvd_and_exists_eq_fermatNumber_of_totient_eq_two_pow hk hp (hodd p hpo)
        (hpo.mul_left _)).1 ?_
      rw [sq]
      exact hpp.mul_left _
    refine ⟨a, o.primeFactors, fun p hp ↦ ?_, by rw [prod_primeFactors_of_squarefree hsq]⟩
    have hpo := dvd_of_mem_primeFactors hp
    exact ⟨prime_of_mem_primeFactors hp,
      (not_sq_dvd_and_exists_eq_fermatNumber_of_totient_eq_two_pow hk
        (prime_of_mem_primeFactors hp) (hodd p hpo) (hpo.mul_left _)).2⟩
  · rintro ⟨k, s, hs, rfl⟩
    have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦ (hs p hp).1
    have hcop : Coprime (2 ^ k) (∏ p ∈ s, p) :=
      Coprime.pow_left _ <| Coprime.prod_right fun p hp ↦ (coprime_primes prime_two (hprime p hp)).2
        (by obtain ⟨m, rfl⟩ := (hs p hp).2; exact (two_lt_fermatNumber m).ne)
    have hsq : Squarefree (∏ p ∈ s, p) := by
      have h := squarefree_prod_primeFactors (∏ p ∈ s, p)
      rwa [primeFactors_prod hprime] at h
    rw [totient_mul hcop, totient_eq_prod_primeFactors_sub_one hsq, primeFactors_prod hprime]
    -- Products of powers of two are powers of two.
    have hmul : ∀ a b : ℕ, (∃ i, a = 2 ^ i) → (∃ j, b = 2 ^ j) → ∃ l, a * b = 2 ^ l := by
      rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
      exact ⟨i + j, (pow_add 2 i j).symm⟩
    refine hmul _ _ ?_ (Finset.prod_induction _ _ hmul ⟨0, rfl⟩ fun p hp ↦ ?_)
    · cases k with
      | zero => exact ⟨0, by simp⟩
      | succ k => exact ⟨k, by simp [totient_prime_pow_succ prime_two]⟩
    · obtain ⟨m, rfl⟩ := (hs p hp).2
      exact ⟨2 ^ m, by simp [fermatNumber]⟩

end Nat
