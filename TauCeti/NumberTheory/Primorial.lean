/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SmoothNumbers
import TauCeti.Data.Nat.Squarefree

/-!
# Coprimality to and divisibility by a primorial

The primorial `m#` is the product of the primes `p ≤ m`, so a natural number is coprime to it
exactly when it has no prime factor `p ≤ m`. This is the form in which sieves use the primorial:
the integers coprime to `m#` are the integers that survive sifting by the primes up to `m`.

## Main results

* `Nat.coprime_primorial_iff`: `n` is coprime to `m#` exactly when no prime `p ≤ m` divides `n`.
* `Nat.primorial_dvd_iff`: `m#` divides `n` exactly when every prime `p ≤ m` divides `n`.
* `Nat.Prime.not_dvd_primorial_add_one_mul`: a prime `p ≥ k + 2` does not divide
  `primorial (k + 1) * k`, for `0 < k`.
* `Nat.mem_divisors_primorial`: the divisors of `z#` are the squarefree `(z + 1)`-smooth numbers.
-/

public section

namespace Nat

/-- A natural number is coprime to the primorial `m#` exactly when no prime `p ≤ m` divides
it. -/
theorem coprime_primorial_iff {n m : ℕ} :
    n.Coprime (primorial m) ↔ ∀ p : ℕ, p.Prime → p ≤ m → ¬p ∣ n := by
  rw [← not_not (a := n.Coprime (primorial m)), Nat.Prime.not_coprime_iff_dvd]
  refine ⟨fun h p hp hpm hpn ↦ h ⟨p, hp, hpn, hp.dvd_primorial_iff.2 hpm⟩, ?_⟩
  rintro h ⟨p, hp, hpn, hpm⟩
  exact h p hp (hp.dvd_primorial_iff.1 hpm) hpn

/-- The primorial `m#` divides a natural number exactly when every prime `p ≤ m` divides it. -/
theorem primorial_dvd_iff {n m : ℕ} : primorial m ∣ n ↔ ∀ p : ℕ, p.Prime → p ≤ m → p ∣ n := by
  refine ⟨fun h p hp hpm ↦ (hp.dvd_primorial_iff.2 hpm).trans h, fun h ↦ ?_⟩
  refine Finset.prod_primes_dvd n (fun p hp ↦ (Finset.mem_filter.1 hp).2.prime) fun p hp ↦ ?_
  obtain ⟨hpr, hp⟩ := Finset.mem_filter.1 hp
  exact h p hp (Nat.le_of_lt_succ (Finset.mem_range.1 hpr))

/-- For `0 < k` and `k + 2 ≤ p`, the prime `p` does not divide `primorial (k + 1) * k`: every prime
factor of this number is at most `k + 1 < p`. By the theorem of von Staudt and Clausen, this number
clears the denominator of `B_k / k`, where `B_k` is the Bernoulli number. -/
theorem Prime.not_dvd_primorial_add_one_mul {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hkp : k + 2 ≤ p) : ¬p ∣ primorial (k + 1) * k := by
  rw [hp.dvd_mul, hp.dvd_primorial_iff, not_or]
  exact ⟨by omega, Nat.not_dvd_of_pos_of_lt hk (by omega)⟩

/-- The divisors of `primorial z` are the squarefree `(z + 1)`-smooth numbers. -/
theorem mem_divisors_primorial {z n : ℕ} :
    n ∈ (primorial z).divisors ↔ Squarefree n ∧ n ∈ smoothNumbers (z + 1) := by
  have key (hn : Squarefree n) : n ∣ primorial z ↔ n.primeFactors ⊆ primesLE z := by
    rw [primorial_eq_prod_primesLE]
    exact dvd_prod_iff_primeFactors_subset (fun _ hp ↦ prime_of_mem_primesLE hp) hn
  rw [mem_divisors, mem_smoothNumbers_iff_primeFactors_subset]
  exact ⟨fun h ↦
      have hn := (squarefree_primorial z).squarefree_of_dvd h.1
      ⟨hn, hn.ne_zero, (key hn).1 h.1⟩,
    fun h ↦ ⟨(key h.1).2 h.2.2, primorial_ne_zero z⟩⟩

/-- `35 = 5 * 7` is coprime to `4# = 6` and not to `5# = 30`. -/
example : Nat.Coprime 35 (primorial 4) ∧ ¬Nat.Coprime 35 (primorial 5) := by decide

/-- `30` is divisible by `5# = 30` and not by `7# = 210`. -/
example : primorial 5 ∣ 30 ∧ ¬primorial 7 ∣ 30 := by decide

end Nat
