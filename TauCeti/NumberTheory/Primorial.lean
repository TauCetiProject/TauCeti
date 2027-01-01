/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.Squarefree

/-!
# Coprimality to and divisibility by a primorial

The primorial `m#` is the product of the primes `p ≤ m`, so a natural number is coprime to it
exactly when it has no prime factor `p ≤ m`. This is the form in which sieves use the primorial:
the integers coprime to `m#` are the integers that survive sifting by the primes up to `m`.

## Main results

* `Nat.coprime_primorial_iff`: `n` is coprime to `m#` exactly when no prime `p ≤ m` divides `n`.
* `Nat.primorial_dvd_iff`: `m#` divides `n` exactly when every prime `p ≤ m` divides `n`.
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

/-- The divisors of `primorial z` are the squarefree `(z + 1)`-smooth numbers. -/
theorem mem_divisors_primorial {z n : ℕ} :
    n ∈ (primorial z).divisors ↔ Squarefree n ∧ n ∈ smoothNumbers (z + 1) := by
  have hP : primorial z ≠ 0 := (primorial_pos z).ne'
  constructor
  · intro h
    have hd := dvd_of_mem_divisors h
    refine ⟨Squarefree.squarefree_of_dvd hd (squarefree_primorial z), ?_⟩
    rw [mem_smoothNumbers_iff_primeFactors_subset]
    refine ⟨(pos_of_mem_divisors h).ne', ?_⟩
    have hsub := primeFactors_mono hd hP
    rwa [primeFactors_primorial] at hsub
  · rintro ⟨hsq, hsm⟩
    have hsub : n.primeFactors ⊆ primesLE z :=
      (mem_smoothNumbers_iff_primeFactors_subset.1 hsm).2
    refine mem_divisors.2 ⟨?_, hP⟩
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) hsub
    rwa [Nat.prod_primeFactors_of_squarefree hsq, ← primorial_eq_prod_primesLE] at h

/-- `35 = 5 * 7` is coprime to `4# = 6` and not to `5# = 30`. -/
example : Nat.Coprime 35 (primorial 4) ∧ ¬Nat.Coprime 35 (primorial 5) := by decide

/-- `30` is divisible by `5# = 30` and not by `7# = 210`. -/
example : primorial 5 ∣ 30 ∧ ¬primorial 7 ∣ 30 := by decide

end Nat
