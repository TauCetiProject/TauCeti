/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Products of p-adic norms over a set of primes

For a positive integer `n`, the product over the primes dividing `n` is `1/n`.
Every extra prime contributes one. Omitting even one prime divisor strictly
increases the product.
-/

public section

open Finset

namespace padicNorm

variable {n : ℕ} {S : Finset ℕ}

/-- The finite part of the product formula for a positive natural number. -/
theorem prod_primeFactors (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, padicNorm p n = (n : ℚ)⁻¹ := by
  have h : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  conv_rhs => rw [h, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat,
    zpow_neg, zpow_natCast, Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]

/-- The finite product may be taken over any set of primes containing all divisors
that contribute to it. -/
theorem prod_eq_inv_of_primeFactors_subset (hn : n ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (h : n.primeFactors ⊆ S) : ∏ p ∈ S, padicNorm p n = (n : ℚ)⁻¹ := by
  rw [← prod_primeFactors hn]
  symm
  refine prod_subset h fun p hp hpn ↦ ?_
  have : Fact p.Prime := ⟨hS p hp⟩
  exact (padicNorm.nat_eq_one_iff n).mpr fun hd ↦
    hpn (Nat.mem_primeFactors.mpr ⟨hS p hp, hd, hn⟩)

/-- Missing a prime divisor costs a strict factor, regardless of the other
primes included in the product. -/
theorem inv_lt_prod_of_not_primeFactors_subset (hS : ∀ p ∈ S, p.Prime)
    (h : ¬ n.primeFactors ⊆ S) : (n : ℚ)⁻¹ < ∏ p ∈ S, padicNorm p n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨p, hp, hpS⟩ := not_subset.mp h
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hT (q : ℕ) (hq : q ∈ S ∪ n.primeFactors) : q.Prime :=
    (mem_union.mp hq).elim (hS q) Nat.prime_of_mem_primeFactors
  calc
    _ = ∏ q ∈ S ∪ n.primeFactors, padicNorm q n :=
      (prod_eq_inv_of_primeFactors_subset hn hT subset_union_right).symm
    _ ≤ ∏ q ∈ insert p S, padicNorm q n := by
      refine prod_le_prod_of_subset_of_le_one₀
        (insert_subset (mem_union_right _ hp) subset_union_left)
        (fun _ _ ↦ padicNorm.nonneg _) fun q hq _ ↦ ?_
      have : Fact q.Prime := ⟨hT q hq⟩
      exact padicNorm.of_nat n
    _ < _ := by
      rw [prod_insert hpS]
      refine mul_lt_of_lt_one_left (prod_pos fun q hq ↦ ?_)
        ((padicNorm.nat_lt_one_iff n).mpr (Nat.dvd_of_mem_primeFactors hp))
      have : Fact q.Prime := ⟨hS q hq⟩
      exact (padicNorm.nonneg _).lt_of_ne
        (padicNorm.ne_zero (Nat.cast_ne_zero.mpr hn)).symm

/-- An integer has norm at most one even for the total function at a nonprime base. -/
theorem int_le_one (p : ℕ) (z : ℤ) : padicNorm p z ≤ 1 := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hz), padicValRat.of_int]
  rcases p.eq_zero_or_pos with rfl | hp
  · rcases (padicValInt 0 z).eq_zero_or_pos with h | h
    · simp [h]
    · simp [zero_pow h.ne']
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp) (by simp)

/-- A known divisor of an integer gives an upper bound for the product,
even if the integer is zero or the set contains nonprime indices. -/
theorem prod_le_inv_of_dvd {z : ℤ} (hn : n ≠ 0)
    (h : n.primeFactors ⊆ S) (hd : (n : ℤ) ∣ z) :
    ∏ p ∈ S, padicNorm p z ≤ (n : ℚ)⁻¹ := by
  refine (prod_le_prod_of_subset_of_le_one₀ h
    (fun _ _ ↦ padicNorm.nonneg _) (fun p _ _ ↦ int_le_one p z)).trans ?_
  obtain ⟨k, rfl⟩ := hd
  rw [← prod_primeFactors hn]
  refine prod_le_prod₀ (fun _ _ ↦ padicNorm.nonneg _) fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [Int.cast_mul, Int.cast_natCast, padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int k)

end padicNorm
