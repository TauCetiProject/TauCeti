/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Data.Nat.Squarefree

/-!
# The product of the primes up to `n` that do not divide `k`

Write `P(n, k) = ∏_{p ≤ n, p ∤ k} p`, the sieving product of the primes up to `n` that do not
divide a modulus `k`. Its divisors are coprime to `k`, and its divisors `l ≤ n` are exactly the
squarefree `1 ≤ l ≤ n` coprime to `k`.

## Main results

* `TauCeti.Nat.coprime_of_dvd_prod_primesLE_filter`: a divisor of `P(n, k)` is coprime to `k`.
* `TauCeti.Nat.filter_le_divisors_prod_primesLE_filter`: the divisors `l ≤ n` of `P(n, k)` are
  the squarefree `1 ≤ l ≤ n` coprime to `k`.
* `TauCeti.Nat.sum_filter_le_divisors_prod_primesLE_filter`: hence a sum over them is a sum over
  the `1 ≤ l ≤ n` coprime to `k`, weighted by `μ(l)²`.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TauCeti.Nat

/-- A divisor of the product of the primes `p ≤ n` that do not divide `k` is coprime to `k`. -/
theorem coprime_of_dvd_prod_primesLE_filter {n k d : ℕ}
    (hd : d ∣ ∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p) : d.Coprime k := by
  refine Nat.Coprime.coprime_dvd_left hd (Nat.Coprime.prod_left fun p hp ↦ ?_)
  obtain ⟨hp, hpk⟩ := mem_filter.1 hp
  exact ((Nat.mem_primesLE.1 hp).2.coprime_iff_not_dvd).2 hpk

/-- The divisors `l ≤ n` of the product of the primes `p ≤ n` that do not divide `k` are the
squarefree `1 ≤ l ≤ n` coprime to `k`. -/
theorem filter_le_divisors_prod_primesLE_filter (n k : ℕ) :
    (∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p).divisors.filter (· ≤ n) =
      (Icc 1 n).filter fun l ↦ l.Coprime k ∧ Squarefree l := by
  have hs : ∀ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p.Prime := fun p hp ↦
    (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  have hsq := Nat.squarefree_prod_of_prime hs
  ext l
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hP⟩, hln⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hP), hln⟩,
      coprime_of_dvd_prod_primesLE_filter hl, hsq.squarefree_of_dvd hl⟩
  · rintro ⟨⟨-, hln⟩, hcop, hl⟩
    refine ⟨⟨(Nat.dvd_prod_iff_primeFactors_subset hs hl).2 fun p hp ↦ ?_, hsq.ne_zero⟩, hln⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hp).trans hln, hpp⟩,
      hpp.coprime_iff_not_dvd.1 (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩

/-- A sum over the divisors `l ≤ n` of the product of the primes `p ≤ n` that do not divide `k`
is a sum over the `1 ≤ l ≤ n` coprime to `k`, weighted by `μ(l)²`. -/
theorem sum_filter_le_divisors_prod_primesLE_filter {R : Type*} [CommRing R] (n k : ℕ)
    (g : ℕ → R) :
    ∑ l ∈ (∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p).divisors with l ≤ n, g l =
      ∑ l ∈ Icc 1 n with l.Coprime k, (μ l : R) ^ 2 * g l := by
  rw [filter_le_divisors_prod_primesLE_filter, ← filter_filter, sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs with hl
  · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hl, Int.cast_one, one_mul]
  · rw [moebius_eq_zero_of_not_squarefree hl, Int.cast_zero, zero_pow two_ne_zero, zero_mul]

end TauCeti.Nat
