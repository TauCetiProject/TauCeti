/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.ArithmeticFunction.Misc

/-!
# An upper mean bound from growth along prime powers

If a nonnegative function increases by at most a factor of K when multiplied by
a prime power, Chebyshev's bound turns its logarithmically weighted sum into an
upper bound on the ordinary partial sum. This applies to strong multiplicative
weights, including weights vanishing on selected primes.
-/

open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.zeta

namespace TauCeti

private theorem sum_log_eq (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n * f n =
      ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N / m), Λ d * f (m * d) := by
  have H := sum_Ioc_mul_smul_eq_sum_sum (ζ : ArithmeticFunction ℝ) vonMangoldt f N
  rw [zeta_mul_vonMangoldt] at H
  simp only [log_apply, smul_eq_mul] at H
  rw [H]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [natCoe_apply, zeta_apply_ne (mem_Ioc.mp hm).1.ne', Nat.cast_one, one_mul]

private theorem inner_sum_le {f : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ m d, 0 < m → IsPrimePow d → f (m * d) ≤ K * f m)
    (N m : ℕ) (hm : 0 < m) :
    ∑ d ∈ Ioc 0 (N / m), Λ d * f (m * d) ≤
      K * (Real.log 4 + 4) * N * (f m / m) := by
  have hc := Chebyshev.psi_le_const_mul_self
    (show 0 ≤ (N : ℝ) / m by positivity)
  rw [Chebyshev.psi, Nat.floor_div_natCast, Nat.floor_natCast] at hc
  calc
    _ ≤ ∑ d ∈ Ioc 0 (N / m), Λ d * (K * f m) := by
      refine sum_le_sum fun d _ ↦ ?_
      by_cases hd : Λ d = 0
      · simp [hd]
      exact mul_le_mul_of_nonneg_left (hg m d hm (vonMangoldt_ne_zero_iff.mp hd))
        vonMangoldt_nonneg
    _ = (∑ d ∈ Ioc 0 (N / m), Λ d) * (K * f m) := (sum_mul ..).symm
    _ ≤ (Real.log 4 + 4) * ((N : ℝ) / m) * (K * f m) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hk (hf m))
    _ = _ := by ring

/-- A Chebyshev bound for weights with uniformly bounded growth under multiplication
by prime powers. Positivity at one and multiplicativity are unnecessary. -/
private theorem log_mul_sum_le_mul_sum_div_of_primePow {f : ℕ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ m d, 0 < m → IsPrimePow d → f (m * d) ≤ K * f m) (N : ℕ) :
    Real.log N * (∑ n ∈ Ioc 0 N, f n) ≤
      (1 + K * (Real.log 4 + 4)) * N * ∑ n ∈ Ioc 0 N, f n / n := by
  have hs : ∑ n ∈ Ioc 0 N, Real.log n * f n ≤
      K * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, f n / n := by
    rw [sum_log_eq, mul_sum]
    exact sum_le_sum fun m hm ↦ inner_sum_le hk hf hg N m (mem_Ioc.mp hm).1
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ((N : ℝ) * (f n / n) + Real.log n * f n) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hn, hnN⟩ := mem_Ioc.mp hn
      have hN := hn.trans_le hnN
      have h := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / n by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      rw [← mul_div_assoc, mul_comm (N : ℝ), mul_div_assoc, mul_comm (f n)]
      nlinarith [mul_le_mul_of_nonneg_right h (hf n), hf n]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith

private noncomputable def harmonicWeight (a : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (∏ p ∈ n.primeFactors, a p) / n, by simp⟩

private theorem harmonicWeight_mul (a : ℕ → ℝ) : (harmonicWeight a).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [harmonicWeight], ?_⟩
  intro x y hx hy hxy
  simp only [harmonicWeight, coe_mk, Nat.primeFactors_mul hx hy,
    ← prod_union hxy.disjoint_primeFactors, Nat.cast_mul, div_mul_div_comm]

private theorem harmonicWeight_pos {a : ℕ → ℝ} (ha : ∀ p, Nat.Prime p → 0 ≤ a p)
    (n : ℕ) : 0 ≤ harmonicWeight a n :=
  div_nonneg (prod_nonneg fun p hp ↦ ha p (Nat.prime_of_mem_primeFactors hp)) (by positivity)

private theorem local_sum_le {a : ℕ → ℝ} {p : ℕ} (hp : p.Prime) (ha : 0 ≤ a p) (k : ℕ) :
    (harmonicWeight a * ζ) (p ^ k) ≤ 1 + a p / (p - 1) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hone : harmonicWeight a (p ^ 0) = 1 := by simp [harmonicWeight]
  rw [hone, add_comm]
  apply add_le_add_right
  suffices H : (∑ i ∈ range k, harmonicWeight a (p ^ (i + 1))) =
      a p / (p - 1) * (1 - 1 / (p : ℝ) ^ k) by
    rw [H]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have he : harmonicWeight a (p ^ (k + 1)) = a p / (p : ℝ) ^ (k + 1) := by
      simp [harmonicWeight, Nat.primeFactors_pow_succ, hp.primeFactors]
    rw [he]
    field_simp
    ring

private theorem factorial_primes (N : ℕ) : N.factorial.primeFactors = Nat.primesLE N := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨hp.dvd_factorial.mp hd, hp⟩,
    fun ⟨h, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr h, Nat.factorial_ne_zero _⟩⟩

/-- The nonnegative harmonic sum of a weight depending multiplicatively on the
distinct prime divisors is bounded by the product of its local geometric sums. -/
private theorem sum_prod_primeFactors_div_le_prod_primesLE {a : ℕ → ℝ}
    (ha : ∀ p, Nat.Prime p → 0 ≤ a p) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, a p) / n) ≤
      ∏ p ∈ Nat.primesLE N, (1 + a p / (p - 1)) := by
  have hm := (harmonicWeight_mul a).mul isMultiplicative_zeta.natCast
  have hs : Ioc 0 N ⊆ N.factorial.divisors := by
    intro n hn
    obtain ⟨hn, hnN⟩ := mem_Ioc.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hn hnN, Nat.factorial_ne_zero _⟩
  change (∑ n ∈ Ioc 0 N, harmonicWeight a n) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ harmonicWeight_pos ha i)).trans ?_
  rw [← coe_mul_zeta_apply, hm.multiplicative_factorization _ (Nat.factorial_ne_zero _),
    Finsupp.prod, Nat.support_factorization, factorial_primes]
  refine prod_le_prod₀ (fun p _ ↦ ?_) fun p hp ↦ ?_
  · rw [coe_mul_zeta_apply]
    exact sum_nonneg fun i _ ↦ harmonicWeight_pos ha i
  · have h := Nat.prime_of_mem_primesLE hp
    exact local_sum_le h (ha p h) _

private theorem prod_primeFactors_mul_le {a : ℕ → ℝ} {K : ℝ} (hk : 1 ≤ K)
    (ha : ∀ p, Nat.Prime p → a p ∈ Set.Icc 0 K) (m d : ℕ) (hm : 0 < m)
    (hd : IsPrimePow d) :
    (∏ p ∈ (m * d).primeFactors, a p) ≤ K * ∏ p ∈ m.primeFactors, a p := by
  obtain ⟨p, k, hp, hk', rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [Nat.primeFactors_mul hm.ne' (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk'.ne' hp, union_comm, singleton_union]
  have hpos : 0 ≤ ∏ p ∈ m.primeFactors, a p :=
    prod_nonneg fun p h ↦ (ha p (Nat.prime_of_mem_primeFactors h)).1
  by_cases h : p ∈ m.primeFactors
  · rw [insert_eq_of_mem h]
    exact le_mul_of_one_le_left hpos hk
  rw [prod_insert h]
  exact mul_le_mul_of_nonneg_right (ha p hp).2 hpos

/-- An upper mean-value bound for a strongly multiplicative nonnegative weight with
prime values at most `K ≥ 1`. The bound is uniform in the choice of the prime values
and includes vanishing local factors. -/
public theorem log_mul_sum_prod_primeFactors_le {a : ℕ → ℝ} {K : ℝ} (hk : 1 ≤ K)
    (ha : ∀ p, Nat.Prime p → a p ∈ Set.Icc 0 K) (N : ℕ) :
    Real.log N * (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, a p) ≤
      (1 + K * (Real.log 4 + 4)) * N * ∏ p ∈ Nat.primesLE N, (1 + a p / (p - 1)) := by
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have h := log_mul_sum_le_mul_sum_div_of_primePow
    (f := fun n ↦ ∏ p ∈ n.primeFactors, a p) hk'
    (fun n ↦ prod_nonneg fun p hp ↦ (ha p (Nat.prime_of_mem_primeFactors hp)).1)
    (prod_primeFactors_mul_le hk ha) N
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_prod_primeFactors_div_le_prod_primesLE (fun p hp ↦ (ha p hp).1) N) (by positivity))

end TauCeti
