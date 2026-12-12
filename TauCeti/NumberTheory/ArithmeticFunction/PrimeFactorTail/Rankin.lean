/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper mean estimate with constant one for strongly multiplicative weights

Expand the factors as one plus a nonnegative increment. The terms supported
on a fixed subset of primes are counted by the multiples of their product.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  proof of Lemma 7.3.
-/

open Finset
public section
namespace ArithmeticFunction

private theorem multiples_bound (N d : ℕ) :
    (↑((Ioc 0 N).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (N : ℝ) / d := by
  have he : (Ioc 0 N).filter (fun n ↦ d ∣ n) =
      (range N.succ).filter (fun n ↦ n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  rw [he, Nat.card_multiples']
  exact Nat.cast_div_le

private theorem subset_expansion (a : ℕ → ℝ) {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    (∏ p ∈ n.primeFactors, (1 + a p)) =
      ∑ S ∈ (Nat.primesLE N).powerset, if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, a p else 0 := by
  rw [prod_one_add, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [mem_filter, mem_powerset]
  obtain ⟨hn, hu⟩ := mem_Ioc.mp hn
  constructor
  · intro hs
    have ht : n.primeFactors ⊆ Nat.primesLE N := by
      intro p hp
      obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hu, h⟩
    exact ⟨hs.trans ht, (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd n)⟩
  rintro ⟨hs, hd⟩ p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (hs hp),
    (dvd_prod_of_mem _ hp).trans hd, hn.ne'⟩

/-- Count a nonnegative expansion over the distinct prime divisors. -/
theorem sum_prod_one_add_primeFactors_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, Nat.Prime p → 0 ≤ a p)
    (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, (1 + a p)) ≤
      N * ∏ p ∈ Nat.primesLE N, (1 + a p / p) := by
  rw [sum_congr rfl (fun n hn ↦ subset_expansion a hn), sum_comm, prod_one_add, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod]
  have hw : 0 ≤ ∏ p ∈ S, a p :=
    prod_nonneg fun p hp ↦ ha p (Nat.prime_of_mem_primesLE (mem_powerset.mp hS hp))
  exact (mul_le_mul_of_nonneg_right (multiples_bound N _) hw).trans_eq (by ring)

/-- Rankin-type upper bound with constant one. Only the values on primes
are constrained. -/
theorem sum_prod_primeFactors_le_exp {w : ℕ → ℝ} (hw : ∀ p : ℕ, Nat.Prime p → 1 ≤ w p)
    (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, w p) ≤
      N * Real.exp (∑ p ∈ Nat.primesLE N, (w p - 1) / p) := by
  have h := sum_prod_one_add_primeFactors_le
    (a := fun p ↦ w p - 1) (fun p hp ↦ sub_nonneg.mpr (hw p hp)) N
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  rw [Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by positivity)
  · intro p hp
    have := hw p (Nat.prime_of_mem_primesLE hp)
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr this) (by positivity))
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- The arithmetic-function formulation for positive real cutoffs. The prime
weights may be arbitrarily large, but the values on higher powers must agree. -/
theorem IsMultiplicative.sum_le_exp_of_prime_pow {f : ArithmeticFunction ℝ}
    (hm : f.IsMultiplicative) (hw : ∀ p : ℕ, Nat.Prime p → 1 ≤ f p)
    (hc : ∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, 0 < a → f (p ^ a) = f p)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤ x *
      Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - 1) / p) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Real.exp_pos _).le)
  refine le_trans ?_ (sum_prod_primeFactors_le_exp (w := f) hw _)
  refine le_of_eq (sum_congr rfl fun n hn ↦ ?_)
  rw [hm.multiplicative_factorization f (mem_Ioc.mp hn).1.ne',
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp ↦ hc p (Nat.prime_of_mem_primeFactors hp) _ ?_
  exact Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff, Nat.support_factorization])

end ArithmeticFunction
