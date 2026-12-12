/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper convolution for logarithmically weighted multiplicative functions

A prime dividing n contributes via its full power in n. The complementary
factor is coprime to this power, even when f vanishes at the prime itself.
-/

open Finset Real
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

public section
namespace ArithmeticFunction.DivisorMean

/-- The logarithmic weight supported on prime powers. -/
@[expose] noncomputable def kernel (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n ↦ if IsPrimePow n then f n * Real.log n else 0, by simp⟩

theorem kernel_nonneg {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    0 ≤ kernel f n := by
  classical
  simp only [kernel, coe_mk]
  split
  · exact mul_nonneg (hf n) (Real.log_natCast_nonneg n)
  exact le_rfl

private theorem full_inj {n : ℕ} :
    Set.InjOn (fun p ↦ p ^ n.factorization p) (↑n.primeFactors : Set ℕ) := by
  intro p hp q hq he
  have hh (a : ℕ) (ha : a ∈ n.primeFactors) : (a ^ n.factorization a).primeFactors = {a} :=
    Nat.primeFactors_prime_pow (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]) (Nat.prime_of_mem_primeFactors ha)
  exact singleton_inj.mp ((hh p hp).symm.trans ((congrArg Nat.primeFactors he).trans (hh q hq)))

/-- The terms at the full prime powers recover log n times the weight.
All the additional divisor terms are nonnegative. -/
theorem log_mul_le {f : ArithmeticFunction ℝ} (hm : f.IsMultiplicative)
    (hf : ∀ n, 0 ≤ f n) (n : ℕ) (hn : n ≠ 0) :
    Real.log n * f n ≤ (f * kernel f) n := by
  classical
  let d := fun p ↦ p ^ n.factorization p
  have hd : n.primeFactors.image d ⊆ n.divisors := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn⟩
  have he : Real.log n = ∑ p ∈ n.primeFactors, Real.log (d p) := by
    have hu : (n : ℝ) = ∏ p ∈ n.primeFactors, (d p : ℝ) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [hu, Real.log_prod]
    intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mul_comm f, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ kernel f a * f b)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd
    (fun i _ _ ↦ mul_nonneg (kernel_nonneg hf i) (hf _)))
  rw [sum_image full_inj, he, sum_mul]
  refine le_of_eq (sum_congr rfl fun p hp ↦ ?_)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpp : IsPrimePow (d p) := (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hpr,
    Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff, Nat.support_factorization]), rfl⟩
  have hcop := (Nat.coprime_ordCompl hpr hn).pow_left (n.factorization p)
  have heq : f (d p) * f (n / d p) = f n := by
    rw [← hm.map_mul_of_coprime hcop, Nat.ordProj_mul_ordCompl_eq_self]
  simp only [kernel, coe_mk]
  rw [ite_eq_left hpp]
  rw [← heq]
  ring

/-- A linear bound on the prime-power sum reduces the mean estimate to a harmonic sum. -/
theorem mean_of_kernel {f : ArithmeticFunction ℝ} (hm : f.IsMultiplicative)
    (hf : ∀ n, 0 ≤ f n) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ k : ℕ, ∑ d ∈ Ioc 0 k, kernel f d ≤ C * k) (N : ℕ) :
    Real.log N * (∑ n ∈ Ioc 0 N, f n) ≤
      (1 + C) * N * ∑ n ∈ Ioc 0 N, f n / n := by
  have hs : ∑ n ∈ Ioc 0 N, Real.log n * f n ≤ C * N * ∑ n ∈ Ioc 0 N, f n / n := by
    refine (sum_le_sum fun n hn ↦ log_mul_le hm hf n (mem_Ioc.mp hn).1.ne').trans ?_
    rw [sum_Ioc_mul_eq_sum_sum, mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    have ht : (↑(N / m) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
    exact (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left ht hc))
      (hf m)).trans_eq (by ring)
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

end ArithmeticFunction.DivisorMean
