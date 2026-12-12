/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.ArithmeticFunction.PrimeFactorTail.Rankin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large reciprocal sums of prime divisors

An exponential weight on each prime at least T gives an exponential upper
tail for the integers whose large prime divisors have reciprocal sum ≥ 1/2.
-/

open Finset Real
public section
namespace TauCeti

/-- A finite reciprocal-square tail. The summation set need not be an interval. -/
theorem sum_inv_sq_le_two_div (S : Finset ℕ) {T : ℝ} (ht : 1 ≤ T)
    (hs : ∀ p ∈ S, T ≤ (p : ℝ)) :
    ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ 2 / T := by
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := S.min'_mem hn
    have hl := hs m hm
    have hp : (0 : ℝ) < m := by linarith
    have hu : ∀ p ∈ S.erase m, (m : ℝ) + 1 ≤ p := by
      intro p h
      obtain ⟨hne, he⟩ := mem_erase.mp h
      have hh : m < p := lt_of_le_of_ne (S.min'_le p he) hne.symm
      exact_mod_cast hh
    rw [← add_sum_erase _ _ hm]
    have hi := sum_inv_sq_le_two_div (S.erase m) (by linarith : 1 ≤ (m : ℝ) + 1) hu
    refine le_trans (add_le_add_right hi _) ?_
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : 0 < T) hl)
    field_simp
    linarith
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
  exact div_nonneg (by norm_num) (by linarith)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hm

/-- The sum over distinct prime divisors at or above the real threshold. -/
@[expose] noncomputable def largePrimeSum (T : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ T ≤ (p : ℝ)), 1 / (p : ℝ)

private noncomputable def rankinWeight (T : ℝ) (p : ℕ) : ℝ :=
  if T ≤ (p : ℝ) then Real.exp (2 * T / p) else 1

private theorem weight_ge_one {T : ℝ} (ht : 1 ≤ T) (p : ℕ) : 1 ≤ rankinWeight T p := by
  unfold rankinWeight
  split
  · exact Real.one_le_exp_iff.mpr
      (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans ht)) (Nat.cast_nonneg _))
  exact le_rfl

private theorem product_eq (T : ℝ) (n : ℕ) :
    ∏ p ∈ n.primeFactors, rankinWeight T p = Real.exp (2 * T * largePrimeSum T n) := by
  rw [largePrimeSum, mul_sum, Real.exp_sum, prod_filter]
  simp only [rankinWeight, ← mul_div_assoc, mul_one]

private theorem exp_sub_one {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 2) :
    Real.exp x - 1 ≤ x * Real.exp 2 := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at he
  linarith only [he, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hl]

private theorem weight_sum {T : ℝ} (ht : 1 ≤ T) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (rankinWeight T p - 1) / p ≤ 4 * Real.exp 2 := by
  let S := (Nat.primesLE N).filter fun p : ℕ ↦ T ≤ (p : ℝ)
  have ht0 : 0 < T := by linarith
  calc
    _ = ∑ p ∈ S, (Real.exp (2 * T / p) - 1) / p := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun p _ ↦ ?_
      unfold rankinWeight
      split <;> simp
    _ ≤ ∑ p ∈ S, (2 * T * Real.exp 2) * (1 / (p : ℝ) ^ 2) := by
      refine sum_le_sum fun p hp ↦ ?_
      have hl := (mem_filter.mp hp).2
      have hp0 : 0 < (p : ℝ) := ht0.trans_le hl
      have hu : 2 * T / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
      exact (div_le_div_of_nonneg_right (exp_sub_one (by positivity) hu) hp0.le).trans_eq
        (by field_simp)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := sum_inv_sq_le_two_div S ht (fun p hp ↦ (mem_filter.mp hp).2)
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp; ring)

/-- A Rankin estimate with a numerical constant and arbitrary real threshold. -/
theorem card_largePrimeSum_half_le {T : ℝ} (ht : 1 ≤ T) (N : ℕ) :
    (↑((Ioc 0 N).filter fun n ↦ 1 / 2 ≤ largePrimeSum T n).card : ℝ) ≤
      N * Real.exp (4 * Real.exp 2) * Real.exp (-T) := by
  let S := (Ioc 0 N).filter fun n ↦ 1 / 2 ≤ largePrimeSum T n
  let f := fun n : ℕ ↦ ∏ p ∈ n.primeFactors, rankinWeight T p
  have h₁ : ∑ _n ∈ S, Real.exp T ≤ ∑ n ∈ S, f n := by
    refine sum_le_sum fun n hn ↦ ?_
    rw [show f n = _ from product_eq T n, Real.exp_le_exp]
    nlinarith [(mem_filter.mp hn).2]
  have h₂ : ∑ n ∈ S, f n ≤ ∑ n ∈ Ioc 0 N, f n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
      prod_nonneg fun p _ ↦ zero_le_one.trans (weight_ge_one ht p)
  have h₃ := ArithmeticFunction.sum_prod_primeFactors_le_exp (w := rankinWeight T)
    (fun p _ ↦ weight_ge_one ht p) N
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [sum_const, nsmul_eq_mul] at h₁
  exact ((h₁.trans h₂).trans h₃).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (weight_sum ht N)) (by positivity))

end TauCeti
