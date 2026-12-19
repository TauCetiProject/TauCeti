/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.PrimeFactorTail.Rankin
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large reciprocal sums of prime divisors

An exponential weight on each prime at least T gives an exponential upper
tail for the integers whose large prime divisors have reciprocal sum ≥ 1/2.

The exponential-moment argument follows Lemma 7.3 of D. Koukoulopoulos and
J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307.
The earlier Lean formalization in `ErdosLean/DuffinSchaeffer/Parts/Anatomy.lean`
uses an elementary finite product estimate in place of the mean-value estimate.
We use that approach here.
-/

open Finset Real
public section
namespace TauCeti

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
      have hx : 0 ≤ 2 * T / p := by positivity
      have he := TauCeti.abs_exp_sub_one_le_mul_exp (t := 2 * T / p)
        (abs_of_nonneg hx).le ((abs_of_nonneg hx).le.trans hu)
      exact (div_le_div_of_nonneg_right ((le_abs_self _).trans he) hp0.le).trans_eq
        (by field_simp)
    _ ≤ _ := by
      rw [← mul_sum]
      have hc : 0 < ⌈T⌉₊ := Nat.ceil_pos.mpr ht0
      have hd : ((⌈T⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈T⌉₊ := by
        exact_mod_cast Nat.sub_add_cancel hc
      have hs (p : ℕ) (hp : p ∈ S) : ⌈T⌉₊ - 1 < p := by
        have := Nat.ceil_le.mpr (mem_filter.mp hp).2
        omega
      have htail := TauCeti.sum_inv_sq_le_two_div_of_forall_lt (α := ℝ) hs
      rw [hd] at htail
      have h : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ 2 / T := by
        simpa only [one_div] using htail.trans
          (div_le_div_of_nonneg_left (by norm_num) ht0 (Nat.le_ceil T))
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
