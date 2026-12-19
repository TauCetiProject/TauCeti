/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.DivisorMean.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-power sums for divisor-bounded weights

A power p^(a+1) up to N has p at most N/2^a. This pays for polynomial growth
in the exponent by a summable geometric factor.
-/

open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.zeta

public section
namespace ArithmeticFunction.DivisorMean

/-- Polynomial domination at prime powers. -/
@[expose] def Controlled (f : ArithmeticFunction ℝ) (k : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, 0 < a → f (p ^ a) ≤ ((a : ℝ) + 1) ^ k

/-- The native divisor functions satisfy the required prime-power bound. -/
theorem zeta_pow_le (k : ℕ) {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    (ζ ^ k) (p ^ a) ≤ (a + 1) ^ k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, pow_zero, ArithmeticFunction.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ', zeta_mul_apply, Nat.sum_divisors_prime_pow hp, pow_succ']
    calc
      _ ≤ ∑ _ ∈ range (a + 1), (a + 1) ^ k := by
        refine sum_le_sum fun b hb ↦ (ih b).trans ?_
        exact Nat.pow_le_pow_left (by have := mem_range.mp hb; omega) k
      _ = _ := by simp

private theorem powers_cover {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, kernel f d ≤
      ∑ a ∈ range N, ∑ p ∈ Nat.primesLE (N / 2 ^ a), kernel f (p ^ (a + 1)) := by
  classical
  let F := fun d a p ↦ if p ^ (a + 1) = d then kernel f d else 0
  have hn (d a p : ℕ) : 0 ≤ F d a p := by
    unfold F
    split
    · exact kernel_nonneg hf _
    exact le_rfl
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, ∑ a ∈ range N, ∑ p ∈ Nat.primesLE (N / 2 ^ a), F d a p := by
      refine sum_le_sum fun d hd ↦ ?_
      have hx (a : ℕ) (_ : a ∈ range N) : 0 ≤ ∑ p ∈ Nat.primesLE (N / 2 ^ a), F d a p :=
        sum_nonneg fun p _ ↦ hn d a p
      by_cases h : IsPrimePow d
      · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff d).mp h
        obtain _ | a := a
        · omega
        have hu := (mem_Ioc.mp hd).2
        have hl : p * 2 ^ a ≤ p ^ (a + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
        have hi : a ∈ range N := mem_range.mpr (Nat.lt_two_pow_self.trans_le
          ((Nat.le_mul_of_pos_left _ hp.pos).trans (hl.trans hu)))
        have hj := Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr
          (hl.trans hu), hp⟩
        refine le_trans ?_ (single_le_sum hx hi)
        simpa [F] using single_le_sum (fun q _ ↦ hn (p ^ (a + 1)) a q) hj
      simpa [kernel, h] using sum_nonneg hx
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun p _ ↦ ?_
      simp only [F, sum_ite_eq]
      split
      · exact le_rfl
      exact kernel_nonneg hf _

/-- A common summable majorant for the logarithmic and higher-power tails. -/
@[expose] noncomputable def majorant (k a : ℕ) : ℝ :=
  ((a : ℝ) + 3) ^ (k + 1) * (1 / 2 : ℝ) ^ a

theorem majorant_nonneg (k a : ℕ) : 0 ≤ majorant k a := by
  unfold majorant
  positivity

theorem majorant_summable (k : ℕ) : Summable (majorant k) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one (k + 1)
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  have hs := (summable_nat_add_iff 3).mpr hh
  refine (hs.mul_left (8 : ℝ)).congr fun a ↦ ?_
  simp only [majorant, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private theorem theta_bound (N a : ℕ) :
    ∑ p ∈ Nat.primesLE (N / 2 ^ a), Real.log p ≤
      (Real.log 4 + 4) * ((N : ℝ) / 2 ^ a) := by
  have ht := (Chebyshev.theta_le_psi _).trans
    (Chebyshev.psi_le_const_mul_self (show 0 ≤ (N : ℝ) / ↑(2 ^ a : ℕ) by positivity))
  rw [Chebyshev.theta, Nat.floor_div_natCast, Nat.floor_natCast] at ht
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht

private theorem block_bound {f : ArithmeticFunction ℝ} {k : ℕ} (hc : Controlled f k)
    (N a : ℕ) :
    ∑ p ∈ Nat.primesLE (N / 2 ^ a), kernel f (p ^ (a + 1)) ≤
      (Real.log 4 + 4) * N * majorant k a := by
  classical
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (N / 2 ^ a), ((a : ℝ) + 3) ^ (k + 1) * Real.log p := by
      refine sum_le_sum fun p hp ↦ ?_
      have h := Nat.prime_of_mem_primesLE hp
      have hh := hc p h (a + 1) (by omega)
      have hd : IsPrimePow (p ^ (a + 1)) :=
        (isPrimePow_nat_iff _).mpr ⟨p, a + 1, h, by omega, rfl⟩
      simp only [kernel, coe_mk, hd, ite_true, Nat.cast_pow, Real.log_pow, Nat.cast_add,
        Nat.cast_one, ← mul_assoc, pow_succ _ k]
      push_cast at hh
      have hm := Real.log_natCast_nonneg p
      refine mul_le_mul_of_nonneg_right ?_ hm
      exact mul_le_mul (hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) k))
        (by linarith) (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (theta_bound N a) (by positivity)).trans_eq ?_
      rw [majorant, div_pow, one_pow]
      ring

/-- The sum of the kernel up to N grows at most linearly, uniformly in f. -/
theorem kernel_bound {f : ArithmeticFunction ℝ} {k : ℕ} (hc : Controlled f k)
    (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, kernel f d ≤
      ((Real.log 4 + 4) * ∑' a, majorant k a) * N := by
  refine (powers_cover hf N).trans ?_
  refine (sum_le_sum fun a _ ↦ block_bound hc N a).trans ?_
  rw [← mul_sum, mul_right_comm (Real.log 4 + 4) _ (N : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((majorant_summable k).sum_le_tsum _ (fun a _ ↦ majorant_nonneg k a)) (by positivity)

end ArithmeticFunction.DivisorMean
