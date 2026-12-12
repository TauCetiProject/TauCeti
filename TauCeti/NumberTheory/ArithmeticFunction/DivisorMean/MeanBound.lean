/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.DivisorMean.Euler
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper mean estimate for divisor-bounded multiplicative functions

The constant depends only on the exponent of the divisor function. The proof
uses the logarithmic convolution bound, the prime-power estimate and Mertens'
second theorem. No lower bound is required on the weight of an individual prime.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Lemma 7.2.
-/

open Finset
open scoped ArithmeticFunction.zeta

public section
namespace ArithmeticFunction.DivisorMean

private theorem normalization :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      Real.exp (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) ≤ B * Real.log N := by
  obtain ⟨b, hb⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  refine ⟨Real.exp (b + 2 * (Real.log 4 + 4) / Real.log 2), Real.exp_pos _, ?_⟩
  intro N hN
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_pos (by linarith : 1 < (N : ℝ))
  have he := (le_abs_self _).trans (hb N hn)
  rw [Nat.floor_natCast] at he
  have hc : 2 * (Real.log 4 + 4) / Real.log N ≤ 2 * (Real.log 4 + 4) / Real.log 2 := by
    exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hn)
  calc
    _ ≤ Real.exp (b + 2 * (Real.log 4 + 4) / Real.log 2 + Real.log (Real.log N)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hl]

private theorem harmonic_normalized {k : ℕ} {f : ArithmeticFunction ℝ} (hc : Controlled f k)
    (hm : f.IsMultiplicative) (hf : ∀ n, 0 ≤ f n) (N : ℕ) {B : ℝ}
    (hb : Real.exp (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) ≤ B * Real.log N) :
    (∑ n ∈ Ioc 0 N, f n / n) ≤ B * Real.log N * Real.exp (eulerError k) *
      Real.exp (∑ p ∈ Nat.primesLE N, (f p - 1) / p) := by
  refine (harmonic_exp hc hm hf N).trans ?_
  have he : (∑ p ∈ Nat.primesLE N, f p / p) + eulerError k =
      (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) + eulerError k +
      ∑ p ∈ Nat.primesLE N, (f p - 1) / p := by
    simp only [sub_div, sum_sub_distrib]
    ring
  rw [he, Real.exp_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- Polynomial control on the prime powers alone suffices. The same positive
constant works for all nonnegative multiplicative f and all real cutoffs x ≥ 1. -/
theorem exists_mean_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
      Controlled f k → ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤
        C * x * Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - 1) / p) := by
  obtain ⟨B, hb, hB⟩ := normalization
  let A := (Real.log 4 + 4) * tailConstant k
  have ha : 0 ≤ A := mul_nonneg (by positivity) (tailConstant_nonneg k)
  let C := (1 + A) * B * Real.exp (eulerError k)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro f hm hf hc x hx
  let N := ⌊x⌋₊
  have hn : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  by_cases hN : 2 ≤ N
  · have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
    apply le_of_mul_le_mul_left _ hl
    have hh := harmonic_normalized hc hm hf N (hB N hN)
    have ht := mean_of_kernel hm hf ha (kernel_bound hc hf) N
    refine ht.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
    calc
      _ = Real.log N * (C * N * Real.exp (∑ p ∈ Nat.primesLE N, (f p - 1) / p)) := by
        unfold C
        ring
      _ ≤ _ := by
        have hC : 0 < C := by unfold C; positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _) hn (by positivity) (by positivity))
          (Real.exp_pos _).le) hl.le
  have h₁ : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have he : ⌊x⌋₊ = 1 := show N = 1 by omega
  rw [he, show Nat.primesLE 1 = ∅ by decide, sum_empty, Real.exp_zero, mul_one,
    show Ioc 0 1 = ({1} : Finset ℕ) by decide, sum_singleton, hm.map_one]
  exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hx

/-- The divisor-bounded mean estimate. Here ζ ^ k is the k-fold Dirichlet
convolution power of the constant-one arithmetic function. -/
theorem exists_mean_bound_of_le_zeta_pow (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative →
      (∀ n : ℕ, 0 < n → 0 ≤ f n ∧ f n ≤ ((ζ ^ k) n : ℝ)) → ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Ioc 0 ⌊x⌋₊, f n ≤ C * x *
        Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - 1) / p) := by
  obtain ⟨C, hC, h⟩ := exists_mean_bound k
  refine ⟨C, hC, fun f hm hf ↦ h f hm ?_ ?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact (hf n hn).1
  intro p hp a _
  exact (hf _ (pow_pos hp.pos a)).2.trans (by exact_mod_cast zeta_pow_le k hp a)

end ArithmeticFunction.DivisorMean
