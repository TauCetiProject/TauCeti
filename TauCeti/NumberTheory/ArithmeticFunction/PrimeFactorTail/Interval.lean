/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal primes in a finite interval

A weighted sum over all prime powers dominates the prime sum on any interval.
Using the sharper first Mertens estimates for the von Mangoldt function before
partial summation gives a short numerical bound for a moving interval.
-/

open Finset ArithmeticFunction
public section
namespace TauCeti

private noncomputable def mangoldtMass (n : ℕ) : ℝ := Λ n / n / Real.log n

private theorem mangoldt_estimate :
    ∃ B : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 2 ⌊x⌋₊, mangoldtMass n - Real.log (Real.log x) - B| ≤
        4 / Real.log x := by
  have hh (t : ℝ) (ht : 2 ≤ t) :
      |∑ n ∈ Icc 2 ⌊t⌋₊, Λ n / n - Real.log t| ≤ 2 := by
    have he : ∑ n ∈ Icc 2 ⌊t⌋₊, Λ n / n = ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n / n := by
      refine sum_subset (fun n hn ↦ ?_) fun n hn hn' ↦ ?_
      · simp only [mem_Icc, mem_Ioc] at hn ⊢
        omega
      obtain rfl : n = 1 := by simp only [mem_Icc, mem_Ioc] at hn hn'; omega
      simp
    rw [he, abs_le]
    have hlog : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor
    · linarith [Chebyshev.log_sub_le_sum_vonMangoldt_div (by linarith : 0 ≤ t)]
    linarith [Chebyshev.sum_vonMangoldt_div_le (by linarith : 1 ≤ t)]
  obtain ⟨B, hB⟩ := exists_abs_sum_Icc_div_log_sub_log_log_sub_le (c := fun n ↦ Λ n / n) hh
  exact ⟨B, fun x hx ↦ by
    simpa only [mangoldtMass, show (2 : ℝ) * 2 = 4 by norm_num] using hB x hx⟩

/-- A finite collection of primes in (y,x] is bounded by the difference
of the log-log terms plus explicit errors at both ends. -/
theorem sum_reciprocal_primes_interval {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x) :
    ∑ p ∈ S, 1 / (p : ℝ) ≤ Real.log (Real.log x) - Real.log (Real.log y) +
      4 / Real.log x + 4 / Real.log y := by
  let A := Icc 2 ⌊y⌋₊
  let B := Icc 2 ⌊x⌋₊
  have hAB : A ⊆ B := Icc_subset_Icc_right (Nat.floor_mono hyx)
  have hs : S ⊆ B \ A := by
    intro p hp
    obtain ⟨h, hl, hr⟩ := hS p hp
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h.two_le, Nat.le_floor hr⟩, ?_⟩
    exact fun h ↦ not_le.mpr hl ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans
      (Nat.floor_le (by linarith)))
  have he : ∑ p ∈ S, 1 / (p : ℝ) = ∑ p ∈ S, mangoldtMass p := by
    refine sum_congr rfl fun p hp ↦ ?_
    have h := (hS p hp).1
    have hlog := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast h.one_lt)
    rw [mangoldtMass, vonMangoldt_apply_prime h]
    field_simp
  have hh : ∑ p ∈ S, mangoldtMass p ≤ ∑ p ∈ B \ A, mangoldtMass p :=
    sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦ div_nonneg
      (div_nonneg vonMangoldt_nonneg (by positivity)) (Real.log_natCast_nonneg p)
  rw [he]
  refine hh.trans ?_
  obtain ⟨b, hb⟩ := mangoldt_estimate
  have hu := (abs_le.mp (hb x (hy.trans hyx))).2
  have hl := (abs_le.mp (hb y hy)).1
  have hd := sum_sdiff (f := mangoldtMass) hAB
  unfold A B at *
  linarith

end TauCeti
