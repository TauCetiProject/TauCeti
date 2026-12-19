/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import Mathlib.Tactic.Linarith

/-!
# Reciprocal primes in a finite interval

Subtracting two estimates from Chebyshev's second Mertens theorem bounds the reciprocal
sum over any subset of the primes in a real interval. The constant term cancels, leaving
one explicit error for each endpoint.

## References

* `Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le` gives the prime-sum estimate
  used here. Its companion `Chebyshev.exists_abs_sum_vonMangoldt_div_mul_log_sub_log_log_sub_le`
  gives the corresponding prime-power estimate by partial summation.
-/

open Finset
public section
namespace TauCeti

/-- The reciprocal sum of a finite collection of primes in `(y, x]` is at most the difference
of the log-log terms plus the two endpoint errors of Mertens' second theorem. -/
theorem sum_reciprocal_primes_interval {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x) :
    ∑ p ∈ S, 1 / (p : ℝ) ≤ Real.log (Real.log x) - Real.log (Real.log y) +
      2 * (Real.log 4 + 4) / Real.log x + 2 * (Real.log 4 + 4) / Real.log y := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono hyx), hprime⟩
  have hs : S ⊆ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hS p hp
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi, hprime⟩, ?_⟩
    exact fun h ↦ hlo.not_ge ((Nat.le_floor_iff (by linarith : 0 ≤ y)).mp
      (Nat.le_of_mem_primesLE h))
  have hsum : ∑ p ∈ S, 1 / (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊, 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦ by positivity
  have hd := sum_sdiff (f := fun p : ℕ ↦ 1 / (p : ℝ)) hsub
  obtain ⟨B, hB⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  linarith only [hsum, hd, (abs_le.mp (hB x (hy.trans hyx))).2, (abs_le.mp (hB y hy)).1]

end TauCeti
