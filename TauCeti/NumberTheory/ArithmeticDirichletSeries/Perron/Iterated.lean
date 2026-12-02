/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Iterated integrals of partial sums

`TauCeti.iteratedPerronSum` integrates the partial-sum step function repeatedly from zero.
`TauCeti.iteratedPerronSum_eq_weighted_sum` gives the finite-sum side of Landau's iterated
Perron identity. The kernel computation
`TauCeti.intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le` uses
`TauCeti.intervalIntegral.integral_indicator_Ici_eq_integral_max` and `integral_pow`.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At order zero, `iteratedPerronSum` sums `a n` over `1 ≤ n ≤ x`. At each successive
order it takes the interval integral of the preceding order from `0` to `x`. -/
noncomputable def iteratedPerronSum (a : ℕ → E) : ℕ → ℝ → E
  | 0, x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
  | j + 1, x => ∫ t in (0 : ℝ)..x, iteratedPerronSum a j t

/-- At order zero, `iteratedPerronSum` is the ordinary partial sum up to `x`. -/
@[simp] theorem iteratedPerronSum_zero (a : ℕ → E) (x : ℝ) :
    iteratedPerronSum a 0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by rw [iteratedPerronSum]

/-- At order `j + 1`, integrate `iteratedPerronSum a j` from `0` to `x`. -/
@[simp] theorem iteratedPerronSum_succ (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a (j + 1) x = ∫ t in (0 : ℝ)..x, iteratedPerronSum a j t := by
  rw [iteratedPerronSum]

/-- Integrating the truncated monomial `(t - n)^j / j!` from `a ≤ n` raises its order
by one, with the same cutoff `n`. -/
theorem intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le
    {a n : ℝ} (han : a ≤ n) (j : ℕ) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator (fun t ↦ (t - n) ^ j / (j.factorial : ℝ)) t) =
    (Ici n).indicator (fun t ↦ (t - n) ^ (j + 1) / ((j + 1).factorial : ℝ)) x := by
  by_cases hx : n ≤ x
  · rw [indicator_of_mem hx,
      intervalIntegral.integral_indicator_Ici_eq_integral_max (han.trans hx) hx
        (.inr (measure_singleton _)), max_eq_right han]
    -- Shift the lower endpoint to zero before integrating the monomial.
    rw [_root_.intervalIntegral.integral_div,
      _root_.intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ j), sub_self, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, div_div, mul_comm ((j : ℝ) + 1)]
  · have hzero : (uIoo a x).EqOn
        ((Ici n).indicator (fun t ↦ (t - n) ^ j / (j.factorial : ℝ))) (fun _ ↦ 0) := by
      intro t ht
      have ht' : t < max a x := ht.2
      exact indicator_of_notMem (not_le_of_gt (ht'.trans_le (max_le han (le_of_not_ge hx)))) _
    rw [indicator_of_notMem hx, _root_.intervalIntegral.integral_congr_uIoo hzero]
    exact _root_.intervalIntegral.integral_zero

/-- The `j`-fold integral of the partial sums of `a` is the sum over `1 ≤ n ≤ x` with
weights `(x - n)^j / j!`. Order zero recovers the partial sum, including the endpoint. -/
theorem iteratedPerronSum_eq_weighted_sum [CompleteSpace E] (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a j x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((x - n) ^ j / (j.factorial : ℝ)) • a n := by
  have hle {n : ℕ} (hn : 1 ≤ n) {t : ℝ} : n ≤ ⌊t⌋₊ ↔ (n : ℝ) ≤ t :=
    Nat.le_floor_iff' (Nat.ne_zero_of_lt hn)
  -- A fixed upper cutoff lets the integral pass through the finite sum.
  suffices hsum : ∀ (j : ℕ) {x : ℝ} {N : ℕ}, ⌊x⌋₊ ≤ N →
      iteratedPerronSum a j x = ∑ n ∈ Finset.Icc 1 N,
        (Ici (n : ℝ)).indicator (fun t ↦ ((t - n) ^ j / (j.factorial : ℝ)) • a n) x by
    rw [hsum j le_rfl]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
    exact indicator_of_mem (mem_Ici.mpr ((hle hn).mp hnx)) _
  intro j x N hN
  induction j generalizing x with
  | zero =>
    rw [iteratedPerronSum_zero]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans (Finset.sum_subset ?_ ?_)
    · obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
      have hnx : (n : ℝ) ≤ x := (hle hn).mp hnx
      simp only [indicator_of_mem (mem_Ici.mpr hnx), pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul]
    · exact Finset.Icc_subset_Icc_right hN
    · intro n hn hnot
      have hh := (Finset.mem_Icc.mp hn).1
      have hnx : ¬ (n : ℝ) ≤ x :=
        fun h ↦ hnot (Finset.mem_Icc.mpr ⟨hh, Nat.le_floor h⟩)
      exact indicator_of_notMem hnx _
  | succ j ih =>
    rw [iteratedPerronSum_succ]
    have hcut (t : ℝ) (ht : t ∈ [[0, x]]) : ⌊t⌋₊ ≤ N := by
      have htmax : t ≤ max 0 x := ht.2
      have hmax : ⌊max 0 x⌋₊ = ⌊x⌋₊ := by
        rw [Nat.floor_mono.map_max, Nat.floor_zero, zero_max]
      exact (Nat.floor_le_floor htmax).trans (hmax.le.trans hN)
    rw [intervalIntegral.integral_congr (fun t ht ↦ ih (hcut t ht)),
      intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [indicator_smul_const, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le (Nat.cast_nonneg n)]
    · intro n _
      have hcont : Continuous fun t : ℝ ↦ ((t - n) ^ j / (j.factorial : ℝ)) • a n := by
        fun_prop
      exact intervalIntegrable_iff.mpr
        ((intervalIntegrable_iff.mp (hcont.intervalIntegrable 0 x)).indicator measurableSet_Ici)

end TauCeti
