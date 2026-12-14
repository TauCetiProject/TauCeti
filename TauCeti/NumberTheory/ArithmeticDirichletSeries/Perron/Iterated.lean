/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Iterated integrals of partial sums

`TauCeti.iteratedPerronSum` integrates the partial-sum step function repeatedly from zero.
`TauCeti.iteratedPerronSum_eq_weighted_sum` gives the finite-sum side of Landau's iterated
Perron identity, using the kernel computation
`TauCeti.intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le`.
`TauCeti.iteratedPerronSum_succ_eq_integral` is Cauchy's formula for repeated integration,
expressing `iteratedPerronSum a (j + 1) x` as a single weighted integral of
`iteratedPerronSum a 0`.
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

/-- **Cauchy's formula for repeated integration** for `TauCeti.iteratedPerronSum`: for every
`j : ℕ` and `x : ℝ`, the `(j + 1)`-fold iterated integral of the partial sums of `a` equals
`∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`. -/
theorem iteratedPerronSum_succ_eq_integral (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a (j + 1) x =
      ∫ y in (0 : ℝ)..x, ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y := by
  by_cases hcomp : CompleteSpace E
  · rcases le_or_gt x 0 with hx | hx
    · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx
      rw [iteratedPerronSum_eq_weighted_sum, hfl]
      have hzero : ∀ y ∈ uIcc (0 : ℝ) x,
          ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y = 0 := fun y hy ↦ by
        have hy0 : y ≤ 0 := by
          rw [uIcc_of_ge hx] at hy
          exact hy.2
        simp [iteratedPerronSum_zero, Nat.floor_of_nonpos hy0]
      rw [_root_.intervalIntegral.integral_congr hzero, _root_.intervalIntegral.integral_zero]
      simp
    · rw [iteratedPerronSum_eq_weighted_sum]
      have hstep : ∀ y ∈ uIcc (0 : ℝ) x,
          ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (Ici (n : ℝ)).indicator (fun y ↦ ((x - y) ^ j / (j.factorial : ℝ)) • a n) y := by
        intro y hy
        rw [uIcc_of_le hx.le] at hy
        rw [iteratedPerronSum_zero, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
          (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hy.2)) ?_)
        · obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
          have hny' : (n : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).mp hny
          rw [indicator_of_mem (mem_Ici.mpr hny')]
        · intro n hn hnot
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hny : ¬ (n : ℝ) ≤ y :=
            fun h ↦ hnot (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor h⟩)
          rw [indicator_of_notMem hny]
      rw [_root_.intervalIntegral.integral_congr hstep, _root_.intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
        have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff' (by omega)).mp hnx
        simp only [indicator_smul_const, _root_.intervalIntegral.integral_smul_const,
          intervalIntegral.integral_indicator_Ici_const_sub_pow_div_factorial_of_le
            (Nat.cast_nonneg n),
          indicator_of_mem (mem_Ici.mpr hnx')]
      · intro n _
        have hcont : Continuous fun y : ℝ ↦ ((x - y) ^ j / (j.factorial : ℝ)) • a n := by
          fun_prop
        exact intervalIntegrable_iff.mpr
          ((intervalIntegrable_iff.mp (hcont.intervalIntegrable 0 x)).indicator measurableSet_Ici)
  · simp only [iteratedPerronSum_succ, _root_.intervalIntegral,
      integral_of_not_completeSpace hcomp, sub_self]

end TauCeti
