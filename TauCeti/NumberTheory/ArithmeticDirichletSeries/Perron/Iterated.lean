/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Iterated integrals of partial sums

For coefficients in a real normed space `E`, `TauCeti.iteratedPerronSum` repeatedly integrates
the partial sums from zero. When `E` is complete, `TauCeti.iteratedPerronSum_eq_sum_indicator`
writes the value at `t` as a sum of cut-off monomials for any natural cutoff at least `⌊t⌋₊`.
In the same complete space, `TauCeti.iteratedPerronSum_eq_weighted_sum` gives the finite-sum
side of Landau's iterated Perron identity.

Cauchy's formula for repeated integration holds even when `E` is incomplete.
`TauCeti.iteratedPerronSum_succ_eq_integral_smul_iteratedPerronSum_zero`
expresses order `j + 1` as a single integral of the partial sums with weight `(x - y)^j / j!`.
This form allows one to bound the integral using cancellation in those sums.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At order zero, `iteratedPerronSum` sums `a n` over `1 ≤ n ≤ x`. At each successive
order it takes the interval integral of the preceding order from `0` to `x`.
For complete `E`, `TauCeti.iteratedPerronSum_eq_weighted_sum` uses the individual coefficients.
`TauCeti.iteratedPerronSum_succ_eq_integral_smul_iteratedPerronSum_zero`
uses their partial sums and holds for arbitrary real normed spaces. -/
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

/-- In a complete real normed space, the `j`-fold integral of the partial sums of `a` at `t`
is the sum over `1 ≤ n ≤ N` of `a n` weighted by `(t - n)^j / j!` and cut off below at `n`,
for any `N ≥ ⌊t⌋₊`. -/
theorem iteratedPerronSum_eq_sum_indicator [CompleteSpace E] (a : ℕ → E) (j : ℕ) {t : ℝ}
    {N : ℕ} (hN : ⌊t⌋₊ ≤ N) :
    iteratedPerronSum a j t = ∑ n ∈ Finset.Icc 1 N,
      (Ici (n : ℝ)).indicator (fun s ↦ ((s - n) ^ j / (j.factorial : ℝ)) • a n) t := by
  induction j generalizing t with
  | zero =>
    rw [iteratedPerronSum_zero, ← Finset.sum_indicator_subset a (Finset.Icc_subset_Icc_right hN)]
    refine Finset.sum_congr rfl fun n hn ↦ Set.indicator_eq_indicator ?_ ?_
    · have hn := (Finset.mem_Icc.mp hn).1
      simp only [Finset.mem_coe, Finset.mem_Icc, hn, true_and, mem_Ici,
        Nat.le_floor_iff' (Nat.ne_zero_of_lt hn)]
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  | succ j ih =>
    rw [iteratedPerronSum_succ,
      intervalIntegral.integral_congr fun s hs ↦ ih (by
        apply le_trans _ hN
        simpa only [Nat.floor_mono.map_max, Nat.floor_zero, zero_max] using
          Nat.floor_le_floor hs.2),
      intervalIntegral.integral_finsetSum fun n _ ↦
        IntervalIntegrable.indicator (Continuous.intervalIntegrable (by fun_prop) 0 t)
          measurableSet_Ici.nullMeasurableSet]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [indicator_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le (Nat.cast_nonneg n)]

/-- In a complete real normed space, the `j`-fold integral of the partial sums of `a` equals
the sum over `1 ≤ n ≤ x` with weights `(x - n)^j / j!`. Order zero includes the endpoint. -/
theorem iteratedPerronSum_eq_weighted_sum [CompleteSpace E] (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a j x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((x - n) ^ j / (j.factorial : ℝ)) • a n := by
  rw [iteratedPerronSum_eq_sum_indicator a j (t := x) le_rfl]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
  exact indicator_of_mem (mem_Ici.mpr ((Nat.le_floor_iff' (Nat.ne_zero_of_lt hn)).mp hnx)) _

/-- **Cauchy's formula for repeated integration** in any real normed space. For every
`j : ℕ` and `x : ℝ`, the `(j + 1)`-fold iterated integral of the partial sums of `a` equals
`∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`.
When `E` is incomplete both integrals are zero by definition. -/
theorem iteratedPerronSum_succ_eq_integral_smul_iteratedPerronSum_zero
    (a : ℕ → E) (j : ℕ) (x : ℝ) :
    iteratedPerronSum a (j + 1) x =
      ∫ y in (0 : ℝ)..x, ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y := by
  by_cases hcomp : CompleteSpace E
  · -- Write the integrand as a finite sum of cut-off weights, each integrated termwise.
    have hstep (y : ℝ) (hy : y ∈ [[0, x]]) :
        ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (Ici (n : ℝ)).indicator (fun y ↦ ((x - y) ^ j / (j.factorial : ℝ)) • a n) y := by
      have hN : ⌊y⌋₊ ≤ ⌊x⌋₊ := by
        simpa only [Nat.floor_mono.map_max, Nat.floor_zero, zero_max] using Nat.floor_le_floor hy.2
      rw [iteratedPerronSum_eq_sum_indicator a 0 hN, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      exact (indicator_smul_apply _ (fun y ↦ (x - y) ^ j / (j.factorial : ℝ)) _ y).symm
    rw [iteratedPerronSum_eq_sum_indicator a (j + 1) (t := x) le_rfl,
      intervalIntegral.integral_congr hstep,
      intervalIntegral.integral_finsetSum fun n _ ↦
        IntervalIntegrable.indicator (Continuous.intervalIntegrable (by fun_prop) 0 x)
          measurableSet_Ici.nullMeasurableSet]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [indicator_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_indicator_Ici_const_sub_pow_div_factorial_of_le (Nat.cast_nonneg n)]
  · simp only [iteratedPerronSum_succ,
      _root_.intervalIntegral.integral_of_not_completeSpace hcomp]

end TauCeti
