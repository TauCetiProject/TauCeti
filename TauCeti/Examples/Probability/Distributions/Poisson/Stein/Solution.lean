/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Stein.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Values of the Poisson Stein solution

Let `f_A = TauCeti.Probability.poissonSteinSolution r A` be the solution of the Stein equation
`r f(k + 1) - k f(k) = 1_A(k) - Po(r)(A)` of the Poisson law of rate `r`. This file computes it in
small cases and compares the two bounds on it with its largest values.

* For `r = 1` and `A = {0}` the values at `0`, `1` and `2` are `0`, `1 - e⁻¹ ≈ 0.6321` and
  `1 - 2 e⁻¹ ≈ 0.2642`.
* At rate `0` the function `f_A` vanishes and does not solve the Stein equation for `A = {1}`.
* The largest `|f_A(k)|` over all `A` and `k` is `1 - e⁻¹ ≈ 0.6321` for `r = 1`,
  `3/4 (1 - 3 e⁻²) ≈ 0.4455` for `r = 2`, attained at `k = 2`, and approximately `0.1984` for
  `r = 10`, attained at `k = 10`. The general bound
  `TauCeti.Probability.abs_poissonSteinSolution_le`, which is `min(1, r^(-1/2))`, gives `1`,
  `0.7071…` and `0.3162…`.
* The Stein factor `(1 - e^(-r)) / r` is smaller than `min(1, 1/r)` for every `r > 0`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Lemmas 4.2 and 4.4 and Theorems 4.6 and 4.7.
-/

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

public section

namespace TauCeti.Examples.PoissonStein

/-! ### The solution for `A = {0}` at rate `1` -/

/-- For `r = 1` and `A = {0}`, `f_A(0) = 0`, `f_A(1) = 1 - e⁻¹` and `f_A(2) = 1 - 2 e⁻¹`. -/
theorem poissonSteinSolution_one_singleton_zero :
    poissonSteinSolution 1 {0} 0 = 0 ∧
      poissonSteinSolution 1 {0} 1 = 1 - Real.exp (-1) ∧
      poissonSteinSolution 1 {0} 2 = 1 - 2 * Real.exp (-1) := by
  have h1 : poissonSteinSolution 1 {0} 1 = 1 - Real.exp (-1) := by
    simpa using poissonSteinSolution_singleton_zero_one 1
  have h2 := poissonSteinSolution_stein one_pos {0} 1
  simp only [poissonMeasure_real_singleton_zero, h1, NNReal.coe_one, Nat.cast_one, one_mul,
    Nat.reduceAdd, mem_singleton_iff, one_ne_zero, not_false_eq_true, indicator_of_notMem] at h2
  exact ⟨poissonSteinSolution_zero_right 1 {0}, h1, by linarith⟩

/-- The decimal values of `f_{0}(1)` and `f_{0}(2)` at rate `1`. -/
example :
    |poissonSteinSolution 1 {0} 1 - 0.6321| < 1e-4 ∧
      |poissonSteinSolution 1 {0} 2 - 0.2642| < 1e-4 := by
  obtain ⟨-, h1, h2⟩ := poissonSteinSolution_one_singleton_zero
  have := Real.exp_neg_one_gt_d9
  have := Real.exp_neg_one_lt_d9
  rw [h1, h2, abs_lt, abs_lt]
  norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The Stein equation for `r = 1` and `A = {0}` at `k = 1` reads `f_A(2) - f_A(1) = 0 - e⁻¹`. -/
example : poissonSteinSolution 1 {0} 2 - poissonSteinSolution 1 {0} 1 = 0 - Real.exp (-1) := by
  obtain ⟨-, h1, h2⟩ := poissonSteinSolution_one_singleton_zero
  rw [h1, h2]
  ring

/-- The hypothesis `0 < r` of `poissonSteinSolution_stein` is needed: for `r = 0`, `A = {1}` and
`k = 1` the left side of the Stein equation is `0` and the right side is `1`. -/
example :
    (((0 : ℝ≥0) : ℝ) * poissonSteinSolution 0 {1} (1 + 1) -
        ((1 : ℕ) : ℝ) * poissonSteinSolution 0 {1} 1 = 0) ∧
      ({1} : Set ℕ).indicator 1 1 - (poissonMeasure 0).real {1} = 1 := by
  simp [poissonMeasure_zero]

/-! ### The largest values of the solution -/

/-- For `r = 1` the largest `|f_A(k)|` is `1 - e⁻¹ ≈ 0.6321`, the value at `k = 1` for
`A = {0}`. -/
example :
    IsGreatest (range fun p : Set ℕ × ℕ ↦ |poissonSteinSolution 1 p.1 p.2|)
      (1 - Real.exp (-1)) := by
  have hl := Real.exp_neg_one_gt_d9
  have hu := Real.exp_neg_one_lt_d9
  have hv : poissonSteinSolution 1 (Iio 1) 1 = 1 - Real.exp (-1) := by
    simpa using poissonSteinSolution_Iio_add_one_self 1 0
  rw [← hv]
  refine isGreatest_abs_poissonSteinSolution fun k ↦ ?_
  rw [hv]
  rcases lt_or_ge k 3 with hk | hk
  · interval_cases k
    · simp
    · exact hv.le
    · rw [poissonSteinSolution_Iio_add_one_self 1 1]
      norm_num [Finset.sum_range_succ]
      linarith
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    refine (le_abs_self _).trans
      ((abs_poissonSteinSolution_le_inv_sub 1 _ (by push_cast; linarith)).trans ?_)
    calc ((k : ℝ) - (1 : ℝ≥0))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by push_cast; linarith)
      _ ≤ 1 - Real.exp (-1) := by linarith

/-- For `r = 2` the largest `|f_A(k)|` is `3/4 (1 - 3 e⁻²) ≈ 0.4455`, the value at `k = 2` for
`A = {0, 1}`. -/
example :
    IsGreatest (range fun p : Set ℕ × ℕ ↦ |poissonSteinSolution 2 p.1 p.2|)
        (3 / 4 * (1 - 3 * Real.exp (-2))) ∧
      |3 / 4 * (1 - 3 * Real.exp (-2)) - 0.4455| < 1e-4 := by
  have he : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hl : 0.1353352 < Real.exp (-2) := by
    rw [he]
    exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_neg_one_gt_d9.le 2)
  have hu : Real.exp (-2) < 0.1353353 := by
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 2).trans_lt
      (by norm_num)
  norm_num at hl hu
  have hv : poissonSteinSolution 2 (Iio 2) 2 = 3 / 4 * (1 - 3 * Real.exp (-2)) := by
    rw [poissonSteinSolution_Iio_add_one_self 2 1]
    norm_num [Finset.sum_range_succ]
    ring
  refine ⟨?_, by rw [abs_lt]; constructor <;> norm_num <;> linarith⟩
  rw [← hv]
  refine isGreatest_abs_poissonSteinSolution fun k ↦ ?_
  rw [hv]
  rcases lt_or_ge k 5 with hk | hk
  · rcases k with _ | m
    · rw [poissonSteinSolution_zero_right]
      linarith
    · have hm : m < 4 := by omega
      rw [poissonSteinSolution_Iio_add_one_self]
      interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.factorial] <;> linarith
  · have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
    refine (le_abs_self _).trans
      ((abs_poissonSteinSolution_le_inv_sub 2 _ (by push_cast; linarith)).trans ?_)
    calc ((k : ℝ) - (2 : ℝ≥0))⁻¹ ≤ 3⁻¹ := inv_anti₀ three_pos (by push_cast; linarith)
      _ ≤ 3 / 4 * (1 - 3 * Real.exp (-2)) := by linarith

/-- For `r = 10` the largest `|f_A(k)|` is the value at `k = 10` for `A = {0, …, 9}`, which is
approximately `0.1984`. -/
example :
    IsGreatest (range fun p : Set ℕ × ℕ ↦ |poissonSteinSolution 10 p.1 p.2|)
        (poissonSteinSolution 10 (Iio 10) 10) ∧
      |poissonSteinSolution 10 (Iio 10) 10 - 0.1984| < 1e-4 := by
  have he : Real.exp (-10) = Real.exp (-1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
  have hl : 0.00004539992 < Real.exp (-10) := by
    rw [he]
    exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_neg_one_gt_d9.le 10)
  have hu : Real.exp (-10) < 0.00004539994 := by
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 10).trans_lt
      (by norm_num)
  norm_num at hl hu
  have hv := poissonSteinSolution_Iio_add_one_self 10 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hv
  refine ⟨isGreatest_abs_poissonSteinSolution fun k ↦ ?_,
    by rw [hv, abs_lt]; constructor <;> norm_num <;> linarith⟩
  rcases lt_or_ge k 16 with hk | hk
  · rcases k with _ | m
    · rw [poissonSteinSolution_zero_right, hv]
      linarith
    · have hm : m < 15 := by omega
      rw [poissonSteinSolution_Iio_add_one_self, hv]
      interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.factorial] <;> linarith
  · have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
    refine (le_abs_self _).trans
      ((abs_poissonSteinSolution_le_inv_sub 10 _ (by push_cast; linarith)).trans ?_)
    calc ((k : ℝ) - (10 : ℝ≥0))⁻¹ ≤ 6⁻¹ := inv_anti₀ (by norm_num) (by push_cast; linarith)
      _ ≤ poissonSteinSolution 10 (Iio 10) 10 := by rw [hv]; linarith

/-! ### The Stein factor -/

/-- The Stein factor `(1 - e^(-r)) / r` is strictly smaller than `min(1, 1/r)` at every positive
rate. At `r = 1` the two are `1 - e⁻¹ ≈ 0.6321` and `1`. -/
example {r : ℝ} (hr : 0 < r) : (1 - Real.exp (-r)) / r < min 1 (1 / r) := by
  rw [lt_min_iff, div_lt_one hr, div_lt_div_iff_of_pos_right hr]
  constructor
  · linarith [Real.add_one_lt_exp (neg_ne_zero.2 hr.ne')]
  · linarith [Real.exp_pos (-r)]

end TauCeti.Examples.PoissonStein
