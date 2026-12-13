/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.HookLength.BetaNumbers

/-!
# The excess of the hook product over the row factorials

For a Young diagram of width `w` with at most `r` rows, the ratio of the hook product to
the product of the row factorials is between `1` and `(w + r - 1) ^ (r.choose 2)`.
The logarithm of this ratio is the normalization term in the slope bounds for integral
Weyl lattices with the Fischer metric.

The bound is the hook-product comparison in Levent Alpöge's
[`HookBound.lean`][hook-bound], here with the base `w + r - 1` from the beta-number formula.

[hook-bound]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/PeriodIntegrals/HookBound.lean
-/

public section

namespace YoungDiagram

open Finset

/-- For at most `r` rows, the hook product exceeds the product of the row factorials
by a factor of at most `(μ.rowLen 0 + r - 1) ^ (r.choose 2)`. Empty rows are allowed. -/
theorem prod_hookLength_le_prod_factorial_rowLen_mul (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    (∏ c ∈ μ.cells, μ.hookLength c) ≤
      (∏ i ∈ range r, (μ.rowLen i).factorial) * (μ.rowLen 0 + r - 1) ^ r.choose 2 := by
  have hdiff : 1 ≤ ∏ i ∈ range r, ∏ j ∈ Ico (i + 1) r, (μ.betaNumber r i - μ.betaNumber r j) := by
    refine one_le_prod fun i _ ↦ one_le_prod fun j hj ↦ ?_
    have ⟨hij, hjr⟩ := mem_Ico.mp hj
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.sub_ne_zero_of_lt (μ.betaNumber_lt_betaNumber hij hjr))
  have hsum : (∑ i ∈ range r, (r - 1 - i)) = r.choose 2 := by
    rw [sum_range_reflect (fun i ↦ i) r, sum_range_id, Nat.choose_two_right]
  calc
    (∏ c ∈ μ.cells, μ.hookLength c) ≤ ∏ i ∈ range r, (μ.betaNumber r i).factorial := by
      rw [← μ.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial hr]
      exact le_mul_of_one_le_right (Nat.zero_le _) hdiff
    _ = (∏ i ∈ range r, (μ.rowLen i).factorial) *
        ∏ i ∈ range r, (μ.rowLen i + 1).ascFactorial (r - 1 - i) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [betaNumber_def, Nat.factorial_mul_ascFactorial]
    _ ≤ (∏ i ∈ range r, (μ.rowLen i).factorial) *
        ∏ i ∈ range r, (μ.rowLen 0 + r - 1) ^ (r - 1 - i) := by
      refine Nat.mul_le_mul_left _ (prod_le_prod fun i hi ↦ ?_)
      refine (Nat.ascFactorial_le_pow_add _ _).trans (Nat.pow_le_pow_left ?_ _)
      have := μ.rowLen_anti 0 i (Nat.zero_le i)
      have := mem_range.mp hi
      omega
    _ = _ := by rw [prod_pow_eq_pow_sum, hsum]

/-- In logarithmic form, the excess over the row factorials is nonnegative and is at most
`r.choose 2 * log (μ.rowLen 0 + r - 1)`. This is the cost of replacing row factorials by
hook lengths in the normalization of the Fischer form. -/
theorem log_prod_hookLength_sub_sum_log_factorial_rowLen_mem_Icc (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    Real.log (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) -
      (∑ i ∈ range r, Real.log (μ.rowLen i).factorial) ∈
      Set.Icc 0 (r.choose 2 * Real.log (↑(μ.rowLen 0 + r - 1) : ℝ)) := by
  have hfact : 0 < ∏ i ∈ range r, ((μ.rowLen i).factorial : ℝ) :=
    prod_pos fun _ _ ↦ by positivity
  have hlo : (∏ i ∈ range r, ((μ.rowLen i).factorial : ℝ)) ≤
      ∏ c ∈ μ.cells, (μ.hookLength c : ℝ) := by
    exact_mod_cast μ.prod_factorial_rowLen_le_prod_hookLength r
  have hhi : (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) ≤
      (∏ i ∈ range r, ((μ.rowLen i).factorial : ℝ)) *
        (↑(μ.rowLen 0 + r - 1) : ℝ) ^ r.choose 2 := by
    exact_mod_cast μ.prod_hookLength_le_prod_factorial_rowLen_mul hr
  rw [← Real.log_prod (fun _ _ ↦ by positivity)]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hfact hlo), sub_le_iff_le_add.mpr ?_⟩
  have hpow : ((↑(μ.rowLen 0 + r - 1) : ℝ) ^ r.choose 2) ≠ 0 :=
    right_ne_zero_of_mul (ne_of_gt ((hfact.trans_le hlo).trans_le hhi))
  calc
    _ ≤ Real.log ((∏ i ∈ range r, ((μ.rowLen i).factorial : ℝ)) *
        (↑(μ.rowLen 0 + r - 1) : ℝ) ^ r.choose 2) := Real.log_le_log (hfact.trans_le hlo) hhi
    _ = _ := by rw [Real.log_mul hfact.ne' hpow, Real.log_pow, add_comm]

end YoungDiagram
