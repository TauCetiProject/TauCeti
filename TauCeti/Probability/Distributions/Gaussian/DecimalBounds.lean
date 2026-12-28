/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Decimal bounds on the standard Gaussian density and distribution function

For `x² ≤ 2`, the standard Gaussian density `φ(x) = (2π)^{-1/2} e^{-x²/2}` is bounded on both
sides by polynomials in `x²` with decimal coefficients, from the eight-decimal bounds
`Real.inv_sqrt_two_mul_pi_gt_d8`, `Real.inv_sqrt_two_mul_pi_lt_d8` on `(2π)^{-1/2}` and Mathlib's
eight-term bound `Real.exp_bound` on `e^{-x²/2}`. Evaluating these polynomials at a decimal point
gives `φ` there to about seven decimal places. At `0`, `1` and `2`, the bounds on `(2π)^{-1/2}` and
`e^{-1/2}` give `φ` to eight decimal places. For `0 ≤ r` with `r² ≤ 6`, the partial sums of the
alternating error function series, with the same bounds on `(2π)^{-1/2}`, give decimal bounds on the
distribution function `Φ(r)`; at `1` and `2` they give `Φ` to about seven decimal places.

## Main statements

* `TauCeti.Probability.gaussianPDFReal_zero_one_bounds` — two-sided polynomial bounds on
  `gaussianPDFReal 0 1 x` for `x² ≤ 2`.
* `TauCeti.Probability.gaussianPDFReal_zero_one_eq_mul_exp_sq` — `φ(x)` in terms of the square of
  `e^{-x²/4}`, for decimal bounds beyond `x² ≤ 2`.
* `TauCeti.Probability.gaussianPDFReal_zero_one_zero_mem_Ioo`,
  `TauCeti.Probability.gaussianPDFReal_zero_one_one_mem_Ioo`,
  `TauCeti.Probability.gaussianPDFReal_zero_one_two_mem_Ioo` — `φ(0)`, `φ(1)` and `φ(2)` to eight
  decimal places, from the eight-decimal bounds on `(2π)^{-1/2}` and `e^{-1/2}`.
* `TauCeti.Probability.le_cdf_gaussianReal_of_le_sum_range`,
  `TauCeti.Probability.cdf_gaussianReal_le_of_sum_range_le` — decimal bounds on `Φ(r)` from a given
  number of terms of the error function series.
* `TauCeti.Probability.cdf_gaussianReal_zero_one_one_mem_Ioo`,
  `TauCeti.Probability.cdf_gaussianReal_zero_one_two_mem_Ioo` — `Φ(1)` and `Φ(2)` with an error
  below `3 · 10⁻⁸`.
-/

open Finset ProbabilityTheory Real

public section

namespace TauCeti.Probability

/-- Two-sided bounds on `φ(x)` for `x² ≤ 2`, from the bounds on `(2π)^{−1/2}` and the eight-term
bound `Real.exp_bound` on `e^{−x²/2}`, whose remainder is `(x²/2)⁸ · 9 / (8! · 8)`. -/
theorem gaussianPDFReal_zero_one_bounds {x : ℝ} (hx : x ^ 2 ≤ 2) :
    0.39894228 * (∑ i ∈ range 8, (-(x ^ 2 / 2)) ^ i / i.factorial -
        (x ^ 2 / 2) ^ 8 * (9 / (40320 * 8))) < gaussianPDFReal 0 1 x ∧
    gaussianPDFReal 0 1 x < 0.39894229 * (∑ i ∈ range 8, (-(x ^ 2 / 2)) ^ i / i.factorial +
        (x ^ 2 / 2) ^ 8 * (9 / (40320 * 8))) := by
  have hx0 : 0 ≤ x ^ 2 / 2 := by positivity
  have he := Real.exp_bound (x := -(x ^ 2 / 2)) (by rw [abs_neg, abs_of_nonneg hx0]; linarith)
    (n := 8) (by norm_num)
  rw [abs_neg, abs_of_nonneg hx0, abs_le] at he
  norm_num [Nat.factorial] at he
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  have h3 := exp_pos (-(x ^ 2 / 2))
  rw [gaussianPDFReal_zero_one]
  constructor <;> nlinarith

/-- The density `φ(x)` as a multiple of the square of `e^{-x²/4}`. The exponent is half of the one
in `φ(x)`, so bounds on the exponential function near `0`, such as `Real.exp_bound`, apply for
`x² ≤ 4`. -/
theorem gaussianPDFReal_zero_one_eq_mul_exp_sq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 4)) ^ 2 := by
  rw [gaussianPDFReal_zero_one, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- `φ(0) = (2π)^{-1/2} ≈ 0.39894228`, from the decimal bounds on `(2π)^{-1/2}`. -/
theorem gaussianPDFReal_zero_one_zero_mem_Ioo :
    gaussianPDFReal 0 1 0 ∈ Set.Ioo 0.39894228 0.39894229 := by
  have h : gaussianPDFReal 0 1 0 = (√(2 * π))⁻¹ := by simp
  rw [h]
  exact ⟨inv_sqrt_two_mul_pi_gt_d8, inv_sqrt_two_mul_pi_lt_d8⟩

/-- `φ(1) ≈ 0.24197073`, from the decimal bounds on `(2π)^{-1/2}` and `e^{-1/2}`. -/
theorem gaussianPDFReal_zero_one_one_mem_Ioo :
    gaussianPDFReal 0 1 1 ∈ Set.Ioo 0.24197072 0.24197074 := by
  rw [gaussianPDFReal_zero_one]
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  have h3 := exp_neg_half_gt_d8
  have h4 := exp_neg_half_lt_d8
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith

/-- `φ(2) ≈ 0.05399097`, from the decimal bounds on `(2π)^{-1/2}` and `e^{-1/2}`. -/
theorem gaussianPDFReal_zero_one_two_mem_Ioo :
    gaussianPDFReal 0 1 2 ∈ Set.Ioo 0.05399096 0.05399098 := by
  rw [gaussianPDFReal_zero_one]
  have hsq : exp (-(2 ^ 2 / 2)) = exp (-(1 / 2)) ^ 4 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [hsq]
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  have h3 := exp_neg_half_gt_d8
  have h4 := exp_neg_half_lt_d8
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [pow_lt_pow_left₀ h3 (by norm_num) (four_ne_zero),
    pow_lt_pow_left₀ h4 (exp_pos _).le (four_ne_zero)]

/-- A lower bound on `Φ(r)`, for `0 ≤ r` with `r² ≤ 6`, from the first `2k` terms of the error
function series and a decimal lower bound on `(2π)^{-1/2}`. -/
theorem le_cdf_gaussianReal_of_le_sum_range {r c : ℝ} (k : ℕ) (hr : 0 ≤ r) (hr6 : r ^ 2 ≤ 6)
    (hc : c ≤ 1 / 2 + r * 0.39894228 *
      ∑ i ∈ range (2 * k), (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1))) :
    c ≤ cdf (gaussianReal 0 1) r := by
  have hlo := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half hr hr6 k
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  rw [div_eq_mul_inv _ √(2 * π)] at hlo
  generalize (√(2 * π))⁻¹ = s at hlo h1
  -- a negative partial sum gives a bound below `1 / 2 = Φ(0) ≤ Φ(r)`
  have h0 : 1 / 2 ≤ cdf (gaussianReal 0 1) r :=
    (cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le (monotone_cdf _ hr)
  rcases le_total 0 (r * ∑ i ∈ range (2 * k),
    (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1))) with h | h <;> nlinarith

/-- An upper bound on `Φ(r)`, for `0 ≤ r` with `r² ≤ 6`, from the first `2k + 1` terms of the error
function series and a decimal upper bound on `(2π)^{-1/2}`. -/
theorem cdf_gaussianReal_le_of_sum_range_le {r c : ℝ} (k : ℕ) (hr : 0 ≤ r) (hr6 : r ^ 2 ≤ 6)
    (hc : 1 / 2 + r * 0.39894229 * ∑ i ∈ range (2 * k + 1),
      (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1)) ≤ c) :
    cdf (gaussianReal 0 1) r ≤ c := by
  have hhi := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one hr hr6 k
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  rw [div_eq_mul_inv _ √(2 * π)] at hhi
  generalize (√(2 * π))⁻¹ = s at hhi h1 h2
  -- the partial sum is nonnegative, since it bounds `Φ(r) - 1 / 2 ≥ 0` from above
  have h0 : 1 / 2 ≤ cdf (gaussianReal 0 1) r :=
    (cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le (monotone_cdf _ hr)
  have hs : 0 < s := h1.trans' (by norm_num)
  have hsum : 0 ≤ r * ∑ i ∈ range (2 * k + 1),
      (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1)) :=
    nonneg_of_mul_nonneg_left (by linarith) hs
  nlinarith [mul_le_mul_of_nonneg_left h2.le hsum]

/-- `Φ(1) ≈ 0.84134475`, from the error function series and the decimal bounds on
`(2π)^{-1/2}`. -/
theorem cdf_gaussianReal_zero_one_one_mem_Ioo :
    cdf (gaussianReal 0 1) 1 ∈ Set.Ioo 0.84134474 0.84134476 := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 1) (c := 0.841344745) 6 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 1) (c := 0.841344755) 6 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  constructor <;> linarith

/-- `Φ(2) ≈ 0.97724987`, from the error function series and the decimal bounds on
`(2π)^{-1/2}`. -/
theorem cdf_gaussianReal_zero_one_two_mem_Ioo :
    cdf (gaussianReal 0 1) 2 ∈ Set.Ioo 0.97724986 0.97724989 := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 2) (c := 0.977249865) 8 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 2) (c := 0.977249885) 8 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  constructor <;> linarith

end TauCeti.Probability
