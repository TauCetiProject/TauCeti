/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds

/-!
# Decimal checks for shifting intervals under the standard Gaussian measure

With `φ = gaussianPDFReal 0 1` and `Φ = cdf (gaussianReal 0 1)`, the interval `(a, b)` has
Gaussian measure `Φ(b) − Φ(a)` and Gaussian perimeter `φ(a) + φ(b)`.

* `(0, 1)` has measure `0.341345` and perimeter `0.640913`; its right shift to a half-line is
  `(0.408796, ∞)`, of measure `0.341345` and perimeter `0.366963`, up to `10⁻⁶`.
* Negative control: `(−1, 0)` has `a + b < 0`, and its right shifts `(−0.9, 0.063724)` and
  `(−0.5, 0.385003)`, of the same measure up to `10⁻⁶`, have perimeters `0.664218` and `0.722510`,
  both larger than `0.640913`.

The value `v` is checked as `|x − v| < 5 · 10⁻⁷`, or `< 10⁻⁶` where the endpoints are rounded.
The values of `Φ` come from partial sums of the alternating Maclaurin series of the error function
(`TauCeti.Probability.le_cdf_gaussianReal_of_le_sum_range`,
`TauCeti.Probability.cdf_gaussianReal_le_of_sum_range_le`), those of the density from
`TauCeti.Probability.gaussianPDFReal_zero_one_bounds`.
-/

open Finset ProbabilityTheory Real TauCeti.Probability

public noncomputable section

namespace TauCeti.Examples.GaussianIntervalShift

/-- `φ(0) + φ(1) = 0.640913`: the Gaussian perimeter of `(0, 1)`. -/
theorem abs_gaussianPDFReal_zero_add_gaussianPDFReal_one_sub_lt :
    |(gaussianPDFReal 0 1 0 + gaussianPDFReal 0 1 1) - 0.640913| < 5e-7 := by
  obtain ⟨h1, h2⟩ := gaussianPDFReal_zero_one_zero_mem_Ioo
  obtain ⟨h3, h4⟩ := gaussianPDFReal_zero_one_one_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `γ¹((0, 1)) = Φ(1) − Φ(0) = 0.341345`. -/
example : |(cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0) - 0.341345| < 5e-7 := by
  obtain ⟨hlo, hhi⟩ := cdf_gaussianReal_zero_one_one_mem_Ioo
  rw [cdf_gaussianReal_self 0 one_ne_zero, abs_sub_lt_iff]
  constructor <;> linarith

/-- `γ¹((0.408796, ∞)) = 1 − Φ(0.408796) = 0.341345`, up to `10⁻⁶`. -/
example : |(1 - cdf (gaussianReal 0 1) 0.408796) - 0.341345| < 1e-6 := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 0.408796) (c := 0.6586552) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 0.408796) (c := 0.6586554) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(0.408796) = 0.366963`, up to `10⁻⁶`. -/
example : |gaussianPDFReal 0 1 0.408796 - 0.366963| < 1e-6 := by
  have h := gaussianPDFReal_zero_one_bounds (x := 0.408796) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- The right shift `(0.408796, ∞)` of `(0, 1)` has smaller Gaussian perimeter. -/
example : gaussianPDFReal 0 1 0.408796 < gaussianPDFReal 0 1 0 + gaussianPDFReal 0 1 1 := by
  have h := gaussianPDFReal_zero_one_bounds (x := 0.408796) (by norm_num)
  have h0 := abs_gaussianPDFReal_zero_add_gaussianPDFReal_one_sub_lt
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff] at h0
  linarith

/-- `γ¹((−0.9, 0.063724)) = Φ(0.063724) − Φ(−0.9) = 0.341345`, up to `10⁻⁶`. -/
example :
    |(cdf (gaussianReal 0 1) 0.063724 - cdf (gaussianReal 0 1) (-0.9)) - 0.341345| < 1e-6 := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 0.063724) (c := 0.5254049) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 0.063724) (c := 0.5254051) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hlo' := le_cdf_gaussianReal_of_le_sum_range (r := 0.9) (c := 0.8159398) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi' := cdf_gaussianReal_le_of_sum_range_le (r := 0.9) (c := 0.8159400) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  rw [cdf_gaussianReal_zero_one_neg, abs_sub_lt_iff]
  constructor <;> linarith

/-- `γ¹((−0.5, 0.385003)) = Φ(0.385003) − Φ(−0.5) = 0.341345`, up to `10⁻⁶`. -/
example :
    |(cdf (gaussianReal 0 1) 0.385003 - cdf (gaussianReal 0 1) (-0.5)) - 0.341345| < 1e-6 := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 0.385003) (c := 0.6498823) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 0.385003) (c := 0.6498825) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hlo' := le_cdf_gaussianReal_of_le_sum_range (r := 0.5) (c := 0.6914624) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi' := cdf_gaussianReal_le_of_sum_range_le (r := 0.5) (c := 0.6914626) 5
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  rw [cdf_gaussianReal_zero_one_neg, abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(−0.9) = 0.2660852`, up to `10⁻⁷`. -/
example : |gaussianPDFReal 0 1 (-0.9) - 0.2660852| < 1e-7 := by
  have h := gaussianPDFReal_zero_one_bounds (x := -0.9) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(0.063724) = 0.3981331`, up to `10⁻⁷`. -/
example : |gaussianPDFReal 0 1 0.063724 - 0.3981331| < 1e-7 := by
  have h := gaussianPDFReal_zero_one_bounds (x := 0.063724) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(−0.5) = 0.3520653`, up to `10⁻⁷`. -/
example : |gaussianPDFReal 0 1 (-0.5) - 0.3520653| < 1e-7 := by
  have h := gaussianPDFReal_zero_one_bounds (x := -0.5) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `φ(0.385003) = 0.3704443`, up to `10⁻⁷`. -/
example : |gaussianPDFReal 0 1 0.385003 - 0.3704443| < 1e-7 := by
  have h := gaussianPDFReal_zero_one_bounds (x := 0.385003) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- The right shifts of `(−1, 0)` have perimeters `0.664218` and `0.722510`, both larger than
the perimeter `0.640913` of `(0, 1)`: the shift lemma needs `a + b ≥ 0`. -/
example :
    |(gaussianPDFReal 0 1 (-0.9) + gaussianPDFReal 0 1 0.063724) - 0.664218| < 1e-6 ∧
      |(gaussianPDFReal 0 1 (-0.5) + gaussianPDFReal 0 1 0.385003) - 0.722510| < 1e-6 ∧
      gaussianPDFReal 0 1 0 + gaussianPDFReal 0 1 1 <
        gaussianPDFReal 0 1 (-0.9) + gaussianPDFReal 0 1 0.063724 ∧
      gaussianPDFReal 0 1 0 + gaussianPDFReal 0 1 1 <
        gaussianPDFReal 0 1 (-0.5) + gaussianPDFReal 0 1 0.385003 := by
  have h1 := gaussianPDFReal_zero_one_bounds (x := -0.9) (by norm_num)
  have h2 := gaussianPDFReal_zero_one_bounds (x := 0.063724) (by norm_num)
  have h3 := gaussianPDFReal_zero_one_bounds (x := -0.5) (by norm_num)
  have h4 := gaussianPDFReal_zero_one_bounds (x := 0.385003) (by norm_num)
  have h0 := abs_gaussianPDFReal_zero_add_gaussianPDFReal_one_sub_lt
  norm_num [sum_range_succ, Nat.factorial] at h1 h2 h3 h4
  rw [abs_sub_lt_iff] at h0
  rw [abs_sub_lt_iff, abs_sub_lt_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end TauCeti.Examples.GaussianIntervalShift
