/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds

/-!
# Checks for the mean-value bounds on the Gaussian cdf and quantile

With `φ = gaussianPDFReal 0 1`, `Φ = cdf (gaussianReal 0 1)` and
`Φ⁻¹ = (gaussianReal 0 1).quantile`:

* On a degenerate interval `a = b` both mean-value bounds read `0 ≤ 0`.
* On `[0, 1]`: `0.24197 < φ(1) ≤ Φ(1) − 1/2 ≤ φ(0) < 0.39895`, while `Φ(1) − 1/2 ≈ 0.34134`.
* With the empty grid `a₀ = 0`: `Φ⁻¹ (1/2) ≤ 0`, which `Φ 0 = 1/2` sharpens to `Φ⁻¹ (1/2) = 0`,
  and `Φ 0 = 1/2 < 3/4` gives `0 < Φ⁻¹ (3/4)`.
* With the one-panel grid `0, 1`: `7/10 ≤ 1/2 + φ(1) ≈ 0.742` gives `Φ⁻¹ (7/10) ≤ 1`, and
  `1/2 + φ(0) ≈ 0.899 < 19/20` gives `1 < Φ⁻¹ (19/20)`.

The decimal values of `φ` come from `TauCeti.Probability.gaussianPDFReal_zero_one_one_mem_Ioo`
and the bounds `Real.inv_sqrt_two_mul_pi_gt_d8`, `Real.inv_sqrt_two_mul_pi_lt_d8` on
`φ(0) = (2π)^{−1/2}`.
-/

public section

noncomputable section

open ProbabilityTheory Real Set TauCeti.Probability

example (a : ℝ) (ha : 0 ≤ a) :
    (a - a) * gaussianPDFReal 0 1 a ≤ cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) a ∧
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) a ≤ (a - a) * gaussianPDFReal 0 1 a :=
  ⟨sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 ha le_rfl,
    cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 ha le_rfl⟩

example : 0.24197 < cdf (gaussianReal 0 1) 1 - 1 / 2 ∧
    cdf (gaussianReal 0 1) 1 - 1 / 2 < 0.39895 := by
  have h1 := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 le_rfl zero_le_one
  have h2 := cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 le_rfl zero_le_one
  have h3 := gaussianPDFReal_zero_one_one_mem_Ioo
  have h4 := inv_sqrt_two_mul_pi_lt_d8
  rw [cdf_gaussianReal_self 0 one_ne_zero] at h1 h2
  rw [gaussianPDFReal_self] at h2
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith

example : (gaussianReal 0 1).quantile (1 / 2) ≤ 0 :=
  quantile_gaussianReal_le_of_le_half_add_sum 0 1 (a := fun _ => 0) (n := 0) rfl
    monotoneOn_const (by norm_num) (by simp)

example : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  rw [← cdf_gaussianReal_self 0 one_ne_zero,
    quantile_cdf_gaussianReal (m := 0) (v := 1) one_ne_zero]

example : 0 < (gaussianReal 0 1).quantile (3 / 4) :=
  lt_quantile_gaussianReal_of_half_add_sum_lt 0 one_ne_zero (a := fun _ => 0) (n := 0) rfl
    monotoneOn_const (by norm_num) (by norm_num)

example : (gaussianReal 0 1).quantile (7 / 10) ≤ 1 := by
  have h := gaussianPDFReal_zero_one_one_mem_Ioo
  simpa using quantile_gaussianReal_le_of_le_half_add_sum 0 1 (a := fun i => i) (n := 1)
    (p := 7 / 10) (by simp) (Nat.mono_cast.monotoneOn _) (by norm_num)
    (by simp only [Finset.sum_range_one]; norm_num at h ⊢; linarith [h.1])

example : 1 < (gaussianReal 0 1).quantile (19 / 20) := by
  have h := inv_sqrt_two_mul_pi_lt_d8
  simpa using lt_quantile_gaussianReal_of_half_add_sum_lt 0 one_ne_zero (a := fun i => i)
    (n := 1) (p := 19 / 20) (by simp) (Nat.mono_cast.monotoneOn _) (by norm_num)
    (by simp only [Finset.sum_range_one]; norm_num at h ⊢; linarith)
