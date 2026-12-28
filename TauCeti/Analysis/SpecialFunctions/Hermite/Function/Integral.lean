/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Wallis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Tail
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integrals of the Hermite functions

The integral over the line of an odd Hermite function `ψₙ` vanishes. The integral of the derivative
`ψₙ'` also vanishes, so by the ladder relation
`√(n / 2) ∫ ψₙ₋₁ = √((n + 1) / 2) ∫ ψₙ₊₁`. Starting from the Gaussian integral of `ψ₀`, the
integrals of the even Hermite functions are positive and are given by Wallis' product,
`Wₖ (2k + 1) (∫ ψ₂ₖ)⁴ = 4 π`, where `Wₖ → π / 2`. Hence `(2n)^{1/4} ∫ ψₙ → 2` along the even `n`.

## Main results

* `TauCeti.integral_dilatedHermiteFunction_of_odd`: the integrals of the dilates of the odd Hermite
  functions vanish.
* `TauCeti.integral_hermiteFunction_two_mul_pos`: those of the even ones are positive.
* `TauCeti.wallisW_mul_integral_hermiteFunction_pow_four`: the Wallis identity.
* `TauCeti.tendsto_rpow_mul_integral_hermiteFunction`: the asymptotics `(4k)^{1/4} ∫ ψ₂ₖ → 2`.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace TauCeti

/-- The integral of an odd dilated Hermite function vanishes. -/
theorem integral_dilatedHermiteFunction_of_odd (c : ℝ) {n : ℕ} (hn : Odd n) :
    ∫ x, dilatedHermiteFunction c n x = 0 :=
  MeasureTheory.integral_eq_zero_of_odd
    (.of_forall fun x ↦ by rw [dilatedHermiteFunction_neg, hn.neg_one_pow, neg_one_mul])

/-- The Gaussian integral of `ψ₀`. -/
private theorem integral_hermiteFunction_zero :
    ∫ x, hermiteFunction 0 x = √(π / (1 / 2)) / √(√π) := by
  simp only [hermiteFunction_zero, integral_div]
  rw [← integral_gaussian (1 / 2)]
  exact congrArg (· / _) (integral_congr_ae (.of_forall fun x ↦ by ring_nf))

/-- `(2k + 2) (∫ ψ₂ₖ₊₂)² = (2k + 1) (∫ ψ₂ₖ)²`, with `∫ ψ₂ₖ₊₂` a positive multiple of `∫ ψ₂ₖ`. -/
private theorem sqrt_mul_integral_hermiteFunction (k : ℕ) :
    √((2 * k + 1 : ℝ) / 2) * ∫ x, hermiteFunction (2 * k) x =
      √((2 * k + 2 : ℝ) / 2) * ∫ x, hermiteFunction (2 * k + 2) x := by
  have h := mul_integral_dilatedHermiteFunction_pred 1 (2 * k + 1)
  simp only [dilatedHermiteFunction_def, sqrt_one, one_mul, Nat.add_sub_cancel] at h
  push_cast at h
  rwa [add_assoc, one_add_one_eq_two] at h

/-- The integral of an even Hermite function is positive. -/
theorem integral_hermiteFunction_two_mul_pos (k : ℕ) : 0 < ∫ x, hermiteFunction (2 * k) x := by
  induction k with
  | zero =>
    rw [mul_zero, integral_hermiteFunction_zero]
    positivity
  | succ k ih =>
    have h := sqrt_mul_integral_hermiteFunction k
    have h1 : 0 < √((2 * k + 1 : ℝ) / 2) * ∫ x, hermiteFunction (2 * k) x := by positivity
    rw [h] at h1
    exact pos_of_mul_pos_right h1 (sqrt_nonneg _)

/-- **The Wallis identity for the integrals of the Hermite functions**:
`Wₖ (2k + 1) (∫ ψ₂ₖ)⁴ = 4 π`, where `Wₖ` is the partial Wallis product `Real.Wallis.W k`. -/
theorem wallisW_mul_integral_hermiteFunction_pow_four (k : ℕ) :
    Wallis.W k * (2 * k + 1) * (∫ x, hermiteFunction (2 * k) x) ^ 4 = 4 * π := by
  induction k with
  | zero =>
    simp only [mul_zero, integral_hermiteFunction_zero, div_pow, Wallis.W,
      Finset.range_zero, Finset.prod_empty, CharP.cast_eq_zero, zero_add, one_mul]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_sqrt (by positivity),
      sq_sqrt (sqrt_nonneg _), sq_sqrt pi_pos.le]
    field_simp
    norm_num
  | succ k ih =>
    have h := congrArg (· ^ 2) (sqrt_mul_integral_hermiteFunction k)
    simp only [mul_pow] at h
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)] at h
    have h' : (∫ x, hermiteFunction (2 * k + 2) x) ^ 2 =
        (2 * k + 1) / (2 * k + 2) * (∫ x, hermiteFunction (2 * k) x) ^ 2 := by
      field_simp
      linarith
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h', Wallis.W_succ, ← ih]
    push_cast
    field_simp
    ring

/-- **The integrals of the even Hermite functions decay like `n^{-1/4}`**:
`(4k)^{1/4} ∫ ψ₂ₖ → 2`. -/
theorem tendsto_rpow_mul_integral_hermiteFunction :
    Tendsto (fun k : ℕ ↦ (4 * k : ℝ) ^ (1 / 4 : ℝ) * ∫ x, hermiteFunction (2 * k) x) atTop
      (𝓝 2) := by
  have h1 : Tendsto (fun k : ℕ ↦ 8 * π * ((k : ℝ) / (k + 1 / 2)) * (Wallis.W k)⁻¹) atTop
      (𝓝 (8 * π * 1 * (π / 2)⁻¹)) :=
    ((tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).const_mul _).mul
      (Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity))
  have h2 := (Real.continuousAt_rpow_const (8 * π * 1 * (π / 2)⁻¹) (1 / 4)
    (.inr (by norm_num))).tendsto.comp h1
  have h3 : (8 * π * 1 * (π / 2)⁻¹) ^ (1 / 4 : ℝ) = 2 := by
    rw [show 8 * π * 1 * (π / 2)⁻¹ = 2 ^ (4 : ℕ) by field_simp; norm_num, one_div]
    exact pow_rpow_inv_natCast zero_le_two four_ne_zero
  rw [h3] at h2
  refine h2.congr fun k ↦ ?_
  have hpos := integral_hermiteFunction_two_mul_pos k
  have hW := Wallis.W_pos k
  have h4 : 8 * π * ((k : ℝ) / (k + 1 / 2)) * (Wallis.W k)⁻¹ =
      4 * k * (∫ x, hermiteFunction (2 * k) x) ^ 4 := by
    have h := wallisW_mul_integral_hermiteFunction_pow_four k
    field_simp
    linear_combination (-4 * (k : ℝ)) * h
  rw [Function.comp_apply, h4, mul_rpow (by positivity) (by positivity),
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast hpos.le (by norm_num)]

end TauCeti
