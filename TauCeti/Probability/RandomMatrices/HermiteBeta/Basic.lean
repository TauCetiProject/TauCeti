/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian beta normalization constant

This file defines the explicit Gaussian beta normalization constant and proves positivity and
low-dimensional evaluations. It does not prove the corresponding integral identity.

## Main results

* `TauCeti.Probability.gaussianBetaNormConst`: the explicit normalization constant.
* `TauCeti.Probability.gaussianBetaNormConst_one`,
  `TauCeti.Probability.gaussianBetaNormConst_two_two`, and
  `TauCeti.Probability.gaussianBetaNormConst_two_one`: low-dimensional evaluations.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press, 2010, section 4.7.
-/

public section

noncomputable section

namespace TauCeti

namespace Probability

/-! ### Normalization constant -/

/-- The Mehta–Selberg normalization constant for the `n`-particle Gaussian beta ensemble with Dyson
index `β` and quadratic confinement `c`:
`c ^ (-(n / 2 + β * n * (n - 1) / 4)) * (2 * π) ^ (n / 2) *
  ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + j * β / 2) / Real.Gamma (1 + β / 2))`. -/
def gaussianBetaNormConst (β c : ℝ) (n : ℕ) : ℝ :=
  c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
    ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2))

/-- Explicit formula for `gaussianBetaNormConst`. -/
theorem gaussianBetaNormConst_def (β c : ℝ) (n : ℕ) :
    gaussianBetaNormConst β c n =
      c ^ (-((n : ℝ) / 2 + β * n * ((n : ℝ) - 1) / 4)) * (2 * Real.pi) ^ ((n : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 n, (Real.Gamma (1 + (j : ℝ) * β / 2) / Real.Gamma (1 + β / 2)) := by
  rfl

/-- The Mehta–Selberg normalization constant is strictly positive for `β > 0` and `c > 0`. -/
theorem gaussianBetaNormConst_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (n : ℕ) :
    0 < gaussianBetaNormConst β c n := by
  unfold gaussianBetaNormConst
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (by positivity) _))
    (Finset.prod_pos fun j _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)))

/-- At `n = 0`, the Mehta–Selberg normalization constant is `1`. -/
@[simp]
theorem gaussianBetaNormConst_zero (β c : ℝ) : gaussianBetaNormConst β c 0 = 1 := by
  simp [gaussianBetaNormConst]

/-- At `n = 1`, the Mehta–Selberg constant is `√(2 * π / c)`, matching `N(0, c⁻¹)`. -/
theorem gaussianBetaNormConst_one {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    gaussianBetaNormConst β c 1 = Real.sqrt (2 * Real.pi / c) := by
  have hG : Real.Gamma (1 + β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold gaussianBetaNormConst
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, Finset.Icc_self,
    Finset.prod_singleton, one_mul, div_self hG, mul_one]
  rw [Real.rpow_neg hc.le, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hc.le, one_div]
  ring

/-- Concrete GUE check (`n = 2, β = 2, c = 2`): `Z_{2, 2, 2} = π`. -/
theorem gaussianBetaNormConst_two_two : gaussianBetaNormConst 2 2 2 = Real.pi := by
  unfold gaussianBetaNormConst
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  have hG2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
    have : (1 : ℝ) + 2 / 2 = (1 : ℕ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; simp
  have hG3 : Real.Gamma (1 + 2 * (2 : ℝ) / 2) = 2 := by
    have : (1 : ℝ) + 2 * 2 / 2 = (2 : ℕ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num
  have hpow : (2 : ℝ) ^ (-((2 : ℝ) / 2 + 2 * 2 * (2 - 1) / 4)) = (4 : ℝ)⁻¹ := by
    have hexp : -((2 : ℝ) / 2 + 2 * 2 * (2 - 1) / 4) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast]; norm_num
  have hpi : (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi := by norm_num
  push_cast
  rw [hpow, hpi, one_mul, hG2, hG3]
  ring

/-- Concrete GOE check (`n = 2, β = 1, c = 1`): `Z_{2, 1, 1} = 4 * √π`. -/
theorem gaussianBetaNormConst_two_one : gaussianBetaNormConst 1 1 2 = 4 * Real.sqrt Real.pi := by
  unfold gaussianBetaNormConst
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  have hG32 : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG2 : Real.Gamma (1 + 2 * (1 : ℝ) / 2) = 1 := by
    have : (1 : ℝ) + 2 * 1 / 2 = (1 : ℕ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; simp
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  rw [Real.one_rpow, one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, one_mul,
    hG32, hG2]
  field_simp [hsqrt_ne]
  nlinarith [hsq]


end Probability

end TauCeti
