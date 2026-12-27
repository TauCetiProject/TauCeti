/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Normalization of the fractional Laplacian of a Riesz gas kernel. -/

public section
noncomputable section
open Real

namespace TauCeti

/-- The normalization for the fractional Laplacian of the gas kernel. -/
def gasKernelFractionalConstant (d : ℕ) (s : ℝ) : ℝ :=
  (2 * π) ^ ((d : ℝ) - s) * (π ^ (s - (d : ℝ) / 2) * Gamma (((d : ℝ) - s) / 2) /
    (2 * Gamma (s / 2 + 1)))

/-- Factored form separating the Fourier normalization from the Gamma ratio. -/
theorem gasKernelFractionalConstant_def (d : ℕ) (s : ℝ) :
    gasKernelFractionalConstant d s =
      (2 * π) ^ ((d : ℝ) - s) * (π ^ (s - (d : ℝ) / 2) * Gamma (((d : ℝ) - s) / 2) /
        (2 * Gamma (s / 2 + 1))) := (rfl)

/-- Positivity holds across the logarithmic transition. -/
theorem gasKernelFractionalConstant_pos {d : ℕ} {s : ℝ} (hs : -2 < s) (hd : s < d) :
    0 < gasKernelFractionalConstant d s :=
  mul_pos (by positivity) (div_pos
    (mul_pos (by positivity) (Gamma_pos_of_pos (by linarith)))
    (mul_pos two_pos (Gamma_pos_of_pos (by linarith))))

/-- Expanded power of π and removable-singularity normalization. -/
theorem gasKernelFractionalConstant_eq (d : ℕ) (s : ℝ) :
    gasKernelFractionalConstant d s =
      (2 : ℝ) ^ ((d : ℝ) - s) * π ^ ((d : ℝ) / 2) * Gamma (((d : ℝ) - s) / 2) /
        (2 * Gamma (s / 2 + 1)) := by
  rw [gasKernelFractionalConstant, mul_rpow two_pos.le pi_pos.le, ← mul_div_assoc, ← mul_assoc,
    mul_assoc ((2 : ℝ) ^ ((d : ℝ) - s)) _ (π ^ _), ← rpow_add pi_pos]
  ring_nf

/-- Away from zero the denominator is the usual `s Γ(s/2)`. -/
theorem gasKernelFractionalConstant_of_ne_zero (d : ℕ) {s : ℝ} (hs : s ≠ 0) :
    gasKernelFractionalConstant d s =
      (2 : ℝ) ^ ((d : ℝ) - s) * π ^ ((d : ℝ) / 2) * Gamma (((d : ℝ) - s) / 2) /
        (s * Gamma (s / 2)) := by
  rw [gasKernelFractionalConstant_eq, Gamma_add_one (div_ne_zero hs two_ne_zero)]
  ring_nf

/-- Normalization at the logarithmic exponent. -/
theorem gasKernelFractionalConstant_zero (d : ℕ) :
    gasKernelFractionalConstant d 0 =
      (2 : ℝ) ^ d * π ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) / 2 := by
  simp [gasKernelFractionalConstant_eq]

/-- The one-dimensional logarithmic case has constant π. -/
@[simp] theorem gasKernelFractionalConstant_one_zero :
    gasKernelFractionalConstant 1 0 = π := by
  rw [gasKernelFractionalConstant_zero]
  norm_num [Gamma_one_half_eq, ← sqrt_eq_rpow]
  nlinarith [sq_sqrt pi_pos.le]

end TauCeti
