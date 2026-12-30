/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Fourier

/-!
# Fractional Laplacian normalization of the Riesz gas kernel

For `-2 < s < d` in positive dimension, the intended distributional identity on `ℝ^d` is
`(-Δ)^((d-s)/2) g_s = κ_{d,s} δ₀`, where `(-Δ)^σ` has Fourier multiplier `|2πξ|^(2σ)`.
Here `g_s(x) = ‖x‖^(-s)/s` for `s ≠ 0` and `g₀(x) = -log ‖x‖` away from the origin.

This file defines `κ_{d,s}` and proves its closed forms and positivity.
For `s ≠ 0`, it equals `(2π)^(d-s) rieszPotentialConst d s / s`. The factor `1/s` comes
from the gas kernel. In the defining formula we replace `s Γ(s/2)` by `2 Γ(1 + s/2)`
to keep the denominator regular at the logarithmic exponent `s = 0`.

For the form of the identity in the range `d - 2 < s < d`, see S. Serfaty,
*Lectures on Coulomb and Riesz gases*, arXiv:2407.21194, (1.1.12).
-/

public section
noncomputable section
open Real

namespace TauCeti

/-- The coefficient `κ_{d,s}` of the Dirac mass in `(-Δ)^((d-s)/2) g_s = κ_{d,s} δ₀` on
`ℝ^d` for dimension `d ≥ 1` and `-2 < s < d`. Here `(-Δ)^σ` has multiplier `|2πξ|^(2σ)`.
This coefficient generally differs from the extension constant `gasKernelExtensionConstant`. -/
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

/-- For nonzero exponents the gas kernel normalization is Landkof's constant times
the Fourier multiplier factor and the coefficient `1/s` of the gas kernel. -/
theorem gasKernelFractionalConstant_of_ne_zero (d : ℕ) {s : ℝ} (hs : s ≠ 0) :
    gasKernelFractionalConstant d s =
      (2 * π) ^ ((d : ℝ) - s) * rieszPotentialConst d s / s := by
  rw [gasKernelFractionalConstant_def, rieszPotentialConst_def,
    Gamma_add_one (div_ne_zero hs two_ne_zero)]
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
