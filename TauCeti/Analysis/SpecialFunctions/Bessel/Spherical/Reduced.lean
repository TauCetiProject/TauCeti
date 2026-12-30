/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Reduced spherical Bessel functions

Removing the leading power from the spherical Bessel function of the first kind gives
the entire function `R_n(z) = z^{-n} j_n(z)`, extended across the origin.
Multiplying by `(2n + 1)‼` gives `TauCeti.besselJNormalized` of order `n + 1/2`.
We prove a derivative formula, a three-term recurrence and a factorial bound for `R_n`.
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti

/-- The entire extension of `R_n(z) = z^{-n} j_n(z)` from `z ≠ 0`. -/
def sphericalBesselJReduced (n : ℕ) (z : ℂ) : ℂ :=
  √π / 2 ^ (n + 1) * regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-4⁻¹ * z ^ 2)

/-- The regularized hypergeometric formula for the reduced spherical Bessel function. -/
theorem sphericalBesselJReduced_def (n : ℕ) (z : ℂ) :
    sphericalBesselJReduced n z =
      √π / 2 ^ (n + 1) * regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-4⁻¹ * z ^ 2) := (rfl)

/-- Factor the leading power out of the spherical Bessel function, including at zero. -/
theorem sphericalBesselJ_eq_pow_mul_sphericalBesselJReduced (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = z ^ n * sphericalBesselJReduced n z := by
  rw [sphericalBesselJ_def, sphericalBesselJReduced_def, show -4⁻¹ * z ^ 2 = -(z / 2) ^ 2 by ring,
    div_pow z 2 n, pow_succ (2 : ℂ) n]
  ring

/-- `R_n' = -z R_{n+1}`. -/
theorem hasDerivAt_sphericalBesselJReduced (n : ℕ) (z : ℂ) :
    HasDerivAt (sphericalBesselJReduced n) (-z * sphericalBesselJReduced (n + 1) z) z := by
  refine ((hasDerivAt_regularizedHGFun_zero_singleton_mul_sq ((n : ℂ) + 3 / 2) (-4⁻¹) z).const_mul
    (√π / 2 ^ (n + 1) : ℂ)).congr_deriv ?_
  rw [sphericalBesselJReduced_def,
    show ((n + 1 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 1 by push_cast; ring]
  ring

/-- `R_n + z² R_{n+2} = (2n + 3) R_{n+1}`. -/
theorem sphericalBesselJReduced_add_sq_mul (n : ℕ) (z : ℂ) :
    sphericalBesselJReduced n z + z ^ 2 * sphericalBesselJReduced (n + 2) z =
      (2 * n + 3) * sphericalBesselJReduced (n + 1) z := by
  simp only [sphericalBesselJReduced_def]
  rw [regularizedHGFun_zero_singleton_eq_mul_add_mul ((n : ℂ) + 3 / 2),
    show ((n + 1 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 1 by push_cast; ring,
    show ((n + 2 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 2 by push_cast; ring]
  ring

/-- `(2n + 1)‼ R_n` is the normalized Bessel function of order `n + 1/2`. -/
theorem doubleFactorial_mul_sphericalBesselJReduced (n : ℕ) (z : ℂ) :
    ((2 * n + 1 : ℕ)‼ : ℂ) * sphericalBesselJReduced n z =
      besselJNormalized ((n : ℂ) + 1 / 2) z := by
  rw [besselJNormalized_def, show (n : ℂ) + 1 / 2 + 1 = n + 3 / 2 by ring,
    show -(z / 2) ^ 2 = -4⁻¹ * z ^ 2 by ring]
  have h := Gamma_natCast_add_one_add_half n
  rw [show (n : ℂ) + 1 + 1 / 2 = n + 3 / 2 by ring] at h
  rw [h, sphericalBesselJReduced_def]
  ring

/-- The value at the origin is the reciprocal of the odd double factorial. -/
@[simp]
theorem sphericalBesselJReduced_zero_right (n : ℕ) :
    sphericalBesselJReduced n 0 = ((2 * n + 1 : ℕ)‼ : ℂ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [doubleFactorial_mul_sphericalBesselJReduced, besselJNormalized_zero_right]
  exact Gamma_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re, div_ofNat_re, one_re]
    positivity)

/-- `|R_n(z)| ≤ e^{|z|²/4} / n!`. -/
theorem norm_sphericalBesselJReduced_le (n : ℕ) (z : ℂ) :
    ‖sphericalBesselJReduced n z‖ ≤ Real.exp (‖z‖ ^ 2 / 4) / n ! := by
  have h := norm_Gamma_mul_regularizedHGFun_zero_singleton_le (s := (n : ℂ) + 1 / 2 + 1)
    (by simp only [add_re, natCast_re, div_ofNat_re, one_re, le_add_iff_nonneg_left]
        positivity) (-(z / 2) ^ 2)
  rw [← besselJNormalized_def, ← doubleFactorial_mul_sphericalBesselJReduced] at h
  norm_num [div_pow] at h
  have hn : (n ! : ℝ) ≤ (2 * n + 1 : ℕ)‼ := by
    have h₁ := Nat.factorial_le_doubleFactorial_two_mul_sub_one (n + 1)
    exact_mod_cast (Nat.factorial_le n.le_succ).trans h₁
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans h

end TauCeti
