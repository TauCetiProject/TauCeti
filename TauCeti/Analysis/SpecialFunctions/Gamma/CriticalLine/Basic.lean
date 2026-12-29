/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma on the critical line

The reflection formula gives the exact norm of the Gamma function on `re z = 1 / 2`
(`Complex.norm_Gamma_sq_of_re_eq_one_half`), in normalized reciprocal form
`√(2π) / |Γ(1/2 + a i)| = √(e^{πa} + e^{-πa})`
(`Complex.sqrt_two_mul_pi_div_norm_Gamma_one_half_add_mul_I`), and hence an exponential bound
valid at every height, including zero.

Adapted from [PNTCriticalLine], the critical-line norm and decay proofs in the
PrimeNumberTheoremAnd project by Robby Sneiderman.

The normalized reciprocal form is derived here from the squared norm for the scalar calculation
inspired by B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/ParabolicCylinder/Weber/Solutions.lean` (`connection_scalar_identities`).

## References

* [PNTCriticalLine](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/8111fab50b1fd6ea52c5e885e9c36571b4374a79/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Gamma/CriticalLineDecay.lean)
-/

public section

namespace Complex

/-- The exact squared norm of the Gamma function on the line `re z = 1 / 2`. -/
theorem norm_Gamma_sq_of_re_eq_one_half {z : ℂ} (hz : z.re = 1 / 2) :
    ‖Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi * z.im) := by
  have hconj : starRingEnd ℂ z = 1 - z := by
    apply Complex.ext <;> simp [hz]; ring
  have harg : (Real.pi : ℂ) * z = Real.pi / 2 + (Real.pi * z.im : ℝ) * I := by
    apply Complex.ext <;> simp [hz]; ring
  have hsin : sin (Real.pi * z) = (Real.cosh (Real.pi * z.im) : ℂ) := by
    rw [harg]
    simp [sin_add, cos_mul_I, ofReal_cosh]
  have h := Gamma_mul_Gamma_one_sub z
  rw [← hconj, Gamma_conj, mul_conj, normSq_eq_norm_sq, hsin] at h
  exact ofReal_injective (by simpa only [ofReal_div] using h)

/-- The reciprocal norm of the Gamma function on the line `re z = 1 / 2`, normalized by
`√(2π)`: `√(2π) / |Γ(1/2 + a i)| = √(e^{πa} + e^{-πa})` for real `a`. -/
theorem sqrt_two_mul_pi_div_norm_Gamma_one_half_add_mul_I (a : ℝ) :
    Real.sqrt (2 * Real.pi) / ‖Gamma (1 / 2 + a * I)‖ =
      Real.sqrt (Real.exp (Real.pi * a) + Real.exp (-(Real.pi * a))) := by
  have hG := norm_Gamma_sq_of_re_eq_one_half (z := 1 / 2 + a * I) (by simp)
  have hn : 0 < ‖Gamma (1 / 2 + a * I)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have := (Real.cosh_pos (Real.pi * a)).ne'
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
    Real.sq_sqrt (by positivity), hG]
  simp only [add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero, zero_add]
  field_simp
  rw [Real.cosh_eq]
  ring

/-- A sharp exponential decay bound for the Gamma function on `re z = 1 / 2`,
valid at every height. -/
theorem norm_Gamma_le_exp_of_re_eq_one_half {z : ℂ} (hz : z.re = 1 / 2) :
    ‖Gamma z‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |z.im| / 2)) := by
  have hcosh : Real.exp (Real.pi * |z.im|) / 2 ≤ Real.cosh (Real.pi * z.im) := by
    rw [Real.cosh_eq]
    have h := Real.exp_abs_le (Real.pi * z.im)
    rw [abs_mul, abs_of_pos Real.pi_pos] at h
    linarith
  have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |z.im| / 2))) ^ 2 =
      2 * Real.pi / Real.exp (Real.pi * |z.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add,
      show -(Real.pi * |z.im| / 2) + -(Real.pi * |z.im| / 2) =
        -(Real.pi * |z.im|) by ring, Real.exp_neg]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_Gamma_sq_of_re_eq_one_half hz, hsq]
  calc
    Real.pi / Real.cosh (Real.pi * z.im) ≤
        Real.pi / (Real.exp (Real.pi * |z.im|) / 2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh
    _ = 2 * Real.pi / Real.exp (Real.pi * |z.im|) := by ring

end Complex
