/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Dawson
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# Parabolic cylinder functions at half-integer parameters: Hermite and Dawson cases

At the parameters `a = -n - 1/2` and `a = n + 1/2`, `n : ℕ`, the parabolic cylinder functions
`U` and `V` are a Gaussian times a Hermite polynomial, and at `a = -1/2` the second function `V`
is a Gaussian times Dawson's integral (DLMF 12.7.1–12.7.4). With `He_n` the probabilists' Hermite
polynomial `Polynomial.hermite n`:

* `D_n(z) = U(-n - 1/2, z) = e^{-z²/4} He_n(z)`;
* `V(n + 1/2, z) = √(2/π) e^{z²/4} (-i)ⁿ He_n(iz)`;
* `V(-1/2, z) = (2/√π) e^{z²/4} F(z/√2)`, with `F = TauCeti.dawson`.

Consequently the Hermite function is a normalized `D_n` on the real line:
`TauCeti.hermiteFunction n x = D_n(√2 x) / √(n! √π)`.

The two Hermite cases are proved by induction on `n` from the three-term recurrences of `U` and
`V` and that of the Hermite polynomials. The Dawson case follows from the uniqueness of the
solution of Weber's equation with given value and derivative at the origin: `e^{z²/4} F(z/√2)` is
`u₂(-1/2, z)/√2`, with `u₂` the odd solution.

## Main results

* `TauCeti.parabolicCylinderD_natCast`: `D_n(z) = e^{-z²/4} He_n(z)` (DLMF 12.7.2).
* `TauCeti.parabolicCylinderU_neg_natCast_sub_one_half`: the same for `U(-n - 1/2, z)`.
* `TauCeti.parabolicCylinderV_natCast_add_one_half`:
  `V(n + 1/2, z) = √(2/π) e^{z²/4} (-i)ⁿ He_n(iz)` (DLMF 12.7.3).
* `TauCeti.parabolicCylinderOdd_neg_one_half`: `u₂(-1/2, z) = √2 e^{z²/4} F(z/√2)`.
* `TauCeti.parabolicCylinderV_neg_one_half`: `V(-1/2, z) = (2/√π) e^{z²/4} F(z/√2)`
  (DLMF 12.7.4).
* `TauCeti.parabolicCylinderD_natCast_ofReal`: `D_n` is real on the real line.
* `TauCeti.hermiteFunction_eq_parabolicCylinderD`: the Hermite function as a normalized
  `D_n(√2 x)`.

The Hermite and Dawson cases are adapted from `parabolicCylinderD_nat`,
`parabolicCylinderV_nat_add_half` and `parabolicCylinderV_neg_half` in
`DLMF/ParabolicCylinder/Basic/WeberEquation.lean` and `DLMF/ParabolicCylinder/Relations.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), with the proofs rewritten for
the Tau Ceti API, with AI assistance (Claude).

## References

* NIST *Digital Library of Mathematical Functions*, 12.7.1–12.7.4, <https://dlmf.nist.gov/12.7>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th edition, Cambridge
  University Press, 1927, §16.7, p. 350.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (10.2.9), p. 285.
-/

public section

open Complex Polynomial
open scoped Nat Real

namespace TauCeti

/-! ### The Hermite cases of `U` and `D` -/

/-- **DLMF 12.7.2**: `D_n(z) = e^{-z²/4} He_n(z)` for `n : ℕ`, with Mathlib's probabilists'
Hermite polynomials. -/
theorem parabolicCylinderD_natCast (n : ℕ) (z : ℂ) :
    parabolicCylinderD n z = exp (-z ^ 2 / 4) * aeval z (hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [parabolicCylinderD_def, Nat.cast_zero, show (-0 - 1 / 2 : ℂ) = -1 / 2 by norm_num,
      parabolicCylinderU_neg_one_half, hermite_zero, aeval_C, map_one, mul_one]
  | one =>
    rw [parabolicCylinderD_def, Nat.cast_one, show (-1 - 1 / 2 : ℂ) = -3 / 2 by norm_num,
      parabolicCylinderU_neg_three_halves, hermite_one, aeval_X, mul_comm]
  | more n h0 h1 =>
    have h := parabolicCylinderU_recurrence (-((n + 1 : ℕ) : ℂ) - 1 / 2) z
    rw [show -((n + 1 : ℕ) : ℂ) - 1 / 2 - 1 = -((n + 2 : ℕ) : ℂ) - 1 / 2 by push_cast; ring,
      show -((n + 1 : ℕ) : ℂ) - 1 / 2 + 1 = -(n : ℂ) - 1 / 2 by push_cast; ring] at h
    rw [parabolicCylinderD_def] at h0 h1 ⊢
    rw [aeval_hermite_add_two]
    push_cast at h h1 ⊢
    linear_combination -h + z * h1 - (n + 1) * h0

/-- **DLMF 12.7.2**: `U(-n - 1/2, z) = e^{-z²/4} He_n(z)` for `n : ℕ`. -/
theorem parabolicCylinderU_neg_natCast_sub_one_half (n : ℕ) (z : ℂ) :
    parabolicCylinderU (-n - 1 / 2) z = exp (-z ^ 2 / 4) * aeval z (hermite n) := by
  rw [← parabolicCylinderD_def, parabolicCylinderD_natCast]

/-! ### The Hermite cases of `V` -/

/-- **DLMF 12.7.3** at `n = 0`: `V(1/2, z) = √(2/π) e^{z²/4}`. -/
theorem parabolicCylinderV_one_half (z : ℂ) :
    parabolicCylinderV (1 / 2) z = √(2 / π) * exp (z ^ 2 / 4) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπ2 : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [parabolicCylinderV_def, show (1 / 2 : ℂ) / 2 + 1 / 4 = 1 / 2 by norm_num,
    show (3 / 4 : ℂ) - 1 / 2 / 2 = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 / 2 = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) - 1 / 2 / 2 = 0 by norm_num, Gamma_zero, inv_zero, Gamma_one_half_eq_sqrt,
    ofNat_cpow_one_half, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, parabolicCylinderEven_inv_two,
    Real.sqrt_div zero_le_two, ofReal_div]
  field_simp
  linear_combination (-(√2 : ℂ) * exp (z ^ 2 / 4)) * hπ2

/-- **DLMF 12.7.3** at `n = 1`: `V(3/2, z) = √(2/π) z e^{z²/4}`. -/
@[simp]
theorem parabolicCylinderV_three_halves (z : ℂ) :
    parabolicCylinderV (3 / 2) z = √(2 / π) * z * exp (z ^ 2 / 4) := by
  have h := deriv_parabolicCylinderV (1 / 2) z
  have hd : HasDerivAt (fun w : ℂ => (√(2 / π) : ℂ) * exp (w ^ 2 / 4))
      (√(2 / π) * (exp (z ^ 2 / 4) * (2 * z / 4))) z := by
    simpa using (((hasDerivAt_pow 2 z).div_const 4).cexp.const_mul ((√(2 / π) : ℝ) : ℂ))
  rw [funext parabolicCylinderV_one_half, hd.deriv, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
  linear_combination -h

/-- **DLMF 12.7.3**: `V(n + 1/2, z) = √(2/π) e^{z²/4} (-i)ⁿ He_n(iz)` for `n : ℕ`, with Mathlib's
probabilists' Hermite polynomials. -/
theorem parabolicCylinderV_natCast_add_one_half (n : ℕ) (z : ℂ) :
    parabolicCylinderV (n + 1 / 2) z =
      √(2 / π) * exp (z ^ 2 / 4) * (-I) ^ n * aeval (I * z) (hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, zero_add, parabolicCylinderV_one_half, hermite_zero, aeval_C, map_one,
      pow_zero, mul_one, mul_one]
  | one =>
    rw [Nat.cast_one, show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num, parabolicCylinderV_three_halves,
      hermite_one, aeval_X, pow_one]
    linear_combination ((√(2 / π) : ℂ) * z * exp (z ^ 2 / 4)) * I_sq
  | more n h0 h1 =>
    have h := parabolicCylinderV_recurrence (((n + 1 : ℕ) : ℂ) + 1 / 2) z
    rw [show ((n + 1 : ℕ) : ℂ) + 1 / 2 + 1 = ((n + 2 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) + 1 / 2 - 1 = (n : ℂ) + 1 / 2 by push_cast; ring] at h
    rw [aeval_hermite_add_two, pow_succ (-I) (n + 1), pow_succ (-I) n]
    rw [pow_succ (-I) n] at h1
    push_cast at h h1 ⊢
    linear_combination -h + z * h1 + (n + 1) * h0 +
      (√(2 / π) * exp (z ^ 2 / 4) * (-I) ^ n * (-(I * z * aeval (I * z) (hermite (n + 1))) +
        (n + 1) * aeval (I * z) (hermite n))) * I_sq

/-! ### The Dawson case -/

/-- The derivative of `w ↦ e^{w²/4} F(c w)` for `c² = 1/2`, with `F` Dawson's integral. -/
private theorem hasDerivAt_exp_mul_dawson {c : ℂ} (hc : c ^ 2 = 1 / 2) (z : ℂ) :
    HasDerivAt (fun w : ℂ => exp (w ^ 2 / 4) * dawson (c * w))
      (c * exp (z ^ 2 / 4) - z / 2 * (exp (z ^ 2 / 4) * dawson (c * z))) z := by
  have h1 : HasDerivAt (fun w : ℂ => exp (w ^ 2 / 4)) (exp (z ^ 2 / 4) * (2 * z / 4)) z := by
    simpa using ((hasDerivAt_pow 2 z).div_const 4).cexp
  have h2 : HasDerivAt (fun w : ℂ => dawson (c * w))
      ((1 - 2 * (c * z) * dawson (c * z)) * c) z := by
    have h := (hasDerivAt_dawson (c * z)).comp z ((hasDerivAt_id z).const_mul c)
    rw [mul_one] at h
    exact h
  refine (h1.mul h2).congr_deriv ?_
  linear_combination (-2 * exp (z ^ 2 / 4) * z * dawson (c * z)) * hc

/-- For `c² = 1/2`, the function `e^{z²/4} F(c z)` is `c` times the odd solution `u₂(-1/2, z)` of
Weber's equation: both solve the equation with value `0` and derivative `c` at the origin. -/
private theorem exp_mul_dawson_eq_mul_parabolicCylinderOdd {c : ℂ} (hc : c ^ 2 = 1 / 2) (z : ℂ) :
    exp (z ^ 2 / 4) * dawson (c * z) = c * parabolicCylinderOdd (-1 / 2) z := by
  have hg : Differentiable ℂ fun w : ℂ => exp (w ^ 2 / 4) * dawson (c * w) :=
    fun w => (hasDerivAt_exp_mul_dawson hc w).differentiableAt
  have hg' : deriv (fun w : ℂ => exp (w ^ 2 / 4) * dawson (c * w)) = fun w =>
      c * exp (w ^ 2 / 4) - w / 2 * (exp (w ^ 2 / 4) * dawson (c * w)) :=
    funext fun w => (hasDerivAt_exp_mul_dawson hc w).deriv
  have hode (w : ℂ) : deriv^[2] (fun w : ℂ => exp (w ^ 2 / 4) * dawson (c * w)) w =
      (w ^ 2 / 4 + -1 / 2) * (exp (w ^ 2 / 4) * dawson (c * w)) := by
    have h1 : HasDerivAt (fun w : ℂ => c * exp (w ^ 2 / 4)) (c * (exp (w ^ 2 / 4) * (2 * w / 4)))
        w := by
      simpa using (((hasDerivAt_pow 2 w).div_const 4).cexp.const_mul c)
    rw [Function.iterate_succ_apply', Function.iterate_one, hg']
    exact (h1.sub (((hasDerivAt_id w).div_const 2).mul
      (hasDerivAt_exp_mul_dawson hc w))).deriv.trans (by simp only [id]; ring)
  have h := congrFun (eq_parabolicCylinderEven_add_parabolicCylinderOdd hg hode) z
  rw [hg'] at h
  simpa using h

/-- At `a = -1/2` the odd solution of Weber's equation is a Gaussian times Dawson's integral:
`u₂(-1/2, z) = √2 e^{z²/4} F(z/√2)`. -/
theorem parabolicCylinderOdd_neg_one_half (z : ℂ) :
    parabolicCylinderOdd (-1 / 2) z = √2 * exp (z ^ 2 / 4) * dawson (z / √2) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have h22 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have h := exp_mul_dawson_eq_mul_parabolicCylinderOdd (c := (√2 : ℂ)⁻¹)
    (by rw [inv_pow, h22, one_div]) z
  rw [show z / (√2 : ℂ) = (√2 : ℂ)⁻¹ * z from div_eq_inv_mul _ _, mul_assoc, h,
    mul_inv_cancel_left₀ h2]

/-- **DLMF 12.7.4**: `V(-1/2, z) = (2/√π) e^{z²/4} F(z/√2)`, with `F` Dawson's integral. -/
theorem parabolicCylinderV_neg_one_half (z : ℂ) :
    parabolicCylinderV (-1 / 2) z = 2 / √π * exp (z ^ 2 / 4) * dawson (z / √2) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπ2 : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have h22 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [parabolicCylinderV_def, show (1 / 4 : ℂ) + -1 / 2 / 2 = 0 by norm_num, Gamma_zero, inv_zero,
    show (-1 / 2 : ℂ) / 2 + 3 / 4 = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) - -1 / 2 / 2 = 1 / 2 by norm_num,
    show (3 / 4 : ℂ) + -1 / 2 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq_sqrt,
    ofNat_cpow_one_half, parabolicCylinderOdd_neg_one_half, mul_zero, zero_mul, zero_add]
  field_simp
  linear_combination (π * dawson (z / √2)) * h22 - (2 * dawson (z / √2)) * hπ2

/-! ### The real line and the Hermite functions -/

/-- `D_n` is real on the real line: `D_n(x) = e^{-x²/4} He_n(x)` for real `x`. -/
theorem parabolicCylinderD_natCast_ofReal (n : ℕ) (x : ℝ) :
    parabolicCylinderD n x = ((Real.exp (-x ^ 2 / 4) * aeval x (hermite n) : ℝ) : ℂ) := by
  have h : aeval (x : ℂ) (hermite n) = ((aeval x (hermite n) : ℝ) : ℂ) :=
    aeval_algebraMap_apply ℂ x (hermite n)
  rw [parabolicCylinderD_natCast, h, ofReal_mul, ofReal_exp]
  push_cast
  rfl

/-- `D_n(x)` has no imaginary part for real `x`. -/
@[simp]
theorem parabolicCylinderD_natCast_ofReal_im (n : ℕ) (x : ℝ) :
    (parabolicCylinderD n x).im = 0 := by
  rw [parabolicCylinderD_natCast_ofReal, ofReal_im]

/-- The real part of `D_n(x)` for real `x` is `e^{-x²/4} He_n(x)`. -/
theorem parabolicCylinderD_natCast_ofReal_re (n : ℕ) (x : ℝ) :
    (parabolicCylinderD n x).re = Real.exp (-x ^ 2 / 4) * aeval x (hermite n) := by
  rw [parabolicCylinderD_natCast_ofReal, ofReal_re]

/-- The Hermite function is a normalized parabolic cylinder function:
`hermiteFunction n x = D_n(√2 x) / √(n! √π)` for real `x`; the value `D_n(√2 x)` is real
(`parabolicCylinderD_natCast_ofReal_im`). -/
theorem hermiteFunction_eq_parabolicCylinderD (n : ℕ) (x : ℝ) :
    hermiteFunction n x = (parabolicCylinderD n (√2 * x)).re / √(n ! * √π) := by
  rw [← ofReal_mul, parabolicCylinderD_natCast_ofReal_re, hermiteFunction_def, mul_pow,
    Real.sq_sqrt zero_le_two, mul_comm √2 x, mul_comm (Real.exp _),
    show -(2 * x ^ 2) / 4 = -(x ^ 2 / 2) by ring]

end TauCeti
