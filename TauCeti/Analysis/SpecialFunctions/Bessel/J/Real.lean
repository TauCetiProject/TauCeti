/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Bessel function of the first kind at real order and argument

`Real.besselJ ν x` is the real part of `Complex.besselJ ν x`, for real `ν` and `x`. For `x ≥ 0`
the complex value is real, so this is `J_ν(x)` itself (`Real.ofReal_besselJ`). At every real `x` it
is `(x / 2) ^ ν` times a real power series in `x²`, with the real power `Real.rpow`
(`Real.besselJ_eq_rpow_mul`); for `x < 0` and non-integral `ν` this is only the real part of the
principal value of `J_ν(x)`, but it satisfies the same recurrences and the same equation.

The file gives the real-variable facts about `J_ν`: the value at `0`, the derivative, the
recurrence in the order, Bessel's equation, the reflection of integer orders, and the elementary
form of `J_{1/2}`. It follows the development of `Real.besselI` in
`TauCeti.Analysis.SpecialFunctions.Bessel.I`.

## Main declarations

* `Real.besselJ`, with `Real.besselJ_def`, `Real.besselJ_eq_rpow_mul` and `Real.ofReal_besselJ`.
* `Real.besselJ_eq_zero_iff`: for `x ≥ 0`, `J_ν(x)` vanishes as a real number if and only if it does
  as a complex number.
* `Real.besselJ_zero`, `Real.besselJ_neg_intCast`, `Real.besselJ_one_half`: the value at `0`, the
  orders `-n` (DLMF 10.4.1) and the order `1/2` (DLMF 10.16.1).
* `Real.besselJ_sub_one_add_besselJ_add_one`: the three-term recurrence (DLMF 10.6.1).
* `Real.hasDerivAt_besselJ`, `Real.deriv_besselJ`: the derivative (DLMF 10.6.2).
* `Real.hasDerivAt_deriv_besselJ`, `Real.besselJ_ode`: the second derivative and Bessel's equation
  (DLMF 10.2.1).
-/

public section

noncomputable section

open Filter

namespace Real

/-- `J_ν(x)` for real `ν`, `x`: the real part of the complex value. -/
@[pp_nodot]
def besselJ (ν x : ℝ) : ℝ := (Complex.besselJ ν x).re

/-- Unfolds `Real.besselJ` to the real part of `Complex.besselJ`. -/
theorem besselJ_def (ν x : ℝ) : besselJ ν x = (Complex.besselJ ν x).re :=
  (rfl)

/-- `J_ν(x) = (x / 2) ^ ν * ₀F₁(; ν + 1; -(x / 2) ^ 2)`, with the real power `Real.rpow`, the
regularized hypergeometric function `₀F₁` and its (real) value at a real argument. -/
theorem besselJ_eq_rpow_mul (ν x : ℝ) :
    besselJ ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re := by
  have hF := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-(x / 2) ^ 2)
  rw [besselJ_def, Complex.besselJ_def, rpow_def]
  push_cast at hF ⊢
  rw [Complex.mul_re, hF, mul_zero, sub_zero]

/-- For `x ≥ 0` the complex value `J_ν(x)` is real, and `Real.besselJ ν x` is that value. -/
@[simp, norm_cast]
theorem ofReal_besselJ (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (besselJ ν x : ℂ) = Complex.besselJ ν x := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [← Complex.besselJ_ofReal_conj ν (by simp [Complex.arg_ofReal_of_nonneg hx, pi_ne_zero.symm]),
    Complex.conj_ofReal]

/-- For `x ≥ 0`, `J_ν(x)` vanishes as a real number if and only if it does as a complex
number. -/
theorem besselJ_eq_zero_iff (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselJ ν x = 0 ↔ Complex.besselJ ν x = 0 := by
  rw [← ofReal_besselJ ν hx, Complex.ofReal_eq_zero]

/-- `J_ν(0)` is `1` for `ν = 0` and `0` otherwise. -/
@[simp]
theorem besselJ_zero (ν : ℝ) : besselJ ν 0 = if ν = 0 then 1 else 0 := by
  rw [besselJ_def, Complex.ofReal_zero, Complex.besselJ_zero]
  split_ifs <;> simp_all

/-- `J_{-n}(x) = (-1)ⁿ J_n(x)` for an integer `n` (DLMF 10.4.1). -/
theorem besselJ_neg_intCast (n : ℤ) (x : ℝ) : besselJ (-n) x = (-1) ^ n * besselJ n x := by
  have h : ((-1 : ℂ)) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [besselJ_def, besselJ_def, Complex.ofReal_neg, Complex.ofReal_intCast,
    Complex.besselJ_neg_int, h, Complex.re_ofReal_mul]

/-- `J_{1/2}(x) = √(2 / (π x)) sin x` (DLMF 10.16.1). For `x ≤ 0` both sides are `0`. -/
theorem besselJ_one_half (x : ℝ) : besselJ (1 / 2) x = √(2 / (π * x)) * sin x := by
  rcases le_total x 0 with hx | hx
  · rw [besselJ_eq_rpow_mul, ← sqrt_eq_rpow, sqrt_eq_zero_of_nonpos (by linarith),
      sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos two_pos.le
        (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hx)), zero_mul, zero_mul]
  · apply Complex.ofReal_injective
    rw [ofReal_besselJ _ hx]
    have h := Complex.besselJ_one_half (z := x)
      (by simp [Complex.arg_ofReal_of_nonneg hx, pi_ne_zero.symm])
    rw [sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast
    exact h

/-- The recurrence `J_{ν−1}(x) + J_{ν+1}(x) = (2ν / x) J_ν(x)` for `x ≠ 0` (DLMF 10.6.1). -/
theorem besselJ_sub_one_add_besselJ_add_one (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    besselJ (ν - 1) x + besselJ (ν + 1) x = 2 * ν / x * besselJ ν x := by
  have h := congrArg Complex.re
    (Complex.besselJ_sub_one_add_besselJ_add_one ν (Complex.ofReal_ne_zero.2 hx))
  have hc : 2 * (ν : ℂ) / x = ((2 * ν / x : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.add_re] at h
  rw [besselJ_def, besselJ_def, besselJ_def]
  push_cast
  exact h

/-- The derivative `J_ν′(x) = (ν / x) J_ν(x) − J_{ν+1}(x)` for `x ≠ 0` (DLMF 10.6.2). -/
theorem hasDerivAt_besselJ (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselJ ν) (ν / x * besselJ ν x - besselJ (ν + 1) x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hpow := ((hasDerivAt_id' x).div_const 2).rpow_const (p := ν) (Or.inl hx2)
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    (-(x / 2) ^ 2)).comp x (((hasDerivAt_id' x).div_const 2).fun_pow 2).fun_neg
  refine ((hpow.mul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Function.comp_apply, besselJ_eq_rpow_mul]
  rw [besselJ_eq_rpow_mul, besselJ_eq_rpow_mul, rpow_sub_one hx2, rpow_add_one hx2]
  simp only [Function.comp_apply]
  push_cast
  field_simp
  ring

/-- `J_ν′(x) = (ν / x) J_ν(x) − J_{ν+1}(x)` for `x ≠ 0`, as a value of `deriv`. -/
theorem deriv_besselJ (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (besselJ ν) x = ν / x * besselJ ν x - besselJ (ν + 1) x :=
  (hasDerivAt_besselJ ν hx).deriv

/-- The second derivative `J_ν′′(x) = (ν² / x² − 1) J_ν(x) − J_ν′(x) / x` for `x ≠ 0`. -/
theorem hasDerivAt_deriv_besselJ (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (besselJ ν))
      ((ν ^ 2 / x ^ 2 - 1) * besselJ ν x - deriv (besselJ ν) x / x) x := by
  have h := (((hasDerivAt_const x ν).fun_div (hasDerivAt_id' x) hx).fun_mul
    (hasDerivAt_besselJ ν hx)).fun_sub (hasDerivAt_besselJ (ν + 1) hx)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hx] with y hy using deriv_besselJ ν hy
  · have hrec := besselJ_sub_one_add_besselJ_add_one (ν + 1) hx
    rw [add_sub_cancel_right] at hrec
    rw [deriv_besselJ ν hx, eq_sub_of_add_eq' hrec]
    field_simp
    ring

/-- Bessel's equation `x² J_ν′′(x) + x J_ν′(x) + (x² − ν²) J_ν(x) = 0` (DLMF 10.2.1). At `x = 0` it
reduces to `ν² J_ν(0) = 0`. -/
theorem besselJ_ode (ν x : ℝ) :
    x ^ 2 * deriv (deriv (besselJ ν)) x + x * deriv (besselJ ν) x +
      (x ^ 2 - ν ^ 2) * besselJ ν x = 0 := by
  obtain rfl | hx := eq_or_ne x 0
  · by_cases hν : ν = 0 <;> simp [hν]
  rw [(hasDerivAt_deriv_besselJ ν hx).deriv]
  field_simp
  ring

end Real
