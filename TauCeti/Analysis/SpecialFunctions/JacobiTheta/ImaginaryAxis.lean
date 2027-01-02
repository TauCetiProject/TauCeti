/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Mellin
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Theta constants and moduli on the imaginary axis

For `τ = it` with `t > 0` the theta constants `θ₂(0|it)`, `θ₃(0|it)` and `θ₄(0|it)` are real and
positive (`θ₃(0|it) ≥ 1`), so the modulus `k = θ₂²(0|it)/θ₃²(0|it)` and the complementary modulus
`k′ = θ₄²(0|it)/θ₃²(0|it)` are real numbers in `(0, 1)` with `k² + k′² = 1`. Inversion `τ ↦ -1/τ`
maps `it` to `i/t` and interchanges `k` and `k′`.

## Main results

* `Real.conj_jacobiThetaTwo_zero_I_mul`, `Real.conj_jacobiThetaThree_zero_I_mul`,
  `Real.conj_jacobiThetaFour_zero_I_mul`, `Real.conj_thetaModulus_I_mul`,
  `Real.conj_thetaComplModulus_I_mul`: the theta constants and the moduli are real on the
  imaginary axis; `Real.ofReal_re_jacobiThetaTwo_zero_I_mul`,
  `Real.ofReal_re_jacobiThetaThree_zero_I_mul`, `Real.ofReal_re_jacobiThetaFour_zero_I_mul`,
  `Real.ofReal_re_thetaModulus_I_mul`, `Real.ofReal_re_thetaComplModulus_I_mul`: the same in the
  form `((f (it)).re : ℂ) = f (it)`.
* `TauCeti.hasSum_int_jacobiThetaFour_zero_I_mul_re`: the series of `θ₄(0|it)` over the integers,
  with real terms, for `t > 0`.
* `TauCeti.jacobiThetaTwo_zero_I_mul_re_pos`, `TauCeti.one_le_jacobiThetaThree_zero_I_mul_re`,
  `TauCeti.jacobiThetaFour_zero_I_mul_re_pos`: `0 < θ₂(0|it)`, `1 ≤ θ₃(0|it)` and
  `0 < θ₄(0|it)` for `t > 0`.
* `Real.thetaModulus_I_mul_inv`, `Real.thetaComplModulus_I_mul_inv`: `k(i/t) = k′(it)` and
  `k′(i/t) = k(it)`; `Real.jacobiThetaThree_zero_I_mul_inv_sq`: `θ₃²(0|i/t) = t θ₃²(0|it)`.
* `TauCeti.thetaModulus_I_mul_re_pos`, `Real.thetaModulus_I_mul_re_lt_one`,
  `TauCeti.thetaComplModulus_I_mul_re_pos`, `Real.thetaComplModulus_I_mul_re_lt_one`,
  `TauCeti.thetaComplModulus_I_mul_re_eq_sqrt`: `k, k′ ∈ (0, 1)` and `k′ = √(1 - k²)` for `t > 0`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §21.61 (Example 3, p. 479), §21.7 (pp. 480–481) and §21.8 (p. 486).
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.2.3), p. 27.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Realness and positivity of the theta constants -/

/-- `θ₂(0|it)` is real for real `t`. -/
@[simp] theorem _root_.Real.conj_jacobiThetaTwo_zero_I_mul (t : ℝ) :
    conj (jacobiThetaTwo 0 (I * t)) = jacobiThetaTwo 0 (I * t) := by
  rw [← jacobiThetaTwo_conj]
  simp

/-- `θ₃(0|it)` is real for real `t`. -/
@[simp] theorem _root_.Real.conj_jacobiThetaThree_zero_I_mul (t : ℝ) :
    conj (jacobiThetaThree 0 (I * t)) = jacobiThetaThree 0 (I * t) := by
  rw [← jacobiThetaThree_conj]
  simp

/-- `θ₄(0|it)` is real for real `t`. -/
@[simp] theorem _root_.Real.conj_jacobiThetaFour_zero_I_mul (t : ℝ) :
    conj (jacobiThetaFour 0 (I * t)) = jacobiThetaFour 0 (I * t) := by
  rw [← jacobiThetaFour_conj]
  simp

/-- `θ₂(0|it)` is the complex number of its real part, for real `t`. -/
@[simp] theorem _root_.Real.ofReal_re_jacobiThetaTwo_zero_I_mul (t : ℝ) :
    ((jacobiThetaTwo 0 (I * t)).re : ℂ) = jacobiThetaTwo 0 (I * t) :=
  conj_eq_iff_re.1 (Real.conj_jacobiThetaTwo_zero_I_mul t)

/-- `θ₃(0|it)` is the complex number of its real part, for real `t`. -/
@[simp] theorem _root_.Real.ofReal_re_jacobiThetaThree_zero_I_mul (t : ℝ) :
    ((jacobiThetaThree 0 (I * t)).re : ℂ) = jacobiThetaThree 0 (I * t) :=
  conj_eq_iff_re.1 (Real.conj_jacobiThetaThree_zero_I_mul t)

/-- `θ₄(0|it)` is the complex number of its real part, for real `t`. -/
@[simp] theorem _root_.Real.ofReal_re_jacobiThetaFour_zero_I_mul (t : ℝ) :
    ((jacobiThetaFour 0 (I * t)).re : ℂ) = jacobiThetaFour 0 (I * t) :=
  conj_eq_iff_re.1 (Real.conj_jacobiThetaFour_zero_I_mul t)

/-- The real series `θ₄(0|it) = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π t n²}` for `t > 0`. -/
theorem hasSum_int_jacobiThetaFour_zero_I_mul_re {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n * Real.exp (-(π * t * n ^ 2)))
      (jacobiThetaFour 0 (I * t)).re := by
  have h := hasSum_int_jacobiThetaFour 0 (τ := I * t) (by simpa using ht)
  rw [← Real.ofReal_re_jacobiThetaFour_zero_I_mul] at h
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n ↦ ?_
  push_cast
  rw [mul_zero, Complex.exp_zero, mul_one]
  congr 2
  linear_combination (-(π : ℂ) * t * n ^ 2) * I_sq

/-- `0 < θ₂(0|it)` for `t > 0`: every term of `θ₂(0|it) = ∑_{n ∈ ℤ} e^{-π(n+½)²t}` is positive. -/
theorem jacobiThetaTwo_zero_I_mul_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (jacobiThetaTwo 0 (I * t)).re := by
  rw [jacobiThetaTwo_zero_I_mul_ofReal, ofReal_re]
  have h := HurwitzZeta.hasSum_int_evenKernel (1 / 2) ht
  exact h.tsum_eq ▸ h.summable.tsum_pos (fun n ↦ by positivity) 0 (by positivity)

/-- `1 ≤ θ₃(0|it)` for `t > 0`: every term of `θ₃(0|it) = 1 + 2 ∑_{n≥1} e^{-πn²t}` is
positive. -/
theorem one_le_jacobiThetaThree_zero_I_mul_re {t : ℝ} (ht : 0 < t) :
    1 ≤ (jacobiThetaThree 0 (I * t)).re := by
  have h := (HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht).nonneg fun n ↦ by
    simp only [mul_zero, zero_mul, Real.cos_zero]
    positivity
  rw [jacobiThetaThree_def, zero_div, ← ofReal_zero, ← HurwitzZeta.cosKernel_def, ofReal_re]
  exact sub_nonneg.mp h

open scoped ComplexOrder in
/-- `0 < θ₄(0|it)` for `t > 0`, by positivity of the shifted theta function. -/
theorem jacobiThetaFour_zero_I_mul_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (jacobiThetaFour 0 (I * t)).re := by
  rw [← jacobiThetaThree_add_one, jacobiThetaThree_zero, add_comm (I * t) 1]
  exact (Complex.pos_iff.mp (jacobiTheta_one_add_I_mul_pos ht)).1

/-! ### The moduli on the imaginary axis -/

/-- `k′(it)` is real for real `t`. -/
@[simp] theorem _root_.Real.conj_thetaComplModulus_I_mul (t : ℝ) :
    conj (thetaComplModulus (I * t)) = thetaComplModulus (I * t) := by
  simp only [thetaComplModulus_def, map_div₀, map_pow, Real.conj_jacobiThetaFour_zero_I_mul,
    Real.conj_jacobiThetaThree_zero_I_mul]

/-- `k′(it)` is the complex number of its real part, for real `t`. -/
@[simp] theorem _root_.Real.ofReal_re_thetaComplModulus_I_mul (t : ℝ) :
    ((thetaComplModulus (I * t)).re : ℂ) = thetaComplModulus (I * t) :=
  conj_eq_iff_re.1 (Real.conj_thetaComplModulus_I_mul t)

/-- Inversion on the imaginary axis: `k(i/t) = k′(it)`, for every real `t`. -/
theorem _root_.Real.thetaModulus_I_mul_inv (t : ℝ) :
    thetaModulus (I * ↑t⁻¹) = thetaComplModulus (I * t) := by
  rw [← Real.neg_one_div_I_mul, thetaModulus_neg_inv]

/-- Inversion on the imaginary axis: `k′(i/t) = k(it)`, for every real `t`. -/
theorem _root_.Real.thetaComplModulus_I_mul_inv (t : ℝ) :
    thetaComplModulus (I * ↑t⁻¹) = thetaModulus (I * t) := by
  rw [← Real.thetaModulus_I_mul_inv, inv_inv]

/-- `k(it)` is real for real `t`. -/
@[simp] theorem _root_.Real.conj_thetaModulus_I_mul (t : ℝ) :
    conj (thetaModulus (I * t)) = thetaModulus (I * t) := by
  rw [← Real.thetaComplModulus_I_mul_inv, Real.conj_thetaComplModulus_I_mul]

/-- `k(it)` is the complex number of its real part, for real `t`. -/
@[simp] theorem _root_.Real.ofReal_re_thetaModulus_I_mul (t : ℝ) :
    ((thetaModulus (I * t)).re : ℂ) = thetaModulus (I * t) :=
  conj_eq_iff_re.1 (Real.conj_thetaModulus_I_mul t)

/-- Inversion of `θ₃` on the imaginary axis: `θ₃²(0|i/t) = t θ₃²(0|it)`, for every real `t`. -/
theorem _root_.Real.jacobiThetaThree_zero_I_mul_inv_sq (t : ℝ) :
    jacobiThetaThree 0 (I * ↑t⁻¹) ^ 2 = t * jacobiThetaThree 0 (I * t) ^ 2 := by
  rw [← Real.neg_one_div_I_mul, jacobiThetaThree_zero_neg_inv, mul_pow, one_div,
    cpow_ofNat_inv_pow]
  simp [← mul_assoc, I_mul_I]

/-- Inversion of the square of the real part of θ₃ on the imaginary axis. -/
theorem _root_.Real.jacobiThetaThree_zero_I_mul_inv_re_sq (t : ℝ) :
    (jacobiThetaThree 0 (I * ↑t⁻¹)).re ^ 2 = t * (jacobiThetaThree 0 (I * t)).re ^ 2 := by
  apply ofReal_injective
  simp only [ofReal_pow, ofReal_mul, Real.ofReal_re_jacobiThetaThree_zero_I_mul,
    Real.jacobiThetaThree_zero_I_mul_inv_sq]

/-- Duplication of θ₃ on the imaginary axis in terms of real parts. -/
theorem _root_.Real.jacobiThetaThree_zero_I_mul_re_sq_add_jacobiThetaFour_zero_I_mul_re_sq
    (t : ℝ) :
    (jacobiThetaThree 0 (I * t)).re ^ 2 + (jacobiThetaFour 0 (I * t)).re ^ 2 =
      2 * (jacobiThetaThree 0 (I * ↑(2 * t))).re ^ 2 := by
  apply ofReal_injective
  -- Normalize the doubled argument `↑(2 * t)` to `2 * ↑t` in the goal and in the realness lemma.
  have h := Real.ofReal_re_jacobiThetaThree_zero_I_mul (2 * t)
  push_cast at h ⊢
  simp only [h, Real.ofReal_re_jacobiThetaThree_zero_I_mul,
    Real.ofReal_re_jacobiThetaFour_zero_I_mul]
  rw [jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq, mul_left_comm (2 : ℂ) I]

/-- Duplication of θ₄ on the imaginary axis in terms of real parts. -/
theorem _root_.Real.jacobiThetaThree_zero_I_mul_re_mul_jacobiThetaFour_zero_I_mul_re
    (t : ℝ) :
    (jacobiThetaThree 0 (I * t)).re * (jacobiThetaFour 0 (I * t)).re =
      (jacobiThetaFour 0 (I * ↑(2 * t))).re ^ 2 := by
  apply ofReal_injective
  -- Normalize the doubled argument `↑(2 * t)` to `2 * ↑t` in the goal and in the realness lemma.
  have h := Real.ofReal_re_jacobiThetaFour_zero_I_mul (2 * t)
  push_cast at h ⊢
  simp only [h, Real.ofReal_re_jacobiThetaThree_zero_I_mul,
    Real.ofReal_re_jacobiThetaFour_zero_I_mul]
  rw [jacobiThetaThree_zero_mul_jacobiThetaFour_zero, mul_left_comm (2 : ℂ) I]

/-- The complementary modulus on the imaginary axis as a quotient of real theta constants:
`k′(it) = θ₄²(0|it)/θ₃²(0|it)`. -/
theorem _root_.Real.thetaComplModulus_I_mul_re (t : ℝ) :
    (thetaComplModulus (I * t)).re =
      (jacobiThetaFour 0 (I * t)).re ^ 2 / (jacobiThetaThree 0 (I * t)).re ^ 2 := by
  rw [thetaComplModulus_def, ← Real.ofReal_re_jacobiThetaFour_zero_I_mul t,
    ← Real.ofReal_re_jacobiThetaThree_zero_I_mul t]
  norm_cast

/-- `0 < k′(it)` for `t > 0`. -/
theorem thetaComplModulus_I_mul_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaComplModulus (I * t)).re := by
  rw [Real.thetaComplModulus_I_mul_re]
  have := one_le_jacobiThetaThree_zero_I_mul_re ht
  have := jacobiThetaFour_zero_I_mul_re_pos ht
  positivity

/-- `0 < k(it)` for `t > 0`. -/
theorem thetaModulus_I_mul_re_pos {t : ℝ} (ht : 0 < t) : 0 < (thetaModulus (I * t)).re := by
  rw [← Real.thetaComplModulus_I_mul_inv]
  exact thetaComplModulus_I_mul_re_pos (inv_pos.2 ht)

/-- `k(it)² + k′(it)² = 1` for `t > 0`, for the real parts. -/
@[simp] theorem thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq {t : ℝ} (ht : 0 < t) :
    (thetaModulus (I * t)).re ^ 2 + (thetaComplModulus (I * t)).re ^ 2 = 1 := by
  have h := thetaModulus_sq_add_thetaComplModulus_sq (τ := I * t) (by simpa using ht)
  rw [← Real.ofReal_re_thetaModulus_I_mul t, ← Real.ofReal_re_thetaComplModulus_I_mul t] at h
  exact_mod_cast h

/-- `k(it) < 1` for every real `t` (for `t ≤ 0` the junk value is `0`). -/
theorem _root_.Real.thetaModulus_I_mul_re_lt_one (t : ℝ) : (thetaModulus (I * t)).re < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [thetaModulus_undef (τ := I * t) (by simpa using ht)]
  have h := thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq ht
  have := thetaComplModulus_I_mul_re_pos ht
  nlinarith [thetaModulus_I_mul_re_pos ht]

/-- The squared modulus `k(it)²` is less than one for every real `t`. -/
theorem _root_.Real.thetaModulus_I_mul_re_sq_lt_one (t : ℝ) :
    (thetaModulus (I * t)).re ^ 2 < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [thetaModulus_undef (τ := I * t) (by simpa using ht)]
  · exact pow_lt_one₀ (thetaModulus_I_mul_re_pos ht).le (Real.thetaModulus_I_mul_re_lt_one t)
      two_ne_zero

/-- `k′(it) < 1` for every real `t` (for `t ≤ 0` the junk value is `0`). -/
theorem _root_.Real.thetaComplModulus_I_mul_re_lt_one (t : ℝ) :
    (thetaComplModulus (I * t)).re < 1 := by
  rw [← Real.thetaModulus_I_mul_inv]
  exact Real.thetaModulus_I_mul_re_lt_one _

/-- The square of the real part of `k′(it)` is less than one for every real `t`. -/
theorem _root_.Real.thetaComplModulus_I_mul_re_sq_lt_one (t : ℝ) :
    (thetaComplModulus (I * t)).re ^ 2 < 1 := by
  rw [← Real.thetaModulus_I_mul_inv]
  exact Real.thetaModulus_I_mul_re_sq_lt_one _

/-- `k′(it) = √(1 - k(it)²)` for `t > 0`. -/
theorem thetaComplModulus_I_mul_re_eq_sqrt {t : ℝ} (ht : 0 < t) :
    (thetaComplModulus (I * t)).re = √(1 - (thetaModulus (I * t)).re ^ 2) := by
  rw [← thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq ht, add_sub_cancel_left,
    _root_.Real.sqrt_sq (thetaComplModulus_I_mul_re_pos ht).le]

end TauCeti
