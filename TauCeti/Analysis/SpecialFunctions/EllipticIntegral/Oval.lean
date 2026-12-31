/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oval integrals on the Legendre curve

For the curve `y² = x(1-x)(1-mx)` with `0 < m < 1`, consider the two lifts of the intervals
`[0,1]` and `[1,1/m]` that return along the opposite sheet. Take positive real `y` on the
outward leg of the first and negative imaginary `y` on the outward leg of the second.
The integrals of `dx/(2y)` and `x dx/(2y)` are then twice the real half-integrals below,
with an additional factor `i` for the second interval.

We compute these scalar integrals in terms of Legendre's complete elliptic integrals
at complementary moduli. Legendre's relation (DLMF 19.7.1) gives determinant `2πi/m`,
so that the second row of the inverse compares with the first column of the original
matrix in reverse order. The two weighted substitutions apply also to the integrable
singularities at the branch points. The matrix convention is that of integration of
forms over cycles, with cycles indexing rows (cf. Deligne, *Valeurs de fonctions L et
périodes d'intégrales*, §§4.1, 5.1, for elliptic periods and the inverse comparison).
The calculation concerns the scalar integrals only, independently of the construction
of the homology and de Rham classes.
-/

public section

namespace TauCeti.LegendreCurve

open _root_.Real TauCeti.Real MeasureTheory Set intervalIntegral

noncomputable section

variable {m : ℝ}

/-- Substitution `x = t²` on the first interval, with a weight in the affine coordinate. -/
theorem integral_lower_eq_integral_algebraic (m : ℝ) (w : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, w x / (2 * √(x * (1 - x) * (1 - m * x)))) =
      ∫ t in (0 : ℝ)..1, w (t ^ 2) / √((1 - t ^ 2) * (1 - m * t ^ 2)) := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun t ↦ t ^ 2) (f' := fun t ↦ 2 * t)
    (g := fun x ↦ w x / (2 * √(x * (1 - x) * (1 - m * x))))
    (by fun_prop) (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
    (fun t ht ↦ by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact mul_nonneg zero_le_two ht.1.le)
  simp only [zero_pow two_ne_zero, one_pow] at h
  rw [← h]
  apply integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have ht₀ := ht.1
  simp only [Function.comp_apply, mul_assoc (t ^ 2), sqrt_mul (sq_nonneg t),
    sqrt_sq ht₀.le]
  field_simp

private lemma upper_sqrt {t : ℝ} (h : 0 ≤ (1 - m) * t) :
    let x := 1 / (1 - (1 - m) * t ^ 2)
    √(x * (x - 1) * (1 - m * x)) =
      (1 - m) * t / (1 - (1 - m) * t ^ 2) ^ 2 * √((1 - t ^ 2) * (1 - (1 - m) * t ^ 2)) := by
  by_cases hd : 1 - (1 - m) * t ^ 2 = 0
  · simp [hd]
  have hpos := div_nonneg h (sq_nonneg (1 - (1 - m) * t ^ 2))
  rw [← sqrt_sq hpos, ← sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- Substitution `x = 1/(1-(1-m)t²)` on the second interval. The square root in the
denominator is the magnitude of the imaginary coordinate on the outgoing sheet. -/
theorem integral_upper_eq_integral_algebraic (hm : 0 < m) (hm' : m < 1) (w : ℝ → ℝ) :
    (∫ x in (1 : ℝ)..m⁻¹, w x / (2 * √(x * (x - 1) * (1 - m * x)))) =
      ∫ t in (0 : ℝ)..1, w (1 / (1 - (1 - m) * t ^ 2)) /
        √((1 - t ^ 2) * (1 - (1 - m) * t ^ 2)) := by
  let f := fun t : ℝ ↦ 1 / (1 - (1 - m) * t ^ 2)
  let f' := fun t : ℝ ↦ 2 * ((1 - m) * t / (1 - (1 - m) * t ^ 2) ^ 2)
  have hf : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun _ ht ↦
      (one_sub_mul_sq_pos (sub_lt_self 1 hm) (pow_le_one₀ ht.1 ht.2)).ne'
  have hd : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' t) t := by
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
    intro t ht
    have hne := (one_sub_mul_sq_pos (sub_lt_self 1 hm) (pow_le_one₀ ht.1.le ht.2.le)).ne'
    dsimp [f, f']
    convert (hasDerivAt_const t (1 : ℝ)).fun_div
      (((hasDerivAt_pow 2 t).const_mul (1 - m)).const_sub 1) hne using 1
    ring
  have h := integral_comp_mul_deriv_of_deriv_nonneg (g := fun x ↦
    w x / (2 * √(x * (x - 1) * (1 - m * x)))) hf hd (by
      intro t ht
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      have := sub_pos.mpr hm'
      have := ht.1
      unfold f'
      positivity)
  rw [show f 0 = 1 by simp [f], show f 1 = m⁻¹ by simp [f]] at h
  rw [← h]
  apply integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have hd' := one_sub_mul_sq_pos (sub_lt_self 1 hm) (pow_le_one₀ ht.1.le ht.2.le)
  have ht₀ := ht.1
  have := sub_pos.mpr hm'
  dsimp only [Function.comp_apply, f, f']
  rw [upper_sqrt (mul_nonneg (sub_nonneg.mpr hm'.le) ht.1.le)]
  field_simp

/-! ## The four half-integrals -/

/-- First kind on the lower interval. The parameter is the square of the modulus.
This identity of total integrals asserts convergence only in conjunction with
`intervalIntegrable_lower` for `m < 1`. -/
theorem integral_lower_eq_legendreK (hm : 0 ≤ m) :
    (∫ x in (0 : ℝ)..1, (2 * √(x * (1 - x) * (1 - m * x)))⁻¹) = legendreK √m := by
  rw [legendreK_eq_integral_algebraic, sq_sqrt hm]
  simpa only [one_div, inv_sqrt_eq_rpow] using integral_lower_eq_integral_algebraic m (fun _ ↦ 1)

/-- First kind on the upper interval, with the phase `i` removed. -/
theorem integral_upper_eq_legendreK (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (1 : ℝ)..m⁻¹, (2 * √(x * (x - 1) * (1 - m * x)))⁻¹) =
      legendreK √(1 - m) := by
  rw [legendreK_eq_integral_algebraic, sq_sqrt (sub_nonneg.mpr hm'.le)]
  simpa only [one_div, inv_sqrt_eq_rpow] using
    integral_upper_eq_integral_algebraic hm hm' (fun _ ↦ 1)

/-- Second kind on the lower interval. -/
theorem integral_lower_mul_coord_eq_legendreK_sub_legendreEc_div (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (0 : ℝ)..1, x / (2 * √(x * (1 - x) * (1 - m * x)))) =
      (legendreK √m - legendreEc √m) / m := by
  rw [integral_lower_eq_integral_algebraic m (fun x ↦ x)]
  simpa only [sq_sqrt hm.le] using
    integral_sq_div_sqrt_eq_legendreK_sub_legendreEc_div (k := √m)
      (by rwa [sq_sqrt hm.le]) (by rwa [sq_sqrt hm.le])

/-- Second kind on the upper interval, with the phase `i` removed. Its pullback is the
complete third-kind integral with characteristic equal to the squared complementary modulus. -/
theorem integral_upper_mul_coord_eq_legendreEc_div (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (1 : ℝ)..m⁻¹, x / (2 * √(x * (x - 1) * (1 - m * x)))) =
      legendreEc √(1 - m) / m := by
  have hs := sq_sqrt (sub_nonneg.mpr hm'.le)
  have h := legendrePic_modulus_sq (k := √(1 - m)) (by rw [hs]; linarith)
  rw [legendrePic_eq_integral_algebraic, hs, sub_sub_cancel] at h
  rw [integral_upper_eq_integral_algebraic hm hm' (fun x ↦ x), ← h]
  simp only [← inv_sqrt_eq_rpow]
  simp only [div_eq_mul_inv, one_mul]

/-! ## Convergence and strict inequalities -/

/-- Every continuous numerator on the lower interval gives a convergent integral. -/
theorem intervalIntegrable_lower (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ w x / (2 * √(x * (1 - x) * (1 - m * x)))) volume 0 1 := by
  -- At m = 0 the unweighted integral is K(0) > 0 and would vanish without integrability.
  have h := intervalIntegrable_of_integral_ne_zero
    ((integral_lower_eq_legendreK (m := 0) le_rfl).trans_ne
      (legendreK_pos (by norm_num)).ne')
  simp only [zero_mul, sub_zero, mul_one] at h
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 - m * x := by
    intro x hx
    rcases hx.1.eq_or_lt with h₀ | h₀
    · simp [← h₀]
    exact sub_pos.mpr ((mul_lt_of_lt_one_left h₀ hm').trans_le hx.2)
  have hc : ContinuousOn (fun x ↦ w x / √(1 - m * x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hw.div (by fun_prop) fun x hx ↦ (sqrt_pos.mpr (hpos x hx)).ne'
  apply (h.continuousOn_mul hc).congr
  rw [uIoc_of_le zero_le_one]
  intro x hx
  dsimp only
  rw [sqrt_mul' _ (hpos x (Ioc_subset_Icc_self hx)).le]
  ring

/-- Every continuous numerator on the upper interval gives a convergent integral. -/
theorem intervalIntegrable_upper (hm : 0 < m) (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 1 m⁻¹)) :
    IntervalIntegrable (fun x ↦ w x / (2 * √(x * (x - 1) * (1 - m * x)))) volume 1 m⁻¹ := by
  -- The unweighted integral is K(√(1 - m)) > 0 and would vanish without integrability.
  have h := intervalIntegrable_of_integral_ne_zero
    ((integral_upper_eq_legendreK hm hm').trans_ne
      (legendreK_pos (by rw [sq_sqrt (sub_nonneg.mpr hm'.le)]; linarith)).ne')
  rw [← uIcc_of_le (one_le_inv₀ hm |>.mpr hm'.le)] at hw
  simpa only [div_eq_mul_inv] using h.continuousOn_mul hw

/-- Positivity of the lower half-integral with positive weight, in particular for `w x = x`. -/
theorem integral_lower_pos (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x) :
    0 < ∫ x in (0 : ℝ)..1, w x / (2 * √(x * (1 - x) * (1 - m * x))) := by
  refine intervalIntegral_pos_of_pos_on (intervalIntegrable_lower hm' hw) ?_ zero_lt_one
  intro x hx
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  have := sub_pos.mpr ((mul_lt_of_lt_one_left hx₀ hm').trans hx.2)
  exact div_pos (hpos x hx) (by positivity)

/-- Positivity of the upper half-integral with positive weight on the open interval. -/
theorem integral_upper_pos (hm : 0 < m) (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 1 m⁻¹)) (hpos : ∀ x ∈ Ioo 1 m⁻¹, 0 < w x) :
    0 < ∫ x in (1 : ℝ)..m⁻¹, w x / (2 * √(x * (x - 1) * (1 - m * x))) := by
  refine intervalIntegral_pos_of_pos_on (intervalIntegrable_upper hm hm' hw) ?_
    ((one_lt_inv₀ hm).mpr hm')
  intro x hx
  have hx₀ := zero_lt_one.trans hx.1
  have hx₁ := sub_pos.mpr hx.1
  have := sub_pos.mpr ((lt_div_iff₀' hm).mp (hx.2.trans_eq (one_div m).symm))
  exact div_pos (hpos x hx) (by positivity)

/-- On the first interval, inserting the coordinate strictly decreases the half-integral. -/
theorem integral_lower_mul_coord_lt_legendreK (hm' : m < 1) :
    (∫ x in (0 : ℝ)..1, x / (2 * √(x * (1 - x) * (1 - m * x)))) < legendreK √m := by
  wlog hm : 0 ≤ m generalizing m
  · -- For negative parameters the integrand decreases while the modulus stays zero.
    have hm₀ := le_of_not_ge hm
    rw [(sqrt_eq_zero_of_nonpos hm₀).trans sqrt_zero.symm]
    refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_lower hm' (continuousOn_id' _))
      (intervalIntegrable_lower zero_lt_one (continuousOn_id' _)) ?_) (this zero_lt_one le_rfl)
    intro x hx
    have hx₀ := hx.1
    have hx₁ := sub_pos.mpr hx.2
    simp only [zero_mul, sub_zero, mul_one]
    have hmx := mul_nonpos_of_nonpos_of_nonneg hm₀ hx₀.le
    apply div_le_div_of_nonneg_left hx₀.le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (by linarith only [hmx]))) zero_le_two
  have h₀ := intervalIntegrable_lower hm' (continuousOn_const (c := (1 : ℝ)))
  have h₁ := intervalIntegrable_lower hm' (continuousOn_id' _)
  simp only [one_div] at h₀
  rw [← integral_lower_eq_legendreK hm, ← sub_pos, ← intervalIntegral.integral_sub h₀ h₁]
  simp_rw [← one_div ((2 : ℝ) * _), ← sub_div]
  exact integral_lower_pos hm' (continuousOn_const.sub (continuousOn_id' _))
    fun _ hx ↦ sub_pos.mpr hx.2

/-- On the second interval, inserting the coordinate strictly increases the half-integral. -/
theorem legendreK_lt_integral_upper_mul_coord (hm : 0 < m) (hm' : m < 1) :
    legendreK √(1 - m) < ∫ x in (1 : ℝ)..m⁻¹, x / (2 * √(x * (x - 1) * (1 - m * x))) := by
  have h₀ := intervalIntegrable_upper hm hm' (continuousOn_const (c := (1 : ℝ)))
  have h₁ := intervalIntegrable_upper hm hm' (continuousOn_id' _)
  simp only [one_div] at h₀
  rw [← integral_upper_eq_legendreK hm hm', ← sub_pos, ← intervalIntegral.integral_sub h₁ h₀]
  simp_rw [← one_div ((2 : ℝ) * _), ← sub_div]
  exact integral_upper_pos hm hm' ((continuousOn_id' _).sub continuousOn_const)
    fun _ hx ↦ sub_pos.mpr hx.1

/-! ## The scalar integration matrix -/

open Complex (I)

/-- The outward sheet over `[0,1]`, with nonnegative real ordinate. -/
def realBranch (m x : ℝ) : ℂ := √(x * (1 - x) * (1 - m * x))

/-- The outward sheet over `[1,1/m]`, with nonpositive imaginary ordinate. -/
def imaginaryBranch (m x : ℝ) : ℂ := -I * (√(x * (x - 1) * (1 - m * x)) : ℂ)

theorem realBranch_def (m x : ℝ) :
    realBranch m x = ↑√(x * (1 - x) * (1 - m * x)) := (rfl)

theorem imaginaryBranch_def (m x : ℝ) :
    imaginaryBranch m x = -I * (√(x * (x - 1) * (1 - m * x)) : ℂ) := (rfl)

/-- The real ordinate is continuous even at the branch points. -/
@[fun_prop]
theorem continuous_realBranch (m : ℝ) : Continuous (realBranch m) := by
  unfold realBranch
  fun_prop

/-- The imaginary ordinate is continuous even at the branch points. -/
@[fun_prop]
theorem continuous_imaginaryBranch (m : ℝ) : Continuous (imaginaryBranch m) := by
  unfold imaginaryBranch
  fun_prop

@[simp]
theorem realBranch_im (m x : ℝ) : (realBranch m x).im = 0 := by
  simp [realBranch_def]

@[simp]
theorem imaginaryBranch_re (m x : ℝ) : (imaginaryBranch m x).re = 0 := by
  simp [imaginaryBranch_def]

@[simp]
theorem realBranch_zero (m : ℝ) : realBranch m 0 = 0 := by
  simp [realBranch_def]

@[simp]
theorem realBranch_one (m : ℝ) : realBranch m 1 = 0 := by
  simp [realBranch_def]

@[simp]
theorem imaginaryBranch_one (m : ℝ) : imaginaryBranch m 1 = 0 := by
  simp [imaginaryBranch_def]

@[simp]
theorem imaginaryBranch_inv_self (m : ℝ) : imaginaryBranch m m⁻¹ = 0 := by
  by_cases hm : m = 0
  · simp [hm, imaginaryBranch_def]
  · simp [imaginaryBranch_def, mul_inv_cancel₀ hm]

/-- The outward leg of the first oval has positive real ordinate in the interior. -/
theorem realBranch_re_pos (hm : m ≤ 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (realBranch m x).re := by
  rw [realBranch_def, Complex.ofReal_re, sqrt_pos]
  exact mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
    (sub_pos.mpr ((mul_le_of_le_one_left hx.1.le hm).trans_lt hx.2))

/-- The outward leg of the second oval has negative imaginary ordinate in the interior. -/
theorem imaginaryBranch_im_neg {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) m⁻¹) :
    (imaginaryBranch m x).im < 0 := by
  rw [← one_div] at hx
  have hm := one_div_pos.mp (zero_lt_one.trans (hx.1.trans hx.2))
  have hpos := mul_pos (mul_pos (zero_lt_one.trans hx.1) (sub_pos.mpr hx.1))
    (sub_pos.mpr ((lt_div_iff₀' hm).mp hx.2))
  simpa [imaginaryBranch_def] using sqrt_pos.mpr hpos

/-- The positive real branch solves the cubic on the first interval. -/
@[simp]
theorem realBranch_sq (hm : m ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    realBranch m x ^ 2 = (x : ℂ) * (1 - x) * (1 - m * x) := by
  have hmx := (mul_le_of_le_one_left hx.1 hm).trans hx.2
  rw [realBranch_def, ← Complex.ofReal_pow, sq_sqrt
    (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hmx))]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

/-- The negative imaginary branch solves the same cubic on the second interval. -/
@[simp]
theorem imaginaryBranch_sq {x : ℝ} (hx : x ∈ Icc (1 : ℝ) m⁻¹) :
    imaginaryBranch m x ^ 2 = (x : ℂ) * (1 - x) * (1 - m * x) := by
  rw [← one_div] at hx
  have hm := one_div_pos.mp (zero_lt_one.trans_le (hx.1.trans hx.2))
  have hmx := (le_div_iff₀' hm).mp hx.2
  rw [imaginaryBranch_def, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, sq_sqrt
    (mul_nonneg (mul_nonneg (zero_le_one.trans hx.1) (sub_nonneg.mpr hx.1))
      (sub_nonneg.mpr hmx))]
  push_cast
  ring

/-- The complex integrand on the real branch is integrable for every continuous weight. -/
theorem intervalIntegrable_realBranch (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ (w x : ℂ) / (2 * realBranch m x)) volume 0 1 := by
  rw [intervalIntegrable_iff]
  simpa only [realBranch_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (intervalIntegrable_lower hm' hw).def'.ofReal (𝕜 := ℂ)

/-- The complex integrand on the imaginary branch is integrable for every continuous weight. -/
theorem intervalIntegrable_imaginaryBranch (hm : 0 < m) (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 1 m⁻¹)) :
    IntervalIntegrable (fun x ↦ (w x : ℂ) / (2 * imaginaryBranch m x)) volume 1 m⁻¹ := by
  have h := intervalIntegrable_iff.mpr ((intervalIntegrable_upper hm hm' hw).def'.ofReal (𝕜 := ℂ))
  apply (h.const_mul I).congr
  intro x _
  simp only [imaginaryBranch_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, Complex.inv_I]
  ring

/-- Integrate `w(x) dx/(2y)` from `a` to `b` with ordinate `y` and back with ordinate `-y`. -/
def ovalIntegral (a b : ℝ) (y : ℝ → ℂ) (w : ℝ → ℝ) : ℂ :=
  (∫ x in a..b, (w x : ℂ) / (2 * y x)) + ∫ x in b..a, (w x : ℂ) / (2 * -y x)

theorem ovalIntegral_def (a b : ℝ) (y : ℝ → ℂ) (w : ℝ → ℝ) :
    ovalIntegral a b y w =
      (∫ x in a..b, (w x : ℂ) / (2 * y x)) + ∫ x in b..a, (w x : ℂ) / (2 * -y x) := (rfl)

/-- The reversal of the path cancels the sign change of the differential. -/
theorem ovalIntegral_eq_two_mul (a b : ℝ) (y : ℝ → ℂ) (w : ℝ → ℝ) :
    ovalIntegral a b y w = 2 * ∫ x in a..b, (w x : ℂ) / (2 * y x) := by
  rw [ovalIntegral_def, intervalIntegral.integral_symm a b]
  simp only [mul_neg, div_neg, intervalIntegral.integral_neg, neg_neg, two_mul]

/-- Reversing the endpoints reverses the orientation of the oval. -/
theorem ovalIntegral_symm (a b : ℝ) (y : ℝ → ℂ) (w : ℝ → ℝ) :
    ovalIntegral b a y w = -ovalIntegral a b y w := by
  rw [ovalIntegral_eq_two_mul, ovalIntegral_eq_two_mul, intervalIntegral.integral_symm a b,
    mul_neg]

/-- Starting on the opposite sheet reverses the orientation of the oval. -/
@[simp]
theorem ovalIntegral_neg_sheet (a b : ℝ) (y : ℝ → ℂ) (w : ℝ → ℝ) :
    ovalIntegral a b (fun x ↦ -y x) w = -ovalIntegral a b y w := by
  simp only [ovalIntegral_eq_two_mul, mul_neg, div_neg, intervalIntegral.integral_neg]

/-- For a sheet of constant phase, remove the phase from the integral. -/
theorem ovalIntegral_const_mul_ofReal (a b : ℝ) (c : ℂ) (r w : ℝ → ℝ) :
    ovalIntegral a b (fun x ↦ c * (r x : ℂ)) w =
      2 * c⁻¹ * (↑(∫ x in a..b, w x / (2 * r x)) : ℂ) := by
  rw [ovalIntegral_eq_two_mul, mul_assoc, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul c⁻¹]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The real oval contributes twice the real half-integral. -/
theorem ovalIntegral_realBranch (m : ℝ) (w : ℝ → ℝ) :
    ovalIntegral 0 1 (realBranch m) w =
      2 * (↑(∫ x in (0 : ℝ)..1, w x / (2 * √(x * (1 - x) * (1 - m * x)))) : ℂ) := by
  unfold realBranch
  simpa only [one_mul, inv_one, mul_one] using
    ovalIntegral_const_mul_ofReal 0 1 1 (fun x ↦ √(x * (1 - x) * (1 - m * x))) w

/-- The negative imaginary outgoing sheet gives the factor `2i`. -/
theorem ovalIntegral_imaginaryBranch (m : ℝ) (w : ℝ → ℝ) :
    ovalIntegral 1 m⁻¹ (imaginaryBranch m) w =
      2 * I * (↑(∫ x in (1 : ℝ)..m⁻¹, w x / (2 * √(x * (x - 1) * (1 - m * x)))) : ℂ) := by
  unfold imaginaryBranch
  simpa only [inv_neg, Complex.inv_I, neg_neg] using
    ovalIntegral_const_mul_ofReal 1 m⁻¹ (-I) (fun x ↦ √(x * (x - 1) * (1 - m * x))) w

/-- Scalar integrals on the two ovals, with columns corresponding to `dx/(2y)` and
`x dx/(2y)`. The geometric range is `0 < m < 1`. -/
def ovalMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ovalIntegral 0 1 (realBranch m) (fun _ ↦ 1), ovalIntegral 0 1 (realBranch m) (fun x ↦ x);
     ovalIntegral 1 m⁻¹ (imaginaryBranch m) (fun _ ↦ 1),
     ovalIntegral 1 m⁻¹ (imaginaryBranch m) (fun x ↦ x)]

/-- Rows are indexed by the two oriented paths and columns by the two forms. -/
theorem ovalMatrix_def (m : ℝ) :
    ovalMatrix m =
      !![ovalIntegral 0 1 (realBranch m) (fun _ ↦ 1), ovalIntegral 0 1 (realBranch m) (fun x ↦ x);
         ovalIntegral 1 m⁻¹ (imaginaryBranch m) (fun _ ↦ 1),
         ovalIntegral 1 m⁻¹ (imaginaryBranch m) (fun x ↦ x)] := (rfl)

/-- The four scalar integrals in terms of the two complementary moduli. -/
theorem ovalMatrix_eq (hm : 0 < m) (hm' : m < 1) :
    ovalMatrix m =
      !![2 * (legendreK √m : ℂ), 2 * (↑((legendreK √m - legendreEc √m) / m) : ℂ);
         2 * I * (legendreK √(1 - m) : ℂ), 2 * I * (↑(legendreEc √(1 - m) / m) : ℂ)] := by
  simp only [ovalMatrix_def, ovalIntegral_realBranch, ovalIntegral_imaginaryBranch, one_div]
  rw [integral_lower_eq_legendreK hm.le,
    integral_lower_mul_coord_eq_legendreK_sub_legendreEc_div hm hm',
    integral_upper_eq_legendreK hm hm',
    integral_upper_mul_coord_eq_legendreEc_div hm hm']

/-- Legendre's relation gives the determinant with the positive imaginary orientation. -/
theorem det_ovalMatrix (hm : 0 < m) (hm' : m < 1) :
    (ovalMatrix m).det = 2 * π * I / m := by
  have h := legendre_relation (sqrt_pos.mpr hm) (by simpa using sqrt_lt_sqrt hm.le hm')
  rw [sq_sqrt hm.le] at h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  rw [ovalMatrix_eq hm hm', Matrix.det_fin_two_of]
  push_cast
  field_simp
  linear_combination 2 * hc

/-- The scalar matrix is nonsingular throughout the geometric parameter interval. -/
theorem isUnit_ovalMatrix (hm : 0 < m) (hm' : m < 1) : IsUnit (ovalMatrix m) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_ovalMatrix hm hm', isUnit_iff_ne_zero]
  exact div_ne_zero (mul_ne_zero (by positivity) Complex.I_ne_zero) (by positivity)

/-- The inverse of the scalar integration matrix in column coordinates.
Its second row, which survives projection modulo the holomorphic form, uses the opposite
rows of the first column of the integration matrix. -/
theorem inv_ovalMatrix (hm : 0 < m) (hm' : m < 1) :
    (ovalMatrix m)⁻¹ = ((m : ℂ) / (2 * π * I)) •
      !![ovalMatrix m 1 1, -ovalMatrix m 0 1; -ovalMatrix m 1 0, ovalMatrix m 0 0] := by
  rw [Matrix.inv_def, det_ovalMatrix hm hm', Ring.inverse_eq_inv', inv_div,
    Matrix.adjugate_fin_two]

/-- Scaling the first entry of the projected inverse row by `2πi` gives the imaginary
first-kind oval integral times `-m`. -/
theorem two_pi_I_mul_inv_ovalMatrix_one_zero (hm : 0 < m) (hm' : m < 1) :
    2 * π * I * (ovalMatrix m)⁻¹ 1 0 = -(m : ℂ) * ovalMatrix m 1 0 := by
  rw [inv_ovalMatrix hm hm', Matrix.smul_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_neg,
    neg_mul]
  field_simp

/-- Scaling the second entry of the projected inverse row by `2πi` gives the real
first-kind oval integral times `m`. -/
theorem two_pi_I_mul_inv_ovalMatrix_one_one (hm : 0 < m) (hm' : m < 1) :
    2 * π * I * (ovalMatrix m)⁻¹ 1 1 = (m : ℂ) * ovalMatrix m 0 0 := by
  rw [inv_ovalMatrix hm hm', Matrix.smul_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
  field_simp

/-! ## The self-complementary parameter -/

/-- At `m = 1/2` both moduli are `1/√2`. The second-kind half-integrals are
`J = 2(K-E)` and `H = 2E`. -/
theorem ovalMatrix_inv_two :
    let K : ℂ := legendreK (√2)⁻¹
    let E : ℂ := legendreEc (√2)⁻¹
    ovalMatrix 2⁻¹ = !![2 * K, 4 * (K - E); 2 * I * K, 4 * I * E] := by
  rw [ovalMatrix_eq (by norm_num) (by norm_num), show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
    sqrt_inv]
  push_cast
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, div_inv_eq_mul] <;> ring

/-- The determinant at the self-complementary parameter is `4πi`. -/
@[simp]
theorem det_ovalMatrix_inv_two : (ovalMatrix 2⁻¹).det = 4 * π * I := by
  rw [det_ovalMatrix (by norm_num) (by norm_num)]
  push_cast
  ring

/-- Comparing the last inverse entry with the imaginary oval integral, instead of
the real one, gives `-1/(4π)`. -/
theorem inv_ovalMatrix_inv_two_one_one_div_ovalMatrix_inv_two_one_zero_eq_neg_one_div_four_pi :
    (ovalMatrix 2⁻¹)⁻¹ 1 1 / ovalMatrix 2⁻¹ 1 0 = ↑(-1 / (4 * π) : ℝ) := by
  have hk := legendreK_pos (k := (√2)⁻¹) (by norm_num)
  rw [inv_ovalMatrix (by norm_num) (by norm_num), ovalMatrix_inv_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, smul_eq_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  norm_num [Complex.I_sq]

/-- At `m = 1/2`, the ratio of the bottom-right inverse entry to the imaginary first-kind
oval integral `ovalMatrix 2⁻¹ 1 0` is `-1/(4π)`, hence irrational. -/
theorem inv_ovalMatrix_inv_two_one_one_div_ovalMatrix_inv_two_one_zero_ne_ratCast (q : ℚ) :
    (ovalMatrix 2⁻¹)⁻¹ 1 1 / ovalMatrix 2⁻¹ 1 0 ≠ (q : ℂ) := by
  rw [inv_ovalMatrix_inv_two_one_one_div_ovalMatrix_inv_two_one_zero_eq_neg_one_div_four_pi,
    ← Complex.ofReal_ratCast, Ne, Complex.ofReal_inj]
  have h : Irrational (-1 / (4 * π)) := by
    rw [neg_div, one_div]
    exact_mod_cast (irrational_pi.natCast_mul (m := 4) (by decide)).inv.neg
  exact h.ne_rat q

end

end TauCeti.LegendreCurve
