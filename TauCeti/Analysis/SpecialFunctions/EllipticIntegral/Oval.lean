/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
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
theorem integral_lower_substitution (m : ℝ) (w : ℝ → ℝ) :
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

private lemma upper_denom_pos (hm : 0 < m) (hm' : m < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - (1 - m) * t ^ 2 := by
  have ht' : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  exact sub_pos.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hm'.le) ht').trans_lt
    (sub_lt_self _ hm))

private lemma upper_sqrt (hm : 0 < m) (hm' : m < 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let x := 1 / (1 - (1 - m) * t ^ 2)
    √(x * (x - 1) * (1 - m * x)) =
      (1 - m) * t / (1 - (1 - m) * t ^ 2) ^ 2 * √((1 - t ^ 2) * (1 - (1 - m) * t ^ 2)) := by
  have hd := upper_denom_pos hm hm' (Ioo_subset_Icc_self ht)
  have hpos : 0 < (1 - m) * t / (1 - (1 - m) * t ^ 2) ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hm') ht.1) (sq_pos_of_pos hd)
  rw [← sqrt_sq hpos.le, ← sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- Substitution `x = 1/(1-(1-m)t²)` on the second interval. The square root in the
denominator is the magnitude of the imaginary coordinate on the outgoing sheet. -/
theorem integral_upper_substitution (hm : 0 < m) (hm' : m < 1) (w : ℝ → ℝ) :
    (∫ x in (1 : ℝ)..1 / m, w x / (2 * √(x * (x - 1) * (1 - m * x)))) =
      ∫ t in (0 : ℝ)..1, w (1 / (1 - (1 - m) * t ^ 2)) /
        √((1 - t ^ 2) * (1 - (1 - m) * t ^ 2)) := by
  let f := fun t : ℝ ↦ 1 / (1 - (1 - m) * t ^ 2)
  let f' := fun t : ℝ ↦ 2 * ((1 - m) * t / (1 - (1 - m) * t ^ 2) ^ 2)
  have hf : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun _ ht ↦ (upper_denom_pos hm hm' ht).ne'
  have hd : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' t) t := by
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
    intro t ht
    have hne := (upper_denom_pos hm hm' (Ioo_subset_Icc_self ht)).ne'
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
  rw [show f 0 = 1 by simp [f], show f 1 = 1 / m by simp [f]] at h
  rw [← h]
  apply integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have hd' := upper_denom_pos hm hm' (Ioo_subset_Icc_self ht)
  have ht₀ := ht.1
  have := sub_pos.mpr hm'
  dsimp only [Function.comp_apply, f, f']
  rw [upper_sqrt hm hm' ht]
  field_simp

/-! ## The four half-integrals -/

/-- First kind on the lower interval. The parameter is the square of the modulus.
This identity of total integrals asserts convergence only in conjunction with
`intervalIntegrable_lower` for `m < 1`. -/
theorem integral_lower_eq_legendreK (hm : 0 ≤ m) :
    (∫ x in (0 : ℝ)..1, 1 / (2 * √(x * (1 - x) * (1 - m * x)))) = legendreK √m := by
  rw [integral_lower_substitution m (fun _ ↦ 1), legendreK_eq_integral_algebraic, sq_sqrt hm]
  simp only [one_div, inv_sqrt_eq_rpow]

/-- First kind on the upper interval, with the phase `i` removed. -/
theorem integral_upper_eq_legendreK (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (1 : ℝ)..1 / m, 1 / (2 * √(x * (x - 1) * (1 - m * x)))) =
      legendreK √(1 - m) := by
  rw [integral_upper_substitution hm hm' (fun _ ↦ 1), legendreK_eq_integral_algebraic,
    sq_sqrt (sub_nonneg.mpr hm'.le)]
  simp only [one_div, inv_sqrt_eq_rpow]

/-- The quadratic moment of the algebraic first-kind integrand. -/
theorem integral_sq_div_sqrt_eq_legendreK_sub_legendreEc_div (hm : 0 < m) (hm' : m < 1) :
    (∫ t in (0 : ℝ)..1, t ^ 2 / √((1 - t ^ 2) * (1 - m * t ^ 2))) =
      (legendreK √m - legendreEc √m) / m := by
  have hk : (√m) ^ 2 < 1 := by rwa [sq_sqrt hm.le]
  have sub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  rw [legendreK_eq_integral_algebraic, legendreEc_eq_integral_algebraic,
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((integrableOn_legendreF_algebraic_integrand hk).mono_set sub))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((integrableOn_legendreE_algebraic_integrand √m).mono_set sub)),
    ← intervalIntegral.integral_div, sq_sqrt hm.le]
  apply integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hd : 0 < 1 - m * t ^ 2 := by nlinarith [mul_pos hm ht']
  simp only [← inv_sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul ht'.le]
  field_simp
  rw [sq_sqrt (by nlinarith)]
  ring

/-- Second kind on the lower interval. -/
theorem integral_lower_mul_coord (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (0 : ℝ)..1, x / (2 * √(x * (1 - x) * (1 - m * x)))) =
      (legendreK √m - legendreEc √m) / m := by
  rw [integral_lower_substitution m (fun x ↦ x),
    integral_sq_div_sqrt_eq_legendreK_sub_legendreEc_div hm hm']

/-- Second kind on the upper interval, with the phase `i` removed. Its pullback is the
complete third-kind integral with characteristic equal to the squared complementary modulus. -/
theorem integral_upper_mul_coord (hm : 0 < m) (hm' : m < 1) :
    (∫ x in (1 : ℝ)..1 / m, x / (2 * √(x * (x - 1) * (1 - m * x)))) =
      legendreEc √(1 - m) / m := by
  have hs := sq_sqrt (sub_nonneg.mpr hm'.le)
  have h := legendrePic_modulus_sq (k := √(1 - m)) (by rw [hs]; linarith)
  rw [legendrePic_eq_integral_algebraic, hs, sub_sub_cancel] at h
  rw [integral_upper_substitution hm hm' (fun x ↦ x), ← h]
  simp only [← inv_sqrt_eq_rpow]
  simp only [div_eq_mul_inv, one_mul]

/-! ## Convergence and strict inequalities -/

/-- Every continuous numerator on the lower interval gives a convergent integral. -/
theorem intervalIntegrable_lower (hm' : m < 1) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ w x / (2 * √(x * (1 - x) * (1 - m * x)))) volume 0 1 := by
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
    (hw : ContinuousOn w (Icc 1 (1 / m))) :
    IntervalIntegrable (fun x ↦ w x / (2 * √(x * (x - 1) * (1 - m * x)))) volume 1 (1 / m) := by
  have h := intervalIntegrable_of_integral_ne_zero
    ((integral_upper_eq_legendreK hm hm').trans_ne
      (legendreK_pos (by rw [sq_sqrt (sub_nonneg.mpr hm'.le)]; linarith)).ne')
  rw [← uIcc_of_le (one_le_div hm |>.mpr hm'.le)] at hw
  simpa only [mul_one_div] using h.continuousOn_mul hw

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

/-- On the first interval, inserting the coordinate strictly decreases the half-integral. -/
theorem integral_lower_mul_coord_lt_legendreK (hm : 0 ≤ m) (hm' : m < 1) :
    (∫ x in (0 : ℝ)..1, x / (2 * √(x * (1 - x) * (1 - m * x)))) < legendreK √m := by
  have h₀ := intervalIntegrable_lower hm' (continuousOn_const (c := (1 : ℝ)))
  have h₁ := intervalIntegrable_lower hm' (continuousOn_id' _)
  rw [← integral_lower_eq_legendreK hm, ← sub_pos, ← intervalIntegral.integral_sub h₀ h₁]
  simp_rw [← sub_div]
  exact integral_lower_pos hm' (continuousOn_const.sub (continuousOn_id' _))
    fun _ hx ↦ sub_pos.mpr hx.2

/-- On the second interval, inserting the coordinate strictly increases the half-integral. -/
theorem legendreK_lt_integral_upper_mul_coord (hm : 0 < m) (hm' : m < 1) :
    legendreK √(1 - m) < ∫ x in (1 : ℝ)..1 / m, x / (2 * √(x * (x - 1) * (1 - m * x))) := by
  have h₀ := intervalIntegrable_upper hm hm' (continuousOn_const (c := (1 : ℝ)))
  have h₁ := intervalIntegrable_upper hm hm' (continuousOn_id' _)
  rw [← integral_upper_eq_legendreK hm hm', ← sub_pos, ← intervalIntegral.integral_sub h₁ h₀]
  refine intervalIntegral_pos_of_pos_on (h₁.sub h₀) ?_ ((one_lt_div hm).mpr hm')
  intro x hx
  have hx₀ := zero_lt_one.trans hx.1
  have hx₁ := sub_pos.mpr hx.1
  have := sub_pos.mpr ((lt_div_iff₀' hm).mp hx.2)
  rw [← sub_div]
  positivity

/-! ## The scalar integration matrix -/

open Complex (I)

/-- The outward sheet over `[0,1]`, with nonnegative real ordinate. -/
def lowerSheet (m x : ℝ) : ℂ := √(x * (1 - x) * (1 - m * x))

/-- The outward sheet over `[1,1/m]`, with nonpositive imaginary ordinate. -/
def upperSheet (m x : ℝ) : ℂ := -I * (√(x * (x - 1) * (1 - m * x)) : ℂ)

theorem lowerSheet_def (m x : ℝ) :
    lowerSheet m x = ↑√(x * (1 - x) * (1 - m * x)) := (rfl)

theorem upperSheet_def (m x : ℝ) :
    upperSheet m x = -I * (√(x * (x - 1) * (1 - m * x)) : ℂ) := (rfl)

/-- The positive real branch solves the cubic on the first interval. -/
@[simp]
theorem lowerSheet_sq (hm : m ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lowerSheet m x ^ 2 = (x : ℂ) * (1 - x) * (1 - m * x) := by
  have hmx := (mul_le_of_le_one_left hx.1 hm).trans hx.2
  rw [lowerSheet_def, ← Complex.ofReal_pow, sq_sqrt
    (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hmx))]
  push_cast
  rfl

/-- The negative imaginary branch solves the same cubic on the second interval. -/
@[simp]
theorem upperSheet_sq {x : ℝ} (hx : x ∈ Icc (1 : ℝ) m⁻¹) :
    upperSheet m x ^ 2 = (x : ℂ) * (1 - x) * (1 - m * x) := by
  rw [← one_div] at hx
  have hm := one_div_pos.mp (zero_lt_one.trans_le (hx.1.trans hx.2))
  have hmx := (le_div_iff₀' hm).mp hx.2
  rw [upperSheet_def, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, sq_sqrt
    (mul_nonneg (mul_nonneg (zero_le_one.trans hx.1) (sub_nonneg.mpr hx.1))
      (sub_nonneg.mpr hmx))]
  push_cast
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
theorem ovalIntegral_lowerSheet (m : ℝ) (w : ℝ → ℝ) :
    ovalIntegral 0 1 (lowerSheet m) w =
      2 * (↑(∫ x in (0 : ℝ)..1, w x / (2 * √(x * (1 - x) * (1 - m * x)))) : ℂ) := by
  unfold lowerSheet
  simpa only [one_mul, inv_one, mul_one] using
    ovalIntegral_const_mul_ofReal 0 1 1 (fun x ↦ √(x * (1 - x) * (1 - m * x))) w

/-- The negative imaginary outgoing sheet gives the factor `2i`. -/
theorem ovalIntegral_upperSheet (m : ℝ) (w : ℝ → ℝ) :
    ovalIntegral 1 (1 / m) (upperSheet m) w =
      2 * I * (↑(∫ x in (1 : ℝ)..1 / m, w x / (2 * √(x * (x - 1) * (1 - m * x)))) : ℂ) := by
  unfold upperSheet
  simpa only [inv_neg, Complex.inv_I, neg_neg] using
    ovalIntegral_const_mul_ofReal 1 (1 / m) (-I) (fun x ↦ √(x * (x - 1) * (1 - m * x))) w

/-- Scalar integrals on the two ovals, with columns corresponding to `dx/(2y)` and
`x dx/(2y)`. The geometric range is `0 < m < 1`. -/
def ovalMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ovalIntegral 0 1 (lowerSheet m) (fun _ ↦ 1), ovalIntegral 0 1 (lowerSheet m) (fun x ↦ x);
     ovalIntegral 1 (1 / m) (upperSheet m) (fun _ ↦ 1),
     ovalIntegral 1 (1 / m) (upperSheet m) (fun x ↦ x)]

/-- Rows are indexed by the two oriented paths and columns by the two forms. -/
theorem ovalMatrix_def (m : ℝ) :
    ovalMatrix m =
      !![ovalIntegral 0 1 (lowerSheet m) (fun _ ↦ 1), ovalIntegral 0 1 (lowerSheet m) (fun x ↦ x);
         ovalIntegral 1 (1 / m) (upperSheet m) (fun _ ↦ 1),
         ovalIntegral 1 (1 / m) (upperSheet m) (fun x ↦ x)] := (rfl)

/-- The four scalar integrals in terms of the two complementary moduli. -/
theorem ovalMatrix_eq (hm : 0 < m) (hm' : m < 1) :
    ovalMatrix m =
      !![2 * (legendreK √m : ℂ), 2 * (↑((legendreK √m - legendreEc √m) / m) : ℂ);
         2 * I * (legendreK √(1 - m) : ℂ), 2 * I * (↑(legendreEc √(1 - m) / m) : ℂ)] := by
  simp only [ovalMatrix_def, ovalIntegral_lowerSheet, ovalIntegral_upperSheet]
  rw [integral_lower_eq_legendreK hm.le, integral_lower_mul_coord hm hm',
    integral_upper_eq_legendreK hm hm', integral_upper_mul_coord hm hm']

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
  simp [Matrix.of_apply]
  field_simp

/-- Scaling the second entry of the projected inverse row by `2πi` gives the real
first-kind oval integral times `m`. -/
theorem two_pi_I_mul_inv_ovalMatrix_one_one (hm : 0 < m) (hm' : m < 1) :
    2 * π * I * (ovalMatrix m)⁻¹ 1 1 = (m : ℂ) * ovalMatrix m 0 0 := by
  rw [inv_ovalMatrix hm hm', Matrix.smul_apply]
  simp [Matrix.of_apply]
  field_simp

/-! ## The self-complementary parameter -/

/-- At `m = 1/2` both moduli are `1/√2`. The second-kind half-integrals are
`J = 2(K-E)` and `H = 2E`. -/
theorem ovalMatrix_one_half :
    let K : ℂ := legendreK (1 / √2)
    let E : ℂ := legendreEc (1 / √2)
    ovalMatrix (1 / 2) = !![2 * K, 4 * (K - E); 2 * I * K, 4 * I * E] := by
  rw [ovalMatrix_eq (by norm_num) (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    sqrt_div zero_le_one, sqrt_one]
  push_cast
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring

/-- The determinant at the self-complementary parameter is `4πi`. -/
@[simp]
theorem det_ovalMatrix_one_half : (ovalMatrix 2⁻¹).det = 4 * π * I := by
  rw [det_ovalMatrix (by norm_num) (by norm_num)]
  push_cast
  ring

/-- Comparing the last inverse entry with the imaginary oval integral, instead of
the real one, gives `-1/(4π)`. -/
theorem inv_ovalMatrix_one_half_one_one_div :
    (ovalMatrix (1 / 2))⁻¹ 1 1 / ovalMatrix (1 / 2) 1 0 = ↑(-1 / (4 * π) : ℝ) := by
  have hk := legendreK_pos (k := 1 / √2) (by norm_num)
  rw [inv_ovalMatrix (by norm_num) (by norm_num), ovalMatrix_one_half]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, smul_eq_mul]
  push_cast
  field_simp
  norm_num [Complex.I_sq]

/-- The same-sign ratio cannot be a rational coefficient. -/
theorem inv_ovalMatrix_one_half_one_one_div_ne_rat (q : ℚ) :
    (ovalMatrix (1 / 2))⁻¹ 1 1 / ovalMatrix (1 / 2) 1 0 ≠ (q : ℂ) := by
  rw [inv_ovalMatrix_one_half_one_one_div, ← Complex.ofReal_ratCast, Ne, Complex.ofReal_inj]
  have h : Irrational (-1 / (4 * π)) := by
    rw [neg_div, one_div]
    exact_mod_cast (irrational_pi.natCast_mul (m := 4) (by decide)).inv.neg
  exact h.ne_rat q

end

end TauCeti.LegendreCurve
