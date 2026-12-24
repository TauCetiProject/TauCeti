/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic

/-!
# Integral representations of the sine and cosine integrals

The integrals over a quarter period DLMF 6.7.9–6.7.10 and the integral DLMF 6.7.11 over `[0, 1]`.

DLMF 6.7.9–6.7.10 come from integrating `Ein′(w) = (1 − e^{−w})/w` along the quarter circles
`w = z e^{±it}`, `0 ≤ t ≤ π/2`, which gives
`∫₀^{π/2} e^{−z e^{±it}} dt = π/2 ± i (Ein(±iz) − Ein(z))`. DLMF 6.7.11 splits `cos(bt)` into
`e^{±ibt}` and recognises the defining integrals of `Ein(a ± ib)` and `Ein(±ib)`.

## Main results

* `TauCeti.sinIntegralTail_eq_neg_integral`, `TauCeti.expIntegralEin_sub_cosIntegralCin`:
  DLMF 6.7.9–6.7.10, `si(z) = −∫₀^{π/2} e^{−z cos t} cos(z sin t) dt` and
  `Ein(z) − Cin(z) = ∫₀^{π/2} e^{−z cos t} sin(z sin t) dt`, for every `z`.
* `TauCeti.integral_one_sub_cexp_neg_mul_cos_mul_div`: DLMF 6.7.11 for complex `a`, `b`,
  `∫₀¹ (1 − e^{−at}) cos(bt)/t dt = (Ein(a + ib) + Ein(a − ib))/2 − Cin(b)`, and its real form
  `TauCeti.integral_one_sub_exp_neg_mul_cos_mul_div`, `… = Re Ein(a + ib) − Cin(b)` for real `a`,
  `b`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.7(ii), <https://dlmf.nist.gov/6.7>.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace TauCeti

/-- `t ↦ e^{−z e^{ct}}` is integrable on `[0, π/2]`. -/
private theorem intervalIntegrable_exp_neg_mul_exp_mul (z c : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-(z * cexp (t * c)))) volume 0 (π / 2) :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

/-- `∫₀^{π/2} e^{−z e^{±it}} dt = π/2 ± i (Ein(±iz) − Ein(z))`, the integral of `Ein′` along the
quarter circle from `z` to `±iz`. -/
private theorem integral_exp_neg_mul_exp_mul {c : ℂ} (hc : c = I ∨ c = -I) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cexp (-(z * cexp (t * c))) =
      π / 2 + c * (expIntegralEin (c * z) - expIntegralEin z) := by
  have hc2 : c ^ 2 = -1 := by rcases hc with rfl | rfl <;> simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hend : cexp ((π / 2 : ℝ) * c) = c := by
    rcases hc with rfl | rfl
    · push_cast
      exact exp_pi_div_two_mul_I
    · rw [show ((π / 2 : ℝ) : ℂ) * -I = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
        exp_pi_div_two_mul_I, inv_I]
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ expIntegralEin (z * cexp (t * c)))
      (c * (1 - cexp (-(z * cexp (t * c))))) t := by
    have hw : z * cexp (t * c) ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
    have hp : HasDerivAt (fun t : ℝ ↦ z * cexp (t * c)) (z * (cexp (t * c) * c)) t :=
      ((hasDerivAt_mul_const c).cexp.const_mul z).comp_ofReal
    refine ((hasDerivAt_expIntegralEin hw).comp t hp).congr_deriv ?_
    field_simp
  have hint := intervalIntegrable_exp_neg_mul_exp_mul z c
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((intervalIntegrable_const.sub hint).const_mul c)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    hint, intervalIntegral.integral_const, hend, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, mul_comm z c] at h
  simp only [sub_zero, Complex.real_smul, mul_one] at h
  push_cast at h
  generalize (∫ t in (0 : ℝ)..π / 2, cexp (-(z * cexp (t * c)))) = J at h ⊢
  linear_combination c * h + (J - π / 2) * hc2

/-- `e^{−z e^{it}} = e^{−z cos t} e^{−i z sin t}`. -/
private theorem exp_neg_mul_exp_mul_I (z : ℂ) (t : ℝ) :
    cexp (-(z * cexp (t * I))) = cexp (-(z * Real.cos t)) * cexp (-(z * Real.sin t) * I) := by
  rw [← Complex.exp_add, exp_mul_I]
  push_cast
  ring_nf

/-- `e^{−z e^{−it}} = e^{−z cos t} e^{i z sin t}`. -/
private theorem exp_neg_mul_exp_mul_neg_I (z : ℂ) (t : ℝ) :
    cexp (-(z * cexp (t * -I))) = cexp (-(z * Real.cos t)) * cexp (z * Real.sin t * I) := by
  rw [← Complex.exp_add, show (t : ℂ) * -I = (-t : ℝ) * I by push_cast; ring, exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring_nf

/-- **DLMF 6.7.9**: `si(z) = −∫₀^{π/2} e^{−z cos t} cos(z sin t) dt` for every `z`. -/
theorem sinIntegralTail_eq_neg_integral (z : ℂ) :
    sinIntegralTail z =
      -∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.cos (z * Real.sin t) := by
  have h : ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.cos (z * Real.sin t) =
      ∫ t in (0 : ℝ)..π / 2, (cexp (-(z * cexp (t * I))) + cexp (-(z * cexp (t * -I)))) / 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [exp_neg_mul_exp_mul_I, exp_neg_mul_exp_mul_neg_I]
    linear_combination cexp (-(z * Real.cos t)) * Complex.two_cos (z * Real.sin t) / 2
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_add
    (intervalIntegrable_exp_neg_mul_exp_mul z I) (intervalIntegrable_exp_neg_mul_exp_mul z (-I)),
    integral_exp_neg_mul_exp_mul (Or.inl rfl), integral_exp_neg_mul_exp_mul (Or.inr rfl),
    sinIntegralTail_def, sinIntegral_eq_expIntegralEin, mul_comm (2 : ℂ) I, ← div_div, div_I]
  ring

/-- **DLMF 6.7.10**: `Ein(z) − Cin(z) = ∫₀^{π/2} e^{−z cos t} sin(z sin t) dt` for every `z`. -/
theorem expIntegralEin_sub_cosIntegralCin (z : ℂ) :
    expIntegralEin z - cosIntegralCin z =
      ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.sin (z * Real.sin t) := by
  have h : ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.sin (z * Real.sin t) =
      ∫ t in (0 : ℝ)..π / 2,
        (cexp (-(z * cexp (t * I))) - cexp (-(z * cexp (t * -I)))) * I / 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [exp_neg_mul_exp_mul_I, exp_neg_mul_exp_mul_neg_I]
    linear_combination cexp (-(z * Real.cos t)) * Complex.two_sin (z * Real.sin t) / 2
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (intervalIntegrable_exp_neg_mul_exp_mul z I)
      (intervalIntegrable_exp_neg_mul_exp_mul z (-I)),
    integral_exp_neg_mul_exp_mul (Or.inl rfl), integral_exp_neg_mul_exp_mul (Or.inr rfl),
    cosIntegralCin_eq_expIntegralEin]
  linear_combination (expIntegralEin z - (expIntegralEin (I * z) + expIntegralEin (-I * z)) / 2) *
    I_sq


/-- **DLMF 6.7.11** for complex `a` and `b`:
`∫₀¹ (1 − e^{−at}) cos(bt)/t dt = (Ein(a + ib) + Ein(a − ib))/2 − Cin(b)`. -/
theorem integral_one_sub_cexp_neg_mul_cos_mul_div (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - cexp (-(a * t))) * Complex.cos (b * t) / t =
      (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 - cosIntegralCin b := by
  have hint (w : ℂ) := (intervalIntegrable_one_sub_exp_neg_mul_div w).const_mul 2⁻¹
  -- both sides are half-sums of `Ein` values, written as the defining integrals of `Ein`
  have hEin : (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 =
      2⁻¹ * expIntegralEin (a + b * I) + 2⁻¹ * expIntegralEin (a - b * I) := by ring
  have hCin : cosIntegralCin b = 2⁻¹ * expIntegralEin (I * b) + 2⁻¹ * expIntegralEin (-I * b) := by
    rw [cosIntegralCin_eq_expIntegralEin]
    ring
  rw [hEin, hCin, ← integral_add_expIntegralEin, ← integral_add_expIntegralEin,
    ← intervalIntegral.integral_sub ((hint _).add (hint _)) ((hint _).add (hint _))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have e₁ : cexp (-((a + b * I) * t)) = cexp (-(a * t)) * cexp (-(b * t) * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have e₂ : cexp (-((a - b * I) * t)) = cexp (-(a * t)) * cexp (b * t * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have e₃ : cexp (-(I * b * t)) = cexp (-(b * t) * I) := by ring_nf
  have e₄ : cexp (-(-I * b * t)) = cexp (b * t * I) := by ring_nf
  rw [e₁, e₂, e₃, e₄]
  linear_combination (1 - cexp (-(a * t))) / (2 * t) * Complex.two_cos (b * t)

/-- **DLMF 6.7.11**: `∫₀¹ (1 − e^{−at}) cos(bt)/t dt = Re Ein(a + ib) − Cin(b)` for real `a`
and `b`. -/
theorem integral_one_sub_exp_neg_mul_cos_mul_div (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - Real.exp (-(a * t))) * Real.cos (b * t) / t =
      (expIntegralEin (a + b * I)).re - (cosIntegralCin b).re := by
  apply Complex.ofReal_injective
  have hconj : conj (expIntegralEin (a + b * I)) = expIntegralEin (a - b * I) := by
    rw [← expIntegralEin_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, ← sub_eq_add_neg]
  have hCin : ((cosIntegralCin b).re : ℂ) = cosIntegralCin b := by
    rw [Complex.re_eq_add_conj, ← cosIntegralCin_conj, Complex.conj_ofReal]
    ring
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sub, Complex.re_eq_add_conj, hconj, hCin,
    ← integral_one_sub_cexp_neg_mul_cos_mul_div]
  norm_cast

end TauCeti
