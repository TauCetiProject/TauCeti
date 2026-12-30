/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.HalfPowerGaussian
import TauCeti.Analysis.SpecialFunctions.Erf.NormBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Basic.Complex.Basic

/-!
# Gaussian integrals expressed through the error functions

This file evaluates the integrals DLMF 7.7.3 and 7.7.5–7.7.8, whose integrands are exponentials of
quadratic polynomials in `t`, times `1/(t² + 1)` in 7.7.5, and with a further term `−b²/t²` in the
exponent in 7.7.7 and 7.7.8. The parameters are complex, square roots are principal, and `erf`,
`erfc` are the entire functions `TauCeti.Complex.erf` and `TauCeti.Complex.erfc`. The other
integrals of DLMF §7.7(i) are elsewhere: 7.7.1 and 7.7.2 are `TauCeti.Complex.erfc_eq_mul_integral`
and `TauCeti.faddeeva_eq_integral`, in
`TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation`; 7.7.4 is a Laplace transform,
`TauCeti.hasLaplace_one_div_sqrt_add_sq`; and 7.7.9, the integral of `erf` itself, is
`TauCeti.Complex.integral_mul_erf_ofReal_mul`.

The incomplete integral of the exponential of a quadratic polynomial, DLMF 7.7.6, is the basic one.
For `Re a > 0`, completing the square gives the primitive
`−(√π/(2√a)) e^{(b² − ac)/a} erfc (√a t + b/√a)` of `e^{−(at² + 2bt + c)}`, which tends to `0` as
`t → ∞`. Its case `x = 0`, `b = −iz`, `c = 0` is the half-line Fourier integral DLMF 7.7.3, with
Dawson's integral. DLMF 7.7.7 has a similar primitive, and DLMF 7.7.8 is `√π/2` times the Laplace
transform of `(πu)^{−1/2} e^{−b²/u}` at `a²`, by the substitution `u = t²`. DLMF 7.7.5 holds for
every complex `a`, since both sides are entire functions of `√a`; it is proved by differentiating
in `√a`.

## Main results

* `TauCeti.integral_Ioi_cexp_neg_quadratic`: DLMF 7.7.6, for `Re a > 0`, complex `b`, `c` and
  real `x`,
  `∫ₓ^∞ e^{−(at² + 2bt + c)} dt = (√π/(2√a)) e^{(b² − ac)/a} erfc (√a x + b/√a)`.
* `TauCeti.integral_Ioi_cexp_neg_mul_sq_add_two_mul_I_mul`: DLMF 7.7.3, for `Re a > 0` and
  complex `z`,
  `∫₀^∞ e^{−at² + 2izt} dt = (√π/(2√a)) e^{−z²/a} + (i/√a) F(z/√a)`.
* `TauCeti.integral_cexp_neg_mul_sq_div_sq_add_one`: DLMF 7.7.5, for every complex `a`,
  `∫₀¹ e^{−at²} / (t² + 1) dt = (π/4) e^a (1 − (erf √a)²)`.
* `TauCeti.integral_Ioi_cexp_neg_sq_mul_sq_sub_sq_div_sq`: DLMF 7.7.7, the integral of
  `e^{−a²t² − b²/t²}` over `(x, ∞)`, for `a ≠ 0` with `|ph a| < π/4`, complex `b` and
  `x > 0`.
* `TauCeti.integral_Ioi_zero_cexp_neg_sq_mul_sq_sub_sq_div_sq`: DLMF 7.7.8, the same integral over
  `(0, ∞)`, for `a ≠ 0` with `|ph a| < π/4`, and `|ph b| ≤ π/4` or `b = 0`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.7(i)](https://dlmf.nist.gov/7.7.i),
  7.7.3 and 7.7.5–7.7.8.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Exponentials of quadratic polynomials -/

section Quadratic

variable {a : ℂ}

/-- **The incomplete Gaussian integral** (DLMF 7.7.6): for `Re a > 0`, complex `b`, `c` and real
`x`, with principal square roots,
`∫ₓ^∞ e^{−(at² + 2bt + c)} dt = (√π/(2√a)) e^{(b² − ac)/a} erfc (√a x + b/√a)`. -/
theorem integral_Ioi_cexp_neg_quadratic (ha : 0 < a.re) (b c : ℂ) (x : ℝ) :
    ∫ t in Ioi x, cexp (-(a * t ^ 2 + 2 * b * t + c)) =
      √π / (2 * sqrt a) * cexp ((b ^ 2 - a * c) / a) *
        Complex.erfc (sqrt a * x + b / sqrt a) := by
  have hα0 : sqrt a ≠ 0 := sqrt_ne_zero_of_re_pos ha
  have hα : 0 < (sqrt a).re := (sqrt_re_pos_iff a).2 (Or.inl ha)
  have hα2 := sq_sqrt a
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ha
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hsq (t : ℝ) : (sqrt a * t + b / sqrt a) ^ 2 = a * t ^ 2 + 2 * b * t + b ^ 2 / a := by
    rw [add_sq, mul_pow, div_pow, hα2]
    field_simp
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(a * t ^ 2 + 2 * b * t + c))) (Ioi x) := by
    refine (integrable_cexp_quadratic' (b := -a) (by simpa using ha) (-(2 * b))
      (-c)).integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    ring_nf
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ -(√π / (2 * sqrt a) *
      cexp ((b ^ 2 - a * c) / a)) * Complex.erfc (sqrt a * t + b / sqrt a))
      (cexp (-(a * t ^ 2 + 2 * b * t + c))) t := by
    have h : HasDerivAt (fun w : ℂ ↦ sqrt a * w + b / sqrt a) (sqrt a) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (sqrt a)).add_const (b / sqrt a)
    refine (((Complex.hasDerivAt_erfc _).comp (t : ℂ) h).comp_ofReal.const_mul _).congr_deriv ?_
    have he : cexp ((b ^ 2 - a * c) / a) * cexp (-(sqrt a * t + b / sqrt a) ^ 2) =
        cexp (-(a * t ^ 2 + 2 * b * t + c)) := by
      rw [← Complex.exp_add, hsq]
      congr 1
      field_simp
      ring
    rw [← he]
    field_simp
  have hlim : Tendsto (fun t : ℝ ↦ Complex.erfc (sqrt a * t + b / sqrt a)) atTop (𝓝 0) := by
    refine Complex.tendsto_erfc_nhds_zero_of_tendsto_re_atTop
      (C := (b ^ 2 / a).re - b.re ^ 2 / a.re) ?_ (.of_forall fun t ↦ ?_)
    · simp only [add_re, re_mul_ofReal]
      exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hα)
    · have hre : ((sqrt a * t + b / sqrt a) ^ 2).re =
          a.re * t ^ 2 + 2 * b.re * t + (b ^ 2 / a).re := by
        rw [hsq, add_re, add_re, ← ofReal_pow, re_mul_ofReal, re_mul_ofReal, ← ofReal_ofNat,
          re_ofReal_mul]
      have h : 0 ≤ (a.re * t + b.re) ^ 2 / a.re := by positivity
      rw [hre]
      linarith [show (a.re * t + b.re) ^ 2 / a.re =
        a.re * t ^ 2 + 2 * b.re * t + b.re ^ 2 / a.re by field_simp; ring]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint (hlim.const_mul _)]
  ring

/-- **DLMF 7.7.3**: for `Re a > 0` and complex `z`, with principal square roots and Dawson's
integral `F`, `∫₀^∞ e^{−at² + 2izt} dt = (√π/(2√a)) e^{−z²/a} + (i/√a) F(z/√a)`. -/
theorem integral_Ioi_cexp_neg_mul_sq_add_two_mul_I_mul (ha : 0 < a.re) (z : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t ^ 2 + 2 * I * z * t) =
      √π / (2 * sqrt a) * cexp (-z ^ 2 / a) + I / sqrt a * dawson (z / sqrt a) := by
  have h := integral_Ioi_cexp_neg_quadratic ha (-I * z) 0 0
  have h1 : ((-I * z) ^ 2 - a * 0) / a = -z ^ 2 / a := by
    linear_combination z ^ 2 / a * I_sq
  have h2 : sqrt a * ((0 : ℝ) : ℂ) + -I * z / sqrt a = -I * (z / sqrt a) := by
    push_cast
    ring
  have h3 : -(z / sqrt a) ^ 2 = -z ^ 2 / a := by rw [div_pow, sq_sqrt, neg_div]
  rw [h1, h2] at h
  rw [dawson_eq_faddeeva, faddeeva_def, h3]
  convert h using 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  · linear_combination (√π / (2 * sqrt a) * (cexp (-z ^ 2 / a) -
      cexp (-z ^ 2 / a) * Complex.erfc (-I * (z / sqrt a)))) * I_sq

end Quadratic

/-! ### The Gaussian against `1 / (t² + 1)` on the unit interval -/

/-- The derivative in `w` of `e^{−w²} ∫₀¹ e^{−w²t²}/(t² + 1) dt`. -/
private theorem hasDerivAt_integral_cexp_neg_sq_mul_div (w : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, cexp (-(w ^ 2 * (t ^ 2 + 1))) / (t ^ 2 + 1))
      (-(√π * cexp (-w ^ 2) * Complex.erf w)) w := by
  have hden (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [add_comm]
    exact _root_.Complex.one_add_ofReal_sq_ne_zero t
  have hd (t : ℝ) : HasDerivAt (fun w : ℂ ↦ cexp (-(w ^ 2 * (t ^ 2 + 1))) / (t ^ 2 + 1))
      (-2 * w * cexp (-(w ^ 2 * (t ^ 2 + 1)))) w := by
    refine ((((hasDerivAt_pow 2 w).mul_const ((t : ℂ) ^ 2 + 1)).fun_neg.cexp).div_const
      ((t : ℂ) ^ 2 + 1)).congr_deriv ?_
    have := hden t
    push_cast
    field_simp
  have h := hasDerivAt_intervalIntegral_smul_of_analyticAt (p := w) (x₀ := 0) (x₁ := 1)
    (g := fun _ ↦ 1) (f := fun q : ℂ × ℂ ↦ cexp (-(q.1 ^ 2 * (q.2 ^ 2 + 1))) / (q.2 ^ 2 + 1))
    (fun t _ ↦ (((analyticAt_fst.fun_pow 2).fun_mul
      ((analyticAt_snd.fun_pow 2).fun_add analyticAt_const)).fun_neg.cexp).fun_div
        ((analyticAt_snd.fun_pow 2).fun_add analyticAt_const) (hden t)) intervalIntegrable_const
  simp only [one_smul, (hd _).deriv] at h
  refine h.congr_deriv ?_
  have hpt (t : ℝ) : -2 * w * cexp (-(w ^ 2 * (t ^ 2 + 1))) =
      -2 * cexp (-w ^ 2) * (w * cexp (-((t : ℂ) * w) ^ 2)) := by
    rw [show -(w ^ 2 * ((t : ℂ) ^ 2 + 1)) = -w ^ 2 + -((t : ℂ) * w) ^ 2 by ring, Complex.exp_add]
    ring
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  rw [Complex.erf_def]
  simp only [hpt, intervalIntegral.integral_const_mul]
  field_simp

/-- **DLMF 7.7.5**: `∫₀¹ e^{−at²} / (t² + 1) dt = (π/4) e^a (1 − (erf √a)²)`. DLMF assumes
`Re a > 0`, but the formula holds for every complex `a`. -/
theorem integral_cexp_neg_mul_sq_div_sq_add_one (a : ℂ) :
    ∫ t in (0 : ℝ)..1, cexp (-a * t ^ 2) / (t ^ 2 + 1) =
      π / 4 * cexp a * (1 - Complex.erf (sqrt a) ^ 2) := by
  have hπ2 : (√π : ℂ) ^ 2 = π := Complex.sq_ofReal_sqrt Real.pi_pos.le
  -- `e^{−w²} ∫₀¹ e^{−w²t²}/(t² + 1) dt + (π/4) (erf w)²` does not depend on `w`
  have hd (w : ℂ) : HasDerivAt (fun w : ℂ ↦
      (∫ t in (0 : ℝ)..1, cexp (-(w ^ 2 * (t ^ 2 + 1))) / (t ^ 2 + 1)) +
        π / 4 * Complex.erf w ^ 2) 0 w := by
    refine ((hasDerivAt_integral_cexp_neg_sq_mul_div w).add
      (((Complex.hasDerivAt_erf w).pow 2).const_mul (π / 4 : ℂ))).congr_deriv ?_
    rw [← hπ2]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv)
    (sqrt a) 0
  have h0 : ∫ t in (0 : ℝ)..1, (1 : ℂ) / ((t : ℂ) ^ 2 + 1) = (π / 4 : ℂ) := by
    have h := integral_one_div_one_add_sq (a := 0) (b := 1)
    rw [Real.arctan_one, Real.arctan_zero, sub_zero] at h
    rw [show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ← h,
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    push_cast
    rw [add_comm]
  have hpt (t : ℝ) : cexp (-(sqrt a ^ 2 * (t ^ 2 + 1))) / ((t : ℂ) ^ 2 + 1) =
      cexp (-a) * (cexp (-a * t ^ 2) / (t ^ 2 + 1)) := by
    rw [sq_sqrt, show -(a * ((t : ℂ) ^ 2 + 1)) = -a + -a * t ^ 2 by ring, Complex.exp_add,
      mul_div_assoc]
  simp only [hpt, intervalIntegral.integral_const_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, neg_zero, Complex.exp_zero, h0, Complex.erf_zero,
    mul_zero, add_zero] at h
  have he : cexp a * cexp (-a) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination cexp a * h -
    (∫ t in (0 : ℝ)..1, cexp (-a * t ^ 2) / ((t : ℂ) ^ 2 + 1)) * he

/-! ### The integrals of `e^{−a²t² − b²/t²}` -/

section Reciprocal

variable {a b : ℂ}

private theorem hasDerivAt_erfc_mul_add_div (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ cexp (2 * a * b) * Complex.erfc (a * t + b / t))
      (-(2 / √π * (a - b / t ^ 2)) * cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h : HasDerivAt (fun w : ℂ ↦ a * w + b / w) (a - b / t ^ 2) (t : ℂ) := by
    refine (((hasDerivAt_id (t : ℂ)).const_mul a).fun_add
      ((hasDerivAt_const (t : ℂ) b).fun_div (hasDerivAt_id (t : ℂ)) ht0)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  refine (((Complex.hasDerivAt_erfc _).comp (t : ℂ) h).comp_ofReal.const_mul _).congr_deriv ?_
  have he : cexp (2 * a * b) * cexp (-(a * t + b / t) ^ 2) =
      cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [← he]
  ring

/-- **DLMF 7.7.7**: for `a ≠ 0` with `|ph a| < π/4`, written as `|Im a| < Re a`, complex `b` and
real `x > 0`,
`∫ₓ^∞ e^{−a²t² − b²/t²} dt = (√π/(4a)) (e^{2ab} erfc (ax + b/x) + e^{−2ab} erfc (ax − b/x))`. -/
theorem integral_Ioi_cexp_neg_sq_mul_sq_sub_sq_div_sq (ha : |a.im| < a.re) (b : ℂ) {x : ℝ}
    (hx : 0 < x) :
    ∫ t in Ioi x, cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) =
      √π / (4 * a) * (cexp (2 * a * b) * Complex.erfc (a * x + b / x) +
        cexp (-(2 * a * b)) * Complex.erfc (a * x - b / x)) := by
  have ha0 : 0 < a.re := (abs_nonneg _).trans_lt ha
  have ha2 : 0 < (a ^ 2).re := (sq_re_pos_iff ha0.le).2 ha
  have hane : a ≠ 0 := ne_zero_of_re_pos ha0
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) (Ioi x) := by
    refine Integrable.mono' (g := fun t : ℝ ↦
      Real.exp (|(b ^ 2).re| / x ^ 2) * Real.exp (-(a ^ 2).re * t ^ 2))
      ((integrable_exp_neg_mul_sq ha2).const_mul _).integrableOn
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, sub_re, ← ofReal_pow, re_mul_ofReal,
      div_ofReal_re, neg_re]
    have h1 : -((b ^ 2).re / t ^ 2) ≤ |(b ^ 2).re| / x ^ 2 := by
      rw [← neg_div]
      gcongr
      exact neg_le_abs _
    linarith
  have hderiv (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt (fun t : ℝ ↦ -(√π / (4 * a)) *
      (cexp (2 * a * b) * Complex.erfc (a * t + b / t) +
        cexp (2 * a * -b) * Complex.erfc (a * t + -b / t)))
      (cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) t := by
    have ht0 : 0 < t := hx.trans_le ht
    refine (((hasDerivAt_erfc_mul_add_div a b ht0).add
      (hasDerivAt_erfc_mul_add_div a (-b) ht0)).const_mul _).congr_deriv ?_
    rw [neg_sq]
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    ((((Complex.tendsto_erfc_mul_add_div_atTop ha.le hane b).const_mul _).add
      ((Complex.tendsto_erfc_mul_add_div_atTop ha.le hane (-b)).const_mul _)).const_mul _)]
  simp only [mul_neg, neg_div, ← sub_eq_add_neg]
  ring

/-- **DLMF 7.7.8**: for `a ≠ 0` with `|ph a| < π/4`, written as `|Im a| < Re a`, and
`|Im b| ≤ Re b`, which is `|ph b| ≤ π/4` or `b = 0`,
`∫₀^∞ e^{−a²t² − b²/t²} dt = (√π/(2a)) e^{−2ab}`. DLMF assumes `|ph b| < π/4`. -/
theorem integral_Ioi_zero_cexp_neg_sq_mul_sq_sub_sq_div_sq (ha : |a.im| < a.re)
    (hb : |b.im| ≤ b.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) =
      √π / (2 * a) * cexp (-(2 * a * b)) := by
  have ha0 : 0 < a.re := (abs_nonneg _).trans_lt ha
  have hb0 : 0 ≤ b.re := (abs_nonneg _).trans hb
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hroot : (a ^ 2) ^ (1 / 2 : ℂ) = a := by
    simpa only [sqrt, one_div] using sqrt_sq_of_re_pos ha0
  have hb2 : 0 ≤ ((2 * b) ^ 2).re := by
    rw [mul_pow, show (2 : ℂ) ^ 2 = (4 : ℝ) by norm_num, re_ofReal_mul]
    exact mul_nonneg (by norm_num) ((sq_re_nonneg_iff hb0).2 hb)
  -- the transform of `(πu)^{−1/2} e^{−b²/u}` at `a²`, with `u = t²`
  have h := (hasLaplace_cpow_neg_half_mul_cexp (a := 2 * b) (s := a ^ 2) hb2
    (by simpa using hb0) ((sq_re_pos_iff ha0.le).2 ha)).integral_eq
  rw [hroot, ← integral_comp_rpow_Ioi_of_pos two_pos] at h
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), (2 * t ^ ((2 : ℝ) - 1)) •
      (cexp (-a ^ 2 * ((t ^ (2 : ℝ) : ℝ) : ℂ)) • (((π * t ^ (2 : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
        cexp (-(2 * b) ^ 2 / (4 * ((t ^ (2 : ℝ) : ℝ) : ℂ))))) =
      2 / √π * cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have he : -(2 * b) ^ 2 / (4 * (t : ℂ) ^ 2) = -(b ^ 2 / t ^ 2) := by
      field_simp
      ring
    rw [Real.rpow_two, ← neg_div, ofReal_cpow_neg_one_half (by positivity),
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ht.le, sub_eq_add_neg (_ * _),
      Complex.exp_add]
    norm_num only [Real.rpow_one, Complex.real_smul, smul_eq_mul, ofReal_mul, ofReal_ofNat,
      ofReal_pow, ofReal_inv]
    rw [he]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at h
  rw [show -(2 * a * b) = -(2 * b * a) by ring, ← mul_right_inj' (div_ne_zero two_ne_zero hπ), h]
  have hane : a ≠ 0 := ne_zero_of_re_pos ha0
  field_simp

end Reciprocal

end TauCeti
