/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.LaplaceTransform.HalfPowerGaussian
import TauCeti.Analysis.SpecialFunctions.Erf.NormBounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Basic.Complex.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian integrals expressed through the error functions

This file evaluates the integrals of DLMF §7.7(i), 7.7.3–7.7.9, whose integrands are Gaussians
`e^{−at²}` times elementary functions. The parameters are complex, square roots are principal, and
`erf`, `erfc` are the entire functions `TauCeti.Complex.erf` and `TauCeti.Complex.erfc`.

The incomplete integral of the exponential of a quadratic polynomial, DLMF 7.7.6, is the basic one:
completing the square gives the primitive `erfc (√a t + b/√a)`, which tends to `0` as `t → ∞`. Its
case `x = 0`, `b = −iz` is the half-line Fourier integral DLMF 7.7.3, with Dawson's integral. The
integrals DLMF 7.7.4 and 7.7.7 have similar primitives, and DLMF 7.7.8 is the Laplace transform of
`(πu)^{−1/2} e^{−b²/u}` after the substitution `u = t²`. DLMF 7.7.5 holds for every complex `a`,
since both sides are entire functions of `√a`; it is proved by differentiating in `√a`.

## Main results

* `TauCeti.integral_Ioi_cexp_neg_quadratic`: DLMF 7.7.6,
  `∫ₓ^∞ e^{−(at² + 2bt + c)} dt = ½ √(π/a) e^{(b² − ac)/a} erfc (√a x + b/√a)`.
* `TauCeti.integral_Ioi_cexp_neg_mul_sq_add_two_mul_I_mul`: DLMF 7.7.3,
  `∫₀^∞ e^{−at² + 2izt} dt = ½ √(π/a) e^{−z²/a} + (i/√a) F(z/√a)`.
* `TauCeti.hasLaplace_one_div_sqrt_add_sq`: DLMF 7.7.4,
  `∫₀^∞ e^{−at} / √(t + z²) dt = √(π/a) e^{az²} erfc (√a z)`.
* `TauCeti.integral_cexp_neg_mul_sq_div_sq_add_one`: DLMF 7.7.5,
  `∫₀¹ e^{−at²} / (t² + 1) dt = (π/4) e^a (1 − (erf √a)²)`.
* `TauCeti.integral_Ioi_cexp_neg_sq_mul_sq_sub_sq_div_sq`,
  `TauCeti.integral_Ioi_zero_cexp_neg_sq_mul_sq_sub_sq_div_sq`: DLMF 7.7.7 and 7.7.8, the
  integrals of `e^{−a²t² − b²/t²}` over `(x, ∞)` and over `(0, ∞)`.
* `TauCeti.Complex.integral_mul_erf_ofReal_mul`, `TauCeti.Real.integral_erf`: DLMF 7.7.9,
  `∫₀ˣ erf t dt = x erf x + (e^{−x²} − 1)/√π`, along complex segments and on the real line.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.7(i)](https://dlmf.nist.gov/7.7.i),
  7.7.3–7.7.9.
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

/-! ### The Laplace transform of `1 / √(t + z²)` -/

section Laplace

variable {a z : ℂ}

private theorem sqrt_mul_sqrt_ofReal_add_sq (a z : ℂ) (t : ℝ) :
    (sqrt a * sqrt (t + z ^ 2)) ^ 2 = a * t + a * z ^ 2 := by
  rw [mul_pow, sq_sqrt, sq_sqrt, mul_add]

private theorem hasDerivAt_erfc_sqrt_mul_sqrt (ha : a ≠ 0) {t : ℝ}
    (ht : (t : ℂ) + z ^ 2 ∈ slitPlane) :
    HasDerivAt (fun t : ℝ ↦ -(√π / sqrt a * cexp (a * z ^ 2)) *
      Complex.erfc (sqrt a * sqrt (t + z ^ 2))) (cexp (-a * t) • (1 / sqrt (t + z ^ 2))) t := by
  have hα0 : sqrt a ≠ 0 := sqrt_eq_zero_iff.not.2 ha
  have hs0 : sqrt (t + z ^ 2) ≠ 0 := sqrt_eq_zero_iff.not.2 (slitPlane_ne_zero ht)
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have h1 : HasDerivAt (fun w : ℂ ↦ sqrt (w + z ^ 2)) (1 / (2 * sqrt (t + z ^ 2))) (t : ℂ) := by
    refine ((hasDerivAt_sqrt ht).comp_add_const (t : ℂ) (z ^ 2)).congr_deriv ?_
    rw [show (-1 / 2 : ℂ) = -2⁻¹ by norm_num, cpow_neg, ← sqrt]
    field_simp
  refine (((Complex.hasDerivAt_erfc _).comp (t : ℂ)
    (h1.const_mul (sqrt a))).comp_ofReal.const_mul _).congr_deriv ?_
  have he : cexp (a * z ^ 2) * cexp (-(sqrt a * sqrt (t + z ^ 2)) ^ 2) = cexp (-a * t) := by
    rw [← Complex.exp_add, sqrt_mul_sqrt_ofReal_add_sq]
    congr 1
    ring
  rw [← he, smul_eq_mul]
  field_simp

private theorem tendsto_erfc_sqrt_mul_sqrt_atTop (ha : 0 < a.re) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.erfc (sqrt a * sqrt (t + z ^ 2))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (Real.tendsto_const_mul_exp_neg_mul_atTop (Real.exp (-(a * z ^ 2).re)) ha)
  filter_upwards [eventually_ge_atTop |(z ^ 2).re|] with t ht
  have hs : |(sqrt (t + z ^ 2)).im| ≤ (sqrt (t + z ^ 2)).re := abs_im_sqrt_le_re_iff.2 (by
    rw [add_re, ofReal_re]
    linarith [neg_abs_le (z ^ 2).re])
  refine (Complex.norm_erfc_le_exp_neg_sq_re ?_).trans_eq ?_
  · rw [mul_re, sub_nonneg]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
    · exact sqrt_re_nonneg a
    · exact abs_im_sqrt_le_re_iff.2 ha.le
  · rw [sqrt_mul_sqrt_ofReal_add_sq, add_re, re_mul_ofReal, ← Real.exp_add]
    congr 1
    ring

/-- **DLMF 7.7.4**, the Laplace transform of `1/√(t + z²)`: for `Re a > 0` and `Re z > 0`, with
principal square roots, `∫₀^∞ e^{−at} / √(t + z²) dt = (√π/√a) e^{az²} erfc (√a z)`. -/
theorem hasLaplace_one_div_sqrt_add_sq (ha : 0 < a.re) (hz : 0 < z.re) :
    HasLaplace (fun t : ℝ ↦ 1 / sqrt (t + z ^ 2)) a
      (√π / sqrt a * cexp (a * z ^ 2) * Complex.erfc (sqrt a * z)) := by
  have hzs : sqrt (z ^ 2) = z := sqrt_sq_of_re_pos hz
  have hmem {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) + z ^ 2 ∈ slitPlane :=
    ofReal_add_mem_slitPlane ((sqrt_re_pos_iff _).1 (by rwa [hzs])) ht
  -- `Re √(t + z²) ≥ Re z`, since `|t + z²| + t ≥ |z²|`
  have hre {t : ℝ} (ht : 0 ≤ t) : z.re ≤ (sqrt (t + z ^ 2)).re := by
    have h := norm_sub_le ((t : ℂ) + z ^ 2) t
    rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht] at h
    rw [← congrArg re hzs, sqrt, cpow_inv_two_re, sqrt, cpow_inv_two_re, add_re, ofReal_re]
    exact Real.sqrt_le_sqrt (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-a * t) • (1 / sqrt (t + z ^ 2))) (Ioi 0) := by
    refine integrableOn_Ioi_of_norm_le_mul_exp_neg_mul (C := 1 / z.re) ha
      (ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi)
      fun t (ht : 0 < t) ↦ ?_
    · have hs : ContinuousAt (fun t : ℝ ↦ sqrt (t + z ^ 2)) t :=
        (differentiableAt_sqrt (hmem ht.le)).continuousAt.comp
          (f := fun t : ℝ ↦ (t : ℂ) + z ^ 2) (by fun_prop)
      exact ((by fun_prop : ContinuousAt (fun t : ℝ ↦ cexp (-a * t)) t).smul
        (continuousAt_const.div hs
          (ne_zero_of_re_pos (hz.trans_le (hre ht.le))))).continuousWithinAt
    · rw [norm_smul, neg_mul, Complex.norm_exp_neg_mul_ofReal, norm_div, norm_one, mul_comm]
      gcongr
      exact (hre ht.le).trans (re_le_norm _)
  refine HasLaplace.intro hint ?_
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hasDerivAt_erfc_sqrt_mul_sqrt (ne_zero_of_re_pos ha) (hmem ht)) hint
    ((tendsto_erfc_sqrt_mul_sqrt_atTop ha z).const_mul _), ofReal_zero, zero_add, hzs]
  ring

end Laplace

/-! ### The Gaussian against `1 / (t² + 1)` on the unit interval -/

/-- The derivative in `w` of `e^{−w²} ∫₀¹ e^{−w²t²}/(t² + 1) dt`. -/
private theorem hasDerivAt_integral_cexp_neg_sq_mul_div (w : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, cexp (-(w ^ 2 * (t ^ 2 + 1))) / (t ^ 2 + 1))
      (-(√π * cexp (-w ^ 2) * Complex.erf w)) w := by
  have hden (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [add_comm]
    exact _root_.Complex.one_add_ofReal_sq_ne_zero t
  have hF (w : ℂ) : Continuous fun t : ℝ ↦ cexp (-(w ^ 2 * (t ^ 2 + 1))) / (t ^ 2 + 1) :=
    Continuous.div (by fun_prop) (by fun_prop) hden
  have hF' : Continuous fun p : ℂ × ℝ ↦ -2 * p.1 * cexp (-(p.1 ^ 2 * ((p.2 : ℂ) ^ 2 + 1))) := by
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall w 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Metric.closedBall w 1 ×ˢ Icc (0 : ℝ) 1) hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (t : ℝ) ↦ -2 * w * cexp (-(w ^ 2 * (t ^ 2 + 1)))) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds w one_pos) (.of_forall fun v ↦ (hF v).aestronglyMeasurable)
    ((hF w).intervalIntegrable _ _)
    (hF'.comp (by fun_prop : Continuous fun t : ℝ ↦ (w, t))).aestronglyMeasurable
    (ae_of_all _ fun t ht v hv ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun t _ v _ ↦ ?_)).2.congr_deriv ?_
  · rw [uIoc_of_le zero_le_one] at ht
    exact hC (v, t) ⟨Metric.ball_subset_closedBall hv, ht.1.le, ht.2⟩
  · refine ((((hasDerivAt_pow 2 v).mul_const ((t : ℂ) ^ 2 + 1)).fun_neg.cexp).div_const
      ((t : ℂ) ^ 2 + 1)).congr_deriv ?_
    have := hden t
    push_cast
    field_simp
  · have hpt (t : ℝ) : -2 * w * cexp (-(w ^ 2 * (t ^ 2 + 1))) =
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
    refine (((hasDerivAt_id (t : ℂ)).const_mul a).add
      ((hasDerivAt_inv ht0).const_mul b)).congr_deriv ?_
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

/-- **DLMF 7.7.7**: for `|ph a| < π/4`, written as `|Im a| < Re a`, complex `b` and real `x > 0`,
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

/-- **DLMF 7.7.8**: for `|ph a| < π/4`, written as `|Im a| < Re a`, and `|Im b| ≤ Re b`, which is
`|ph b| ≤ π/4` or `b = 0`, `∫₀^∞ e^{−a²t² − b²/t²} dt = (√π/(2a)) e^{−2ab}`. DLMF assumes
`|ph b| < π/4`. -/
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

/-! ### The integral of the error function -/

/-- **DLMF 7.7.9 along complex segments**: `∫₀ᶻ erf t dt = z erf z + (e^{−z²} − 1)/√π` for every
complex `z`, with the integral along the segment from `0` to `z`, written `∫₀¹ z erf (sz) ds`. -/
theorem Complex.integral_mul_erf_ofReal_mul (z : ℂ) :
    ∫ s in (0 : ℝ)..1, z * Complex.erf (s * z) =
      z * Complex.erf z + (cexp (-z ^ 2) - 1) / √π := by
  have hd (w : ℂ) : HasDerivAt (fun w : ℂ ↦ w * Complex.erf w + (cexp (-w ^ 2) - 1) / √π)
      (Complex.erf w) w := by
    refine (((hasDerivAt_id w).mul (Complex.hasDerivAt_erf w)).add
      (((hasDerivAt_pow 2 w).fun_neg.cexp.sub_const 1).div_const (√π : ℂ))).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := 0) (z₁ := z)
    (Complex.differentiable_erf.continuous.comp (by fun_prop)).continuousOn fun s _ ↦ hd _
  simpa [intervalIntegral.integral_const_mul] using h

/-- **DLMF 7.7.9**: `∫₀ˣ erf t dt = x erf x + (e^{−x²} − 1)/√π` for real `x`. -/
theorem Real.integral_erf (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.erf t = x * Real.erf x + (Real.exp (-x ^ 2) - 1) / √π := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t * Real.erf t + (Real.exp (-t ^ 2) - 1) / √π)
      (Real.erf t) t := by
    refine (((hasDerivAt_id t).mul (Real.hasDerivAt_erf t)).add
      (((hasDerivAt_pow 2 t).fun_neg.exp.sub_const 1).div_const √π)).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Real.continuous_erf.intervalIntegrable _ _)]
  simp

end TauCeti
