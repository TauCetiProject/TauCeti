/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.Gaussian.RepeatedIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.StieltjesTypeIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Integral representations of the error functions

This file proves the integral representations DLMF 7.7.1 and 7.7.2 of the complementary error
function `erfc` and of the Faddeeva function `w(z) = e^{−z²} erfc(−iz)`:

* `erfc z = (2/π) e^{−z²} ∫₀^∞ e^{−z²t²}/(t² + 1) dt` for `|ph z| ≤ π/4`, that is
  `|Im z| ≤ Re z` (DLMF 7.7.1);
* `w(z) = (πi)⁻¹ ∫_{−∞}^{∞} e^{−t²}/(t − z) dt = (2iz/π) ∫₀^∞ e^{−t²}/(z² − t²) dt` for `Im z > 0`
  (DLMF 7.7.2).

For 7.7.2, `1/(t − z) = i ∫₀^∞ e^{i(z−t)s} ds` for `Im z > 0`; exchanging the order of
integration and using the Fourier transform of the Gaussian leaves the half-line integral
`∫₀^∞ e^{−s²/4 + izs} ds = √π w(z)`. Substituting `s = √2 t` gives `√2 e^{−z²} Hh₀(−i√2 z)`,
where `Hh₀` is `TauCeti.repeatedGaussianIntegral` of order zero. We use
`Hh₀(z) = √(π/2) erfc(z/√2)` on the whole plane. For 7.7.1, the Laplace form DLMF 8.6.4 of
`Γ(½, z²) = √π erfc z` and the substitution `t = s²` give the identity in the open sector
`Re z > 0`, `Re z² > 0`; dominated convergence extends it to the boundary rays `ph z = ±π/4`.

## Main results

* `Complex.integrable_cexp_neg_sq_div_four_add_mul`: `s ↦ e^{−s²/4 + izs}` is integrable on `ℝ`
  for every complex `z`.
* `TauCeti.integral_Ioi_cexp_neg_sq_div_four_add_mul_eq_faddeeva`:
  `∫₀^∞ e^{−s²/4 + izs} ds = √π w(z)` for every complex `z`.
* `TauCeti.faddeeva_eq_integral`, `TauCeti.faddeeva_eq_integral_Ioi`: DLMF 7.7.2, both forms.
* `TauCeti.Complex.im_conj_mul_faddeeva_I_mul_neg`: `Im (conj z · w(iz)) < 0` for
  `Re z ≥ 0` and `Im z > 0`.
* `TauCeti.Complex.erfc_eq_mul_integral`: DLMF 7.7.1.
* `TauCeti.Complex.norm_erfc_le_one`: `|erfc z| ≤ 1` for `|ph z| ≤ π/4`.
* `TauCeti.integral_cexp_neg_sq_mul_sq_div_sq_add_sq`: its scaled form
  `∫₀^∞ e^{−w²t²}/(t² + x²) dt = π/(2x) e^{w²x²} erfc(wx)` for real `x > 0`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.7(i)](https://dlmf.nist.gov/7.7.i),
  7.7.1–7.7.2, and [§8.6(i)](https://dlmf.nist.gov/8.6.i), 8.6.4.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (11.1), p. 275.

The proofs of 7.7.2 and of the boundary case of 7.7.1 are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ErrorFunctions/Integrals/GaussianTools.lean`
(`ErrorFunctionIntegrals.faddeeva_cauchy`, `ErrorFunctionIntegrals.faddeeva_cauchy_both`,
`erfc_rational_gaussian_integral`), here built on
Tau Ceti's repeated Gaussian integral and incomplete Gamma function.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

namespace TauCeti

/-- The integrand `e^{−s²/4 + izs}` of the half-line Gaussian integral of the Faddeeva function is
integrable on the whole line, for every complex `z`. -/
theorem _root_.Complex.integrable_cexp_neg_sq_div_four_add_mul (z : ℂ) :
    Integrable fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / 4 + I * z * s) := by
  refine (integrable_cexp_quadratic' (b := -(1 / 4)) (by norm_num) (I * z) 0).congr
    (.of_forall fun s ↦ ?_)
  dsimp only
  ring_nf

/-- **The half-line Gaussian integral of the Faddeeva function**: for every complex `z`,
`∫₀^∞ e^{−s²/4 + izs} ds = √π w(z)`. -/
theorem integral_Ioi_cexp_neg_sq_div_four_add_mul_eq_faddeeva (z : ℂ) :
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 2 / 4 + I * z * s) = (√π : ℂ) * faddeeva z := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero two_pos
  have hs2 := Complex.sq_ofReal_sqrt_two
  set w : ℂ := -I * √2 * z with hw
  have hL := repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral 0 w
  have hw2 : w / √2 = -I * z := by rw [hw]; field_simp
  have hwsq : -w ^ 2 / 2 = z ^ 2 := by
    rw [hw]
    linear_combination (-(√2 : ℂ) ^ 2 * z ^ 2 / 2) * I_sq + z ^ 2 / 2 * hs2
  rw [repeatedGaussianIntegral_zero_eq_erfc, hw2, hwsq, Nat.factorial_zero, Nat.cast_one,
    div_one] at hL
  have hπ : (√2 : ℂ) * √(π / 2) = √π := by
    rw [← ofReal_mul, ← Real.sqrt_mul zero_le_two, mul_div_cancel₀ π two_ne_zero]
  have hE : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, exp_zero]
  -- the substitution `s = √2 t`, in the form `√2 ∫₀^∞ f(√2 t) dt = ∫₀^∞ f(s) ds`
  have hsub := (eq_inv_mul_iff_mul_eq₀ h2).1 <| by
    simpa only [mul_zero, Complex.real_smul, ofReal_inv] using
      integral_comp_mul_left_Ioi (fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / 4 + I * z * s)) 0
        (Real.sqrt_pos.2 two_pos)
  calc ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 2 / 4 + I * z * s)
      = √2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 0 * cexp (-(1 / 2) * (t : ℂ) ^ 2 - w * t) := by
        rw [← hsub]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [pow_zero, one_mul, hw]
        push_cast
        congr 1
        linear_combination (-(t : ℂ) ^ 2 / 4) * hs2
    _ = (√π : ℂ) * faddeeva z := by
        rw [faddeeva_def]
        linear_combination (-(√2 : ℂ) * cexp (-z ^ 2)) * hL +
          (cexp (-z ^ 2) * Complex.erfc (-I * z)) * hπ -
          ((√2 : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 0 * cexp (-(1 / 2) * (t : ℂ) ^ 2 - w * t)) * hE

/-- **The Cauchy integral of the Faddeeva function** (DLMF 7.7.2): for `Im z > 0`,
`w(z) = (πi)⁻¹ ∫_{−∞}^{∞} e^{−t²}/(t − z) dt`. -/
theorem faddeeva_eq_integral {z : ℂ} (hz : 0 < z.im) :
    faddeeva z = 1 / (π * I) * ∫ t : ℝ, cexp (-(t : ℂ) ^ 2) / (t - z) := by
  -- write `1/(t − z) = i ∫₀^∞ e^{i(z − t)s} ds` and exchange the order of integration
  set F : ℝ → ℝ → ℂ := fun t s ↦ cexp (-(t : ℂ) ^ 2) * cexp (I * (z - t) * s) with hF
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_exp_neg_mul_sq one_pos).mul_prod
      (exp_neg_integrableOn_Ioi 0 hz)).mono'
      ((by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    simp [Function.uncurry, hF, Complex.norm_exp, ← ofReal_pow]
  have hinner (t : ℝ) : cexp (-(t : ℂ) ^ 2) / (t - z) = I * ∫ s in Ioi (0 : ℝ), F t s := by
    have hre : (I * (z - t)).re < 0 := by simpa using hz
    have hne := ofReal_sub_ne_zero_of_im_ne_zero hz.ne' t
    have hne' : z - t ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hne).symm
    rw [hF, integral_const_mul, integral_exp_mul_complex_Ioi hre 0, ofReal_zero, mul_zero,
      Complex.exp_zero]
    field_simp
    ring
  have hs (s : ℝ) : ∫ t : ℝ, F t s = cexp (-(s : ℂ) ^ 2 / 4 + I * z * s) * √π := by
    have h := integral_cexp_quadratic (b := -1) (by simp) (-I * s) (I * z * s)
    rw [neg_neg, div_one, ← Complex.ofReal_sqrt_eq_cpow Real.pi_pos.le] at h
    calc ∫ t : ℝ, F t s = ∫ t : ℝ, cexp (-1 * (t : ℂ) ^ 2 + -I * s * t + I * z * s) :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by
            simp only [hF, ← Complex.exp_add]
            congr 1
            ring)
      _ = _ := by
          rw [h, mul_comm]
          congr 2
          linear_combination ((s : ℂ) ^ 2 / 4) * I_sq
  rw [integral_congr_ae (Eventually.of_forall hinner), integral_const_mul,
    integral_integral_swap hint, integral_congr_ae (Eventually.of_forall hs), integral_mul_const,
    integral_Ioi_cexp_neg_sq_div_four_add_mul_eq_faddeeva]
  field_simp
  rw [Complex.sq_ofReal_sqrt Real.pi_pos.le]

/-- **The half-line form of DLMF 7.7.2**: for `Im z > 0`,
`w(z) = (2iz/π) ∫₀^∞ e^{−t²}/(z² − t²) dt`. -/
theorem faddeeva_eq_integral_Ioi {z : ℂ} (hz : 0 < z.im) :
    faddeeva z = 2 * I * z / π * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (z ^ 2 - t ^ 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hne := ofReal_sub_ne_zero_of_im_ne_zero hz.ne'
  have hne' (t : ℝ) : (t : ℂ) + z ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg im h)
  set g : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2) / (t - z) with hg
  have hgauss : Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) := by
    simpa using integrable_cexp_neg_mul_sq (b := 1) (by simp)
  have hgi : Integrable g := integrable_div_ofReal_sub hgauss hz.ne'
  -- the reflection `t ↦ -t` turns `e^{−t²}/(t + z)` into `-g`
  have hrefl (t : ℝ) : cexp (-(t : ℂ) ^ 2) / (t + z) = -g (-t) := by
    simp only [hg]
    rw [ofReal_neg, neg_sq, show -(t : ℂ) - z = -((t : ℂ) + z) by ring, div_neg, neg_neg]
  have hg2 : Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) / (t + z) :=
    hgi.comp_neg.neg.congr (Eventually.of_forall fun t ↦ (hrefl t).symm)
  -- partial fractions: `1/(z² − t²) = (1/(2z)) (1/(t + z) − 1/(t − z))`
  have hsplit : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (z ^ 2 - t ^ 2) =
      1 / (2 * z) * ((∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (t + z)) -
        ∫ t in Ioi (0 : ℝ), g t) := by
    rw [← integral_sub hg2.integrableOn hgi.integrableOn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h3 : z ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
      rw [show z ^ 2 - (t : ℂ) ^ 2 = -(((t : ℂ) - z) * ((t : ℂ) + z)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero (hne t) (hne' t))
    have := hne t
    have := hne' t
    simp only [hg]
    field_simp
    ring
  have hneg : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (t + z) = -∫ t in Iic (0 : ℝ), g t := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hrefl t
  have hfull : ∫ t : ℝ, g t = π * I * faddeeva z := by
    rw [faddeeva_eq_integral hz, hg]
    field_simp
  rw [hsplit, hneg, ← neg_add',
    intervalIntegral.integral_Iic_add_Ioi hgi.integrableOn hgi.integrableOn, hfull]
  field_simp
  linear_combination faddeeva z * I_sq

/-- `Im (conj z · w(iz)) < 0` for `Re z ≥ 0` and `Im z > 0`: the argument of `w(iz)` is less than
that of `z`. -/
theorem Complex.im_conj_mul_faddeeva_I_mul_neg {z : ℂ} (hre : 0 ≤ z.re) (him : 0 < z.im) :
    (conj z * faddeeva (I * z)).im < 0 := by
  rcases hre.eq_or_lt with h | hre
  · have hz : I * z = ((-z.im : ℝ) : ℂ) := by apply Complex.ext <;> simp [← h]
    rw [hz, mul_im, conj_re, conj_im, ← h, zero_mul, zero_add, Real.faddeeva_ofReal_re]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.2 him) (Real.exp_pos _)
  have hsq : 0 < (z ^ 2).im := by
    rw [sq, mul_im]
    positivity
  have hne (t : ℝ) : z ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    simpa [add_comm] using ofReal_sq_add_sq_ne_zero hre.ne' t
  set g : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2) / (z ^ 2 + t ^ 2) with hg
  have hrep : conj z * faddeeva (I * z) =
      ((2 * normSq z / π : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), g t := by
    have hz' : 0 < (I * z).im := by simpa using hre
    have h (t : ℝ) : cexp (-(t : ℂ) ^ 2) / ((I * z) ^ 2 - t ^ 2) = -g t := by
      rw [hg, mul_pow, I_sq, ← div_neg]
      ring_nf
    simp only [faddeeva_eq_integral_Ioi hz', h, integral_neg]
    push_cast
    rw [normSq_eq_conj_mul_self]
    linear_combination (-(2 * conj z * z / π) * ∫ t in Ioi (0 : ℝ), g t) * I_sq
  have hint : IntegrableOn g (Ioi 0) := by
    refine Integrable.integrableOn (((integrable_exp_neg_mul_sq one_pos).div_const
      (z ^ 2).im).mono' ?_ (.of_forall fun t ↦ ?_))
    · exact (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
    · rw [hg, norm_div, Complex.norm_exp]
      have h1 : (z ^ 2).im ≤ ‖z ^ 2 + (t : ℂ) ^ 2‖ := by
        refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_im_le_norm _))
        simp [← ofReal_pow]
      gcongr
      simp [← ofReal_pow]
  have him_g (t : ℝ) : 0 < -(g t).im := by
    have h : -(g t).im = Real.exp (-t ^ 2) * ((z ^ 2).im / normSq (z ^ 2 + (t : ℂ) ^ 2)) := by
      simp only [hg, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, div_eq_mul_inv, im_ofReal_mul,
        inv_im, add_im, ofReal_im, add_zero, neg_mul, mul_neg, neg_neg]
    rw [h]
    exact mul_pos (Real.exp_pos _) (div_pos hsq (normSq_pos.2 (hne t)))
  have hneg : 0 < -(∫ t in Ioi (0 : ℝ), g t).im := by
    rw [← imCLM_apply (∫ t in Ioi (0 : ℝ), g t), ← imCLM.integral_comp_comm hint, ← integral_neg]
    exact setIntegral_pos_of_ae_pos (by simp [Real.volume_Ioi]) (imCLM.integrable_comp hint).neg
      (.of_forall him_g)
  rw [hrep, im_ofReal_mul]
  have : 0 < 2 * normSq z / π := by
    have := normSq_pos.2 (Complex.ne_zero_of_re_pos hre)
    positivity
  nlinarith

/-- The substitution `t = s²` turns the Laplace integral of DLMF 8.6.4 at `a = ½` into the integral
of DLMF 7.7.1. -/
private theorem integral_cpow_neg_half_mul_cexp_div_one_add (w : ℂ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (-(w * t)) / (1 + t) =
      2 * ∫ s in Ioi (0 : ℝ), cexp (-w * s ^ 2) / (s ^ 2 + 1) := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ ↦
    (t : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (-(w * t)) / (1 + t)) two_pos, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h1' := _root_.Complex.one_add_ofReal_sq_ne_zero s
  have h1 : (s : ℂ) ^ 2 + 1 ≠ 0 := by rwa [add_comm]
  -- `(s²)^(-1/2) = s⁻¹` for `s > 0`, and the Jacobian `2 s^(2-1) = 2 s`
  rw [Real.rpow_two, ← neg_div, ofReal_cpow_neg_one_half (sq_nonneg s), Real.sqrt_sq hs.le]
  norm_num only [Real.rpow_one, Complex.real_smul, ofReal_mul, ofReal_ofNat, ofReal_pow]
  field_simp
  ring

/-- DLMF 7.7.1 in the open sector `Re z > 0`, `Re z² > 0`, from the Laplace form DLMF 8.6.4 of
`Γ(½, z²) = √π erfc z` and the substitution `t = s²`. -/
private theorem Complex.erfc_eq_mul_integral_of_re_pos {z : ℂ} (hz : 0 < z.re)
    (hz2 : 0 < (z ^ 2).re) :
    Complex.erfc z =
      2 / π * cexp (-z ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-z ^ 2 * t ^ 2) / (t ^ 2 + 1) := by
  have h := _root_.Complex.upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral
    (a := 1 / 2) (by norm_num) hz2
  rw [_root_.Complex.upperIncompleteGamma_half_sq_eq_erfc hz,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, _root_.Complex.Gamma_one_half_eq,
    ← Complex.ofReal_sqrt_eq_cpow Real.pi_pos.le] at h
  rw [integral_cpow_neg_half_mul_cexp_div_one_add] at h
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hsq := Complex.sq_ofReal_sqrt Real.pi_pos.le
  apply mul_left_cancel₀ hπ
  rw [h]
  field_simp
  rw [hsq]
  ring

/-- For `Re w² ≥ 0`, the integrand of DLMF 7.7.1 is bounded by `(1 + t²)⁻¹`. -/
private theorem norm_cexp_neg_mul_sq_div_sq_add_one_le {w : ℂ} (hw : 0 ≤ (w ^ 2).re) (t : ℝ) :
    ‖cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp, div_eq_mul_inv]
  have : (-w ^ 2 * (t : ℂ) ^ 2).re ≤ 0 := by
    rw [← ofReal_pow, re_mul_ofReal, neg_re]
    nlinarith [sq_nonneg t]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 this)

/-- **DLMF 7.7.1**: for `|ph z| ≤ π/4`, written as `|Im z| ≤ Re z` (which includes `z = 0`),
`erfc z = (2/π) e^{−z²} ∫₀^∞ e^{−z²t²}/(t² + 1) dt`. On the boundary rays `|e^{−z²t²}| = 1`,
so absolute convergence follows from the factor `(t² + 1)⁻¹`. -/
theorem Complex.erfc_eq_mul_integral {z : ℂ} (hz : |z.im| ≤ z.re) :
    Complex.erfc z =
      2 / π * cexp (-z ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-z ^ 2 * t ^ 2) / (t ^ 2 + 1) := by
  have hre : 0 ≤ z.re := (abs_nonneg _).trans hz
  have hre2 : 0 ≤ (z ^ 2).re := by
    simpa only [sq, mul_re, sub_nonneg] using sq_le_sq.2 (hz.trans (le_abs_self _))
  -- the points `z + ε`, `ε > 0`, lie in the open sector
  have hpos (ε : ℝ) (hε : 0 < ε) : 0 < (z + ε).re ∧ 0 < ((z + ε) ^ 2).re := by
    refine ⟨by rw [add_re, ofReal_re]; linarith, ?_⟩
    rw [show ((z + ε) ^ 2).re = (z ^ 2).re + 2 * ε * z.re + ε ^ 2 by
      simp only [sq, mul_re, add_re, add_im, ofReal_re, ofReal_im]
      ring]
    positivity
  set F : ℂ → ℂ := fun w ↦ ∫ t in Ioi (0 : ℝ), cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + 1)
  have hc (g : ℂ → ℂ) (hg : Continuous g) :
      Tendsto (fun ε : ℝ ↦ g (z + ε)) (𝓝[>] 0) (𝓝 (g z)) := by
    have h := (show Continuous fun ε : ℝ ↦ g (z + ε) from hg.comp (by fun_prop)).tendsto 0
    simp only [ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  -- dominated convergence for the integral, with the majorant `(1 + t²)⁻¹`
  have hden (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [add_comm]
    exact _root_.Complex.one_add_ofReal_sq_ne_zero t
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun t : ℝ ↦ cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + 1))
      (volume.restrict (Ioi 0)) :=
    (Continuous.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable
  have hFlim : Tendsto (fun ε : ℝ ↦ F (z + ε)) (𝓝[>] 0) (𝓝 (F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun ε ↦ hmeas _) ?_ integrable_inv_one_add_sq.integrableOn
      (Eventually.of_forall fun t ↦ hc (fun w ↦ cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + 1))
        (by fun_prop (disch := exact hden t)))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (norm_cexp_neg_mul_sq_div_sq_add_one_le (hpos ε hε).2.le)
  have hR : Tendsto (fun ε : ℝ ↦ 2 / π * cexp (-(z + ε) ^ 2) * F (z + ε)) (𝓝[>] 0)
      (𝓝 (2 / π * cexp (-z ^ 2) * F z)) :=
    ((hc (fun w ↦ cexp (-w ^ 2)) (by fun_prop)).const_mul _).mul hFlim
  refine tendsto_nhds_unique (hc _ Complex.differentiable_erfc.continuous) (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Complex.erfc_eq_mul_integral_of_re_pos (hpos ε hε).1 (hpos ε hε).2).symm

/-- `|erfc z| ≤ 1` in the closed sector `|ph z| ≤ π/4`. -/
theorem Complex.norm_erfc_le_one {z : ℂ} (hz : |z.im| ≤ z.re) : ‖Complex.erfc z‖ ≤ 1 := by
  have hre : 0 ≤ (z * √2).re := by
    rw [re_mul_ofReal]
    exact mul_nonneg ((abs_nonneg _).trans hz) (Real.sqrt_nonneg 2)
  have hexp : Real.exp (((z * √2).im ^ 2 - (z * √2).re ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, im_mul_ofReal, re_mul_ofReal, mul_pow, mul_pow]
    have hsq : z.im ^ 2 ≤ z.re ^ 2 := sq_le_sq.2 (hz.trans (le_abs_self _))
    have h2 : z.im ^ 2 * √2 ^ 2 ≤ z.re ^ 2 * √2 ^ 2 := by gcongr
    linarith
  have hc : 0 < √(π / 2) := by positivity
  have h := norm_repeatedGaussianIntegral_le 0 hre
  rw [repeatedGaussianIntegral_zero_eq_erfc, repeatedGaussianIntegral_zero_zero, ofReal_re,
    mul_div_cancel_right₀ z (Complex.ofReal_sqrt_ne_zero two_pos), norm_mul, norm_real,
    Real.norm_of_nonneg hc.le, mul_comm] at h
  exact (le_of_mul_le_mul_right h hc).trans hexp

/-- **The scaled form of DLMF 7.7.1**: for real `x > 0` and `|ph w| ≤ π/4`, written as
`|Im w| ≤ Re w`, `∫₀^∞ e^{−w²t²}/(t² + x²) dt = π/(2x) e^{w²x²} erfc(wx)`. -/
theorem integral_cexp_neg_sq_mul_sq_div_sq_add_sq {w : ℂ} (hw : |w.im| ≤ w.re) {x : ℝ}
    (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + x ^ 2) =
      π / (2 * x) * cexp (w ^ 2 * x ^ 2) * Complex.erfc (w * x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hwx : |(w * x).im| ≤ (w * x).re := by
    rw [im_mul_ofReal, re_mul_ofReal, abs_mul, abs_of_pos hx]
    gcongr
  -- the substitution `t = x s`
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + x ^ 2)) 0 hx
  rw [mul_zero, real_smul, ofReal_inv, eq_inv_mul_iff_mul_eq₀ hx0] at hsub
  have hcongr (s : ℝ) : cexp (-w ^ 2 * (x * s : ℝ) ^ 2) / ((x * s : ℝ) ^ 2 + x ^ 2) =
      (x ^ 2 : ℂ)⁻¹ * (cexp (-(w * x) ^ 2 * s ^ 2) / (s ^ 2 + 1)) := by
    push_cast
    rw [show ((x : ℂ) * s) ^ 2 + x ^ 2 = x ^ 2 * (s ^ 2 + 1) by ring, div_mul_eq_div_div_swap,
      div_eq_inv_mul _ ((x : ℂ) ^ 2)]
    ring_nf
  have hE : cexp (w ^ 2 * x ^ 2) * cexp (-(w * x) ^ 2) = 1 := by
    rw [← Complex.exp_add, mul_pow, add_neg_cancel, Complex.exp_zero]
  rw [← hsub, Complex.erfc_eq_mul_integral hwx]
  simp only [hcongr, integral_const_mul]
  generalize ∫ s in Ioi (0 : ℝ), cexp (-(w * x) ^ 2 * s ^ 2) / (s ^ 2 + 1) = A
  generalize cexp (w ^ 2 * x ^ 2) = E at *
  generalize cexp (-(w * x) ^ 2) = F at *
  field_simp
  linear_combination -A * hE

end TauCeti
