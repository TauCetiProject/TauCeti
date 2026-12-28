/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Image
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Real-line integrals for the incomplete Gamma functions

This file proves integrals over `(0, ∞)` for the incomplete Gamma functions (DLMF §8.6(i)).

For the upper function: the Laplace form of DLMF 8.6.4,
`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`, on the right half-plane, and the
double exponential form `Γ(a, z) = z^a ∫₀^∞ e^{at − z e^t} dt`, which is the integral
`Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt` after an exponential substitution.

For the lower function, at every complex `z`: the double exponential form
`γ(a, z) = z^a ∫₀^∞ e^{−at − z e^{−t}} dt`, and an integral of the Bessel function of order `a`,
`γ(a, z) = z^{a/2} ∫₀^∞ e^{−t} t^{a/2−1} J_a(2√(zt)) dt`. The last one is the Laplace transform that
adds the upper parameter `a` to `₀F₁(; a + 1; ·)`, which gives Kummer's function
`₁F₁(a; a + 1; ·)`.

## Main results

* `Complex.upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral`: DLMF 8.6.4 for `Re a < 1`
  and `Re z > 0`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one`:
  `Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt` for `Re z > 0`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_integral_exp`: DLMF 8.6.7 for `Re z > 0`.
* `Complex.lowerIncompleteGamma_eq_cpow_mul_integral_exp`: DLMF 8.6.3 for `Re a > 0`.
* `Complex.lowerIncompleteGamma_eq_cpow_mul_integral_besselJ`: DLMF 8.6.2 for `Re a > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.6(i), 8.6.2–8.6.4 and 8.6.7,
  <https://dlmf.nist.gov/8.6.i>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (11.10), p. 279.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- For `Re p > 0` and `Re z > 0`, `(t, v) ↦ t^{p−1} e^{−zt} e^{−(1 + t)v}` is integrable on
`(0, ∞) × (0, ∞)`. -/
private theorem integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul {p z : ℂ} (hp : 0 < p.re)
    (hz : 0 < z.re) :
    Integrable (Function.uncurry fun t v : ℝ =>
        (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  -- dominate by the product `‖t^{p−1} e^{−zt}‖ e^{−v}`
  have hg := ((integrableOn_cpow_mul_exp_neg_mul_Ioi hp hz).norm).mul_prod
    (integrableOn_exp_neg_Ioi 0)
  rw [Measure.prod_restrict] at hg ⊢
  refine hg.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    fun x hx => ?_)
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    have hx1 : ((x.1 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) (by fun_prop)
    exact (continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).cpow
      continuousAt_const hx1
  · obtain ⟨ht, hv⟩ := hx
    simp only [mem_Ioi] at ht hv
    simp only [Function.uncurry, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_re, mul_re, add_re, one_re, ofReal_re, add_im, one_im, ofReal_im,
      add_zero, mul_zero, sub_zero]
    nlinarith

/-- **DLMF 8.6.4** on the right half-plane: for `Re a < 1` and `Re z > 0`,
`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`. -/
theorem upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral {a z : ℂ} (ha : a.re < 1)
    (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      cexp (-z) / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(z * t)) / (1 + t) := by
  -- Write `1/(1 + t) = ∫₀^∞ e^{−(1 + t)v} dv`, exchange the order of integration, and recognize
  -- `Γ(1 − a) ∫₀^∞ (z + v)^{a−1} e^{−v} dv` as the ray integral of `Γ(a, z)`.
  obtain ⟨p, rfl⟩ : ∃ p, a = 1 - p := ⟨1 - a, (sub_sub_cancel 1 a).symm⟩
  have hp : 0 < p.re := by
    rw [sub_re, one_re] at ha
    linarith
  rw [sub_sub_cancel, neg_sub]
  set F : ℝ → ℝ → ℂ := fun t v => (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v))
    with hF
  have hinv (t : ℝ) (ht : 0 ≤ t) :
      ∫ v in Ioi (0 : ℝ), cexp (-((1 + t) * v)) = (1 + (t : ℂ))⁻¹ := by
    have h := integral_exp_mul_complex_Ioi (a := -(1 + (t : ℂ))) (by simp; linarith) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
    rw [h, neg_div, div_neg, neg_neg, one_div]
  -- the inner integral in `t` is the Gamma integral with rate `z + v`
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫ t in Ioi (0 : ℝ), F t v = cexp (-(v : ℂ)) * (Gamma p * (z + v) ^ (-p)) := by
    have hzv : 0 < (z + v).re := by simp only [add_re, ofReal_re]; linarith
    rw [← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hp hzv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hF]
    rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have key : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) =
      Gamma p * ∫ v in Ioi (0 : ℝ), (z + v) ^ (-p) * cexp (-(v : ℂ)) :=
    calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t)
        = ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F t v := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp only [hF]
          rw [integral_const_mul, hinv t (le_of_lt ht), div_eq_mul_inv]
      _ = ∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t v := integral_integral_swap
            (integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul hp hz)
      _ = ∫ v in Ioi (0 : ℝ), Gamma p * ((z + v) ^ (-p) * cexp (-(v : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
          rw [hinner v hv]
          ring
      _ = Gamma p * ∫ v in Ioi (0 : ℝ), (z + v) ^ (-p) * cexp (-(v : ℂ)) :=
          integral_const_mul _ _
  rw [upperIncompleteGamma_def, sub_sub_cancel_left, key]
  field_simp [Gamma_ne_zero_of_re_pos hp]

/-- For `Re z > 0`, `Γ(a, z) = z^a ∫₁^∞ e^{−zt} t^{a−1} dt`: the integral of DLMF 8.2.2 along the
ray from `z` in the direction of `z`. -/
theorem upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      z ^ a * ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (a - 1) := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma a (Or.inl hz)
  rw [kummerLaplace_eq_integral_of_re_pos 0 (a - 1) hz] at h
  -- substitute `t = s + 1`, which maps `(0, ∞)` onto `(1, ∞)`
  have hshift : ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (a - 1) =
      cexp (-z) * ∫ s in Ioi (0 : ℝ), cexp (-z * s) * (s : ℂ) ^ 0 * (1 + (s : ℂ)) ^ (a - 1) := by
    rw [← zero_add (1 : ℝ), ← TauCeti.integral_comp_add_right_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [pow_zero, mul_one, ofReal_add, ofReal_one, add_comm _ (1 : ℂ)]
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  have hz0 : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero (Or.inl hz)]
  rw [hshift, h, cpow_neg, Complex.exp_neg]
  field_simp

/-- **DLMF 8.6.7**: for `Re z > 0`, `Γ(a, z) = z^a ∫₀^∞ e^{at − z e^t} dt`. -/
theorem upperIncompleteGamma_eq_cpow_mul_integral_exp (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z = z ^ a * ∫ t in Ioi (0 : ℝ), cexp (a * t - z * cexp t) := by
  -- substitute `u = e^t` in `Γ(a, z) = z^a ∫₁^∞ e^{−zu} u^{a−1} du`
  rw [upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one a hz, ← Real.exp_zero,
    ← integral_comp_exp_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [real_smul, TauCeti.ofReal_exp_cpow]
  rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

/-- **DLMF 8.6.3**: for `Re a > 0` and every `z`, `γ(a, z) = z^a ∫₀^∞ e^{−at − z e^{−t}} dt`. -/
theorem lowerIncompleteGamma_eq_cpow_mul_integral_exp {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    lowerIncompleteGamma a z =
      z ^ a * ∫ t in Ioi (0 : ℝ), cexp (-(a * t) - z * cexp (-t)) := by
  -- substitute `s = e^{−t}` in `γ(a, z) = z^a ∫₀¹ s^{a−1} e^{−zs} ds`
  have himg := Real.image_exp_neg_Ioi 0
  rw [neg_zero, Real.exp_zero] at himg
  rw [lowerIncompleteGamma_eq_integral ha, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun x _ y _ hxy => neg_injective (Real.exp_injective hxy))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [mul_neg_one, abs_neg, Real.abs_exp, real_smul, TauCeti.ofReal_exp_cpow]
  rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **DLMF 8.6.2**: for `Re a > 0` and every `z`,
`γ(a, z) = z^{a/2} ∫₀^∞ e^{−t} t^{a/2−1} J_a(2√(zt)) dt`, with the principal square root and
principal powers. -/
theorem lowerIncompleteGamma_eq_cpow_mul_integral_besselJ {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    lowerIncompleteGamma a z =
      z ^ (a / 2) * ∫ t in Ioi (0 : ℝ),
        cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  -- the powers of `z` and of `t` combine to `z^a t^{a−1}`
  have hz : z ^ (a / 2) * z ^ (a / 2) = z ^ a := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [ha0]
    · rw [← cpow_add _ _ hz, add_halves]
  have hint : ∫ t in Ioi (0 : ℝ),
        cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) =
      z ^ (a / 2) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * regularizedHGFun 0 {a + 1} (-z * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have hpow : (t : ℂ) ^ (a - 1) = (t : ℂ) ^ (a / 2 - 1) * (t : ℂ) ^ (a / 2) := by
      rw [← cpow_add _ _ ht0]
      ring_nf
    simp only [besselJ_two_mul_cpow_one_div_two, hpow]
    rw [mul_comm z, ofReal_mul_cpow (le_of_lt ht), neg_mul, mul_comm z, ofReal_exp, ofReal_neg]
    ring
  have hL := regularizedHGFun_cons_eq_laplace (a₀ := a) (a := 0) (b := {a + 1}) (z := -z)
    (by simp) ha (by simp)
  rw [hint, ← mul_assoc, hz, lowerIncompleteGamma_def, regularizedGamma_def,
    tricomiIncompleteGamma_eq_regularizedHGFun, ← Multiset.cons_zero, hL]
  have hG := Gamma_ne_zero_of_re_pos ha
  field_simp

end Complex
