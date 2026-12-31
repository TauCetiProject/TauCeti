/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Erf.NormBounds
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace and Fourier transforms of the error functions

This file evaluates the integrals over `(0, ∞)` of exponentials against the complex error
functions `erf` and `erfc` in DLMF §7.14(i). The transforms are stated with `TauCeti.HasLaplace`,
so each one includes the absolute convergence of the integral. It also evaluates the Laplace
transform of `1/√(t + z²)`, DLMF 7.7.4, whose value is an `erfc`.

Two families of transforms of `erf` and `erfc` are treated.

* **Linear argument.** For `|ph b| ≤ π/4` the transform of `erfc (bt)` at `s ≠ 0` is
  `(1 − e^{s²/(4b²)} erfc (s/(2b))) / s`. On imaginary `s` this is the Fourier transform DLMF
  7.14.1, where Dawson's integral appears, and subtracting it from the transform `1/s` of `1` gives
  that of `erf (bt)`, DLMF 7.14.2. The boundary rays `|ph b| = π/4` are included for `Re s > 0`;
  there `erf (bt)` is a combination of Fresnel integrals.
* **Square-root argument.** The transform of `erfc (α √t + κ / √t)` at `s` is
  `e^{−2κ(α + β)} / (β (α + β))` with `β = √(α² + s)`. With `α = ±√a` this is DLMF 7.14.4 and
  7.14.4_5, and `κ = 0` gives the transform of `erf √(bt)`, DLMF 7.14.3.

In both cases the integrand has an explicit primitive in terms of `erfc`, found by completing the
square, and the bound `|erfc z| ≤ e^{−Re z²}` for `Re z ≥ 0` controls its limits. When the
primitive degenerates, at `s = 0`, the value follows by continuity in `s`.

The sector `|ph b| ≤ π/4` is written `|Im b| ≤ Re b`, and the open sector `|Im b| < Re b`.

## Main results

* `TauCeti.hasLaplace_erfc_mul`, `TauCeti.hasLaplace_erfc_mul_at_zero`: the transform of
  `erfc (bt)`.
* `TauCeti.integral_cexp_two_mul_I_mul_erfc`: DLMF 7.14.1.
* `TauCeti.hasLaplace_erf_mul`: DLMF 7.14.2.
* `TauCeti.hasLaplace_erf_sqrt`, `TauCeti.hasLaplace_erf_sqrt_of_re_nonneg`: DLMF 7.14.3.
* `TauCeti.hasLaplace_erfc_mul_sqrt_add_div_sqrt`: the transform of `erfc (α √t + κ / √t)`.
* `TauCeti.hasLaplace_erfc_sqrt_add_sqrt_div`: DLMF 7.14.4.
* `TauCeti.hasLaplace_erfc_neg_sqrt_add_sqrt_div`: DLMF 7.14.4_5.
* `TauCeti.Real.integral_erfc_mul`: `∫₀^∞ erfc (bt) dt = 1/(b√π)` for real `b > 0`.
* `TauCeti.hasLaplace_one_div_sqrt_add_sq`: DLMF 7.7.4, for `Re a > 0` and `Re z > 0`,
  `∫₀^∞ e^{−at} / √(t + z²) dt = (√π/√a) e^{az²} erfc (√a z)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.14(i)](https://dlmf.nist.gov/7.14.i),
  7.14.1–7.14.4_5, and [§7.7(i)](https://dlmf.nist.gov/7.7.i), 7.7.4.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Preliminaries -/

private theorem sq_re_nonneg {z : ℂ} (hz : |z.im| ≤ z.re) : 0 ≤ (z ^ 2).re :=
  (sq_re_nonneg_iff ((abs_nonneg _).trans hz)).2 hz

private theorem sq_re_pos {z : ℂ} (hz : |z.im| < z.re) : 0 < (z ^ 2).re :=
  (sq_re_pos_iff ((abs_nonneg _).trans hz.le)).2 hz

/-! ### The transform of `erfc (bt)` -/

section Linear

variable {b s : ℂ}

/-- Completing the square: `e^{−st − b²t²}` decays exponentially. -/
private theorem exists_exp_sub_le (hb : |b.im| ≤ b.re) (hbs : |b.im| < b.re ∨ 0 < s.re) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t →
      Real.exp (-(s.re * t) - (b ^ 2).re * t ^ 2) ≤ C * Real.exp (-(c * t)) := by
  rcases hbs with hb' | hs
  · have hB := sq_re_pos hb'
    refine ⟨Real.exp ((1 - s.re) ^ 2 / (4 * (b ^ 2).re)), 1, one_pos, fun t _ ↦ ?_⟩
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (b ^ 2).re * t - (1 - s.re))]
  · refine ⟨1, s.re, hs, fun t _ ↦ ?_⟩
    rw [one_mul, Real.exp_le_exp]
    nlinarith [mul_nonneg (sq_re_nonneg hb) (sq_nonneg t)]

private theorem norm_cexp_mul_erfc_le (hb : |b.im| ≤ b.re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-s * t) * Complex.erfc (b * t)‖ ≤ Real.exp (-(s.re * t) - (b ^ 2).re * t ^ 2) := by
  have h := Complex.norm_erfc_le_exp_neg_sq_re (z := b * t)
    (by rw [re_mul_ofReal]; exact mul_nonneg ((abs_nonneg _).trans hb) ht.le)
  rw [mul_pow, ← ofReal_pow, re_mul_ofReal] at h
  rw [norm_mul, neg_mul, Complex.norm_exp_neg_mul_ofReal, sub_eq_add_neg, Real.exp_add]
  gcongr

private theorem integrableOn_cexp_mul_erfc (hb : |b.im| ≤ b.re)
    (hbs : |b.im| < b.re ∨ 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • Complex.erfc (b * t)) (Ioi 0) := by
  obtain ⟨C, c, hc, hC⟩ := exists_exp_sub_le hb hbs
  have hcont : Continuous fun t : ℝ ↦ cexp (-s * t) * Complex.erfc (b * t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ cexp (-s * t)).mul
      (Complex.differentiable_erfc.continuous.comp (by fun_prop))
  exact integrableOn_Ioi_of_norm_le_mul_exp_neg_mul hc hcont.aestronglyMeasurable fun t ht ↦
    (norm_cexp_mul_erfc_le hb ht).trans (hC t ht)

private theorem hasDerivAt_erfc_mul_add (b d : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.erfc (b * t + d))
      (-(2 / √π * cexp (-(b * t + d) ^ 2)) * b) t := by
  have h : HasDerivAt (fun z : ℂ ↦ b * z + d) b (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul b).add_const d
  exact ((Complex.hasDerivAt_erfc _).comp (t : ℂ) h).comp_ofReal

/-- `e^{s²/(4b²)} e^{−(bt + s/(2b))²} = e^{−st} e^{−(bt)²}`. -/
private theorem cexp_mul_cexp_neg_add_sq (hb0 : b ≠ 0) (s t : ℂ) :
    cexp (s ^ 2 / (4 * b ^ 2)) * cexp (-(b * t + s / (2 * b)) ^ 2) =
      cexp (-s * t) * cexp (-(b * t) ^ 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- A primitive of `t ↦ e^{−st} erfc (bt)` for `s ≠ 0`. -/
private def erfcMulPrimitive (b s : ℂ) (t : ℝ) : ℂ :=
  (cexp (s ^ 2 / (4 * b ^ 2)) * Complex.erfc (b * t + s / (2 * b)) -
    cexp (-s * t) * Complex.erfc (b * t)) / s

private theorem hasDerivAt_erfcMulPrimitive (hb0 : b ≠ 0) (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (erfcMulPrimitive b s) (cexp (-s * t) * Complex.erfc (b * t)) t := by
  have h0 := hasDerivAt_erfc_mul_add b 0 t
  simp only [add_zero] at h0
  refine ((((hasDerivAt_erfc_mul_add b (s / (2 * b)) t).const_mul _).sub
    ((Complex.hasDerivAt_exp_mul_ofReal (-s) t).mul h0)).div_const s).congr_deriv ?_
  rw [div_eq_iff hs]
  linear_combination (-(2 / (√π : ℂ)) * b) * cexp_mul_cexp_neg_add_sq hb0 s t

private theorem tendsto_erfcMulPrimitive_atTop (hb : |b.im| ≤ b.re) (hb0 : b ≠ 0)
    (hbs : |b.im| < b.re ∨ 0 < s.re) : Tendsto (erfcMulPrimitive b s) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hC⟩ := exists_exp_sub_le hb hbs
  have hre : Tendsto (fun t : ℝ ↦ (b * t + s / (2 * b)).re) atTop atTop := by
    simp only [add_re, re_mul_ofReal]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop (re_pos_of_abs_im_le_re hb hb0))
  have h1 : Tendsto (fun t : ℝ ↦ cexp (s ^ 2 / (4 * b ^ 2)) *
      Complex.erfc (b * t + s / (2 * b))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_const_mul_exp_neg_mul_atTop C hc)
    filter_upwards [hre.eventually_ge_atTop 0, eventually_gt_atTop 0] with t ht0 ht
    refine le_trans ?_ (hC t ht)
    calc ‖cexp (s ^ 2 / (4 * b ^ 2)) * Complex.erfc (b * t + s / (2 * b))‖
        ≤ ‖cexp (s ^ 2 / (4 * b ^ 2)) * cexp (-(b * t + s / (2 * b)) ^ 2)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_exp (-_), neg_re]
          gcongr
          exact Complex.norm_erfc_le_exp_neg_sq_re ht0
      _ = _ := by
          rw [cexp_mul_cexp_neg_add_sq hb0, norm_mul, neg_mul, Complex.norm_exp_neg_mul_ofReal,
            mul_pow, ← neg_mul (b ^ 2), norm_cexp_neg_mul_sq, ← Real.exp_add, neg_mul,
            ← sub_eq_add_neg]
  have h2 : Tendsto (fun t : ℝ ↦ cexp (-s * t) * Complex.erfc (b * t)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht ↦
      (norm_cexp_mul_erfc_le hb ht).trans (hC t ht)) (Real.tendsto_const_mul_exp_neg_mul_atTop C hc)
  exact ((h1.sub h2).div_const s).trans_eq (by simp)

/-- **The Laplace transform of `erfc (bt)`.** For `|ph b| ≤ π/4`, `b ≠ 0` and `s ≠ 0` it is
`(1 − e^{s²/(4b²)} erfc (s/(2b))) / s`. If `|ph b| < π/4` this holds for every `s ≠ 0`; on the
boundary rays `|ph b| = π/4` it is asserted for `Re s > 0`. The value at `s = 0` is
`TauCeti.hasLaplace_erfc_mul_at_zero`. -/
theorem hasLaplace_erfc_mul (hb : |b.im| ≤ b.re) (hb0 : b ≠ 0) (hs : s ≠ 0)
    (hbs : |b.im| < b.re ∨ 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (b * t)) s
      ((1 - cexp (s ^ 2 / (4 * b ^ 2)) * Complex.erfc (s / (2 * b))) / s) := by
  have hint := integrableOn_cexp_mul_erfc hb hbs
  refine HasLaplace.intro hint ?_
  simp only [smul_eq_mul] at hint ⊢
  have hderiv := hasDerivAt_erfcMulPrimitive hb0 hs
  rw [integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT (fun t _ ↦ hderiv t) hint
    ((hderiv 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_erfcMulPrimitive_atTop hb hb0 hbs)]
  simp only [erfcMulPrimitive, ofReal_zero, mul_zero, zero_add, Complex.exp_zero,
    Complex.erfc_zero, one_mul]
  ring

/-- **The integral of `erfc (bt)`**: for `|ph b| < π/4`, `∫₀^∞ erfc (bt) dt = 1/(b√π)`, with
absolute convergence. This is the limiting case `a = 0` of DLMF 7.14.1, stated as the value at `0`
of the Laplace transform `TauCeti.hasLaplace_erfc_mul`. -/
theorem hasLaplace_erfc_mul_at_zero (hb : |b.im| < b.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (b * t)) 0 (1 / (b * √π)) := by
  have hb0 : b ≠ 0 := ne_zero_of_re_pos ((abs_nonneg _).trans_lt hb)
  refine (integrableOn_cexp_mul_erfc (s := -1) hb.le (Or.inl hb)).hasLaplace.of_tendsto (by simp)
    (eventually_mem_nhdsWithin.mono fun z hz ↦ hasLaplace_erfc_mul hb.le hb0 hz (Or.inl hb)) ?_
  -- the limit is a difference quotient at `0`
  have hd : HasDerivAt (fun z : ℂ ↦ cexp (z ^ 2 / (4 * b ^ 2)) * Complex.erfc (z / (2 * b)))
      (-(1 / (b * √π))) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ cexp (z ^ 2 / (4 * b ^ 2))) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).div_const (4 * b ^ 2)).cexp
    have h2 := (Complex.hasDerivAt_erfc (0 / (2 * b))).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).div_const (2 * b))
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_div, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Complex.exp_zero, mul_one, one_mul]
    field_simp
  refine (hasDerivAt_iff_tendsto_slope.1 hd).neg.congr' ?_ |>.trans_eq (by rw [neg_neg])
  filter_upwards with z
  simp only [slope_def_field, sub_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Complex.exp_zero, Complex.erfc_zero, mul_one]
  ring

/-- For real `b > 0`, `∫₀^∞ erfc (bt) dt = 1/(b√π)`; in particular `∫₀^∞ erfc t dt = 1/√π`. -/
theorem Real.integral_erfc_mul {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.erfc (b * t) = 1 / (b * √π) := by
  have h := (hasLaplace_erfc_mul_at_zero (b := b) (by simpa using hb)).integral_eq
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul, ← ofReal_mul, Complex.erfc_ofReal]
    at h
  exact_mod_cast h

/-- **DLMF 7.14.2**, the Laplace transform of `erf (bt)`: for `Re s > 0` and `|ph b| ≤ π/4`,
`b ≠ 0`, it is `e^{s²/(4b²)} erfc (s/(2b)) / s`. DLMF states the open sector `|ph b| < π/4`; the
boundary rays, where `erf (bt)` stays bounded, give the transforms of the Fresnel integrals. -/
theorem hasLaplace_erf_mul (hb : |b.im| ≤ b.re) (hb0 : b ≠ 0) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erf (b * t)) s
      (cexp (s ^ 2 / (4 * b ^ 2)) * Complex.erfc (s / (2 * b)) / s) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have h := (hasLaplace_one hs).fun_sub (hasLaplace_erfc_mul hb hb0 hs0 (Or.inr hs))
  simp only [Complex.erfc_def (b * _), sub_sub_cancel] at h
  convert h using 1
  field_simp
  ring

/-- **DLMF 7.14.1**, the Fourier transform of `erfc (bt)`: for `|ph b| < π/4` and complex `a ≠ 0`,
`∫₀^∞ e^{2iat} erfc (bt) dt = F(a/b)/(a√π) + (i/(2a)) (1 − e^{−(a/b)²})`, with Dawson's
integral `F`. The limiting case `a = 0` is `TauCeti.hasLaplace_erfc_mul_at_zero`. -/
theorem integral_cexp_two_mul_I_mul_erfc {a : ℂ} (hb : |b.im| < b.re) (ha : a ≠ 0) :
    ∫ t in Ioi (0 : ℝ), cexp (2 * I * a * t) * Complex.erfc (b * t) =
      1 / (a * √π) * dawson (a / b) + I / (2 * a) * (1 - cexp (-(a / b) ^ 2)) := by
  have hb0 : b ≠ 0 := ne_zero_of_re_pos ((abs_nonneg _).trans_lt hb)
  have hs : -(2 * I * a) ≠ 0 := by simp [ha]
  have h := (hasLaplace_erfc_mul hb.le hb0 hs (Or.inl hb)).integral_eq
  simp only [neg_neg, smul_eq_mul] at h
  have h1 : (-(2 * I * a)) ^ 2 / (4 * b ^ 2) = -(a / b) ^ 2 := by
    field_simp
    linear_combination 4 * I_sq
  have h2 : -(2 * I * a) / (2 * b) = -I * (a / b) := by
    field_simp
  rw [h, h1, h2, ← faddeeva_def, dawson_eq_faddeeva]
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  field_simp
  linear_combination (faddeeva (a / b) - 1) * I_sq

end Linear

/-! ### The transform of `erfc (α √t + κ / √t)` -/

section Sqrt

variable {α β κ s : ℂ}

private theorem add_div_sqrt_sq (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    (γ * √t + κ / √t) ^ 2 = γ ^ 2 * t + 2 * (γ * κ) + κ ^ 2 / t := by
  have h0 : (√t : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero ht
  have h2 : (√t : ℂ) ^ 2 = t := Complex.sq_ofReal_sqrt ht.le
  rw [← h2]
  field_simp
  ring

private theorem re_add_div_sqrt_sq (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    ((γ * √t + κ / √t) ^ 2).re = (γ ^ 2).re * t + 2 * (γ * κ).re + (κ ^ 2).re / t := by
  rw [add_div_sqrt_sq γ κ ht, add_re, add_re, re_mul_ofReal, div_ofReal_re,
    show (2 : ℂ) = (2 : ℝ) by norm_num, re_ofReal_mul]

private theorem hasDerivAt_erfc_add_div_sqrt (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ Complex.erfc (γ * √t + κ / √t))
      (-((γ - κ / t) / (√π * √t) *
        (cexp (-(2 * (γ * κ))) * cexp (-(γ ^ 2 * t) - κ ^ 2 / t)))) t := by
  have h0 : (√t : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero ht
  have h2 : (√t : ℂ) ^ 2 = t := Complex.sq_ofReal_sqrt ht.le
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hr := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have hu := (hr.const_mul γ).add (hr.fun_inv h0 |>.const_mul κ)
  simp only [← div_eq_mul_inv] at hu
  refine ((Complex.hasDerivAt_erfc _).comp t hu).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [show -(γ * (√t : ℂ) + κ / √t) ^ 2 = -(2 * (γ * κ)) + (-(γ ^ 2 * t) - κ ^ 2 / t) by
    rw [add_div_sqrt_sq γ κ ht]; ring, Complex.exp_add]
  rw [← h2]
  push_cast
  field_simp
  ring

/-- `erfc (γ √t + κ / √t) → 0` as `t → ∞`, if `γ ≠ 0` and `|ph γ| ≤ π/4`. -/
private theorem tendsto_erfc_add_div_sqrt_atTop {γ : ℂ} (κ : ℂ) (hγ : |γ.im| ≤ γ.re)
    (hγ0 : γ ≠ 0) :
    Tendsto (fun t : ℝ ↦ Complex.erfc (γ * √t + κ / √t)) atTop (𝓝 0) :=
  (Complex.tendsto_erfc_mul_add_div_atTop hγ hγ0 κ).comp Real.tendsto_sqrt_atTop

/-- `erfc (γ √t + κ / √t) → 0` as `t → 0+`, if `κ ≠ 0` and `|ph κ| ≤ π/4`. -/
private theorem tendsto_erfc_add_div_sqrt_nhdsGT (γ : ℂ) (hκ : |κ.im| ≤ κ.re) (hκ0 : κ ≠ 0) :
    Tendsto (fun t : ℝ ↦ Complex.erfc (γ * √t + κ / √t)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_erfc_add_div_sqrt_atTop γ hκ hκ0).comp tendsto_inv_nhdsGT_zero).congr
    fun t ↦ ?_
  simp only [Function.comp_apply, Real.sqrt_inv, ofReal_inv, div_inv_eq_mul]
  rw [add_comm, div_eq_mul_inv κ]

/-- The Laplace integrand of `erfc (α √t + κ / √t)` decays exponentially. -/
private theorem exists_norm_cexp_mul_erfc_add_div_sqrt_le (hκ : |κ.im| ≤ κ.re)
    (hs : 0 < (α ^ 2 + s).re) (hα : 0 ≤ α.re ∨ 0 < s.re) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t →
      ‖cexp (-s * t) * Complex.erfc (α * √t + κ / √t)‖ ≤ C * Real.exp (-(c * t)) := by
  have hexp (t : ℝ) (ht : 0 < t) : Real.exp (-(s.re * t)) *
      Real.exp (-((α * √t + κ / √t) ^ 2).re) ≤
        Real.exp (-(2 * (α * κ).re)) * Real.exp (-((α ^ 2 + s).re * t)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, re_add_div_sqrt_sq α κ ht, add_re]
    linarith [div_nonneg (sq_re_nonneg hκ) ht.le]
  rcases hα with hα | hs'
  · refine ⟨_, _, hs, fun t ht ↦ le_trans ?_ (hexp t ht)⟩
    rw [norm_mul, neg_mul, Complex.norm_exp_neg_mul_ofReal]
    gcongr
    refine Complex.norm_erfc_le_exp_neg_sq_re ?_
    rw [add_re, re_mul_ofReal, div_ofReal_re]
    have := (abs_nonneg _).trans hκ
    positivity
  · refine ⟨2 + Real.exp (-(2 * (α * κ).re)), min s.re (α ^ 2 + s).re, lt_min hs' hs,
      fun t ht ↦ ?_⟩
    rw [norm_mul, neg_mul, Complex.norm_exp_neg_mul_ofReal]
    calc Real.exp (-(s.re * t)) * ‖Complex.erfc (α * √t + κ / √t)‖
        ≤ Real.exp (-(s.re * t)) * (2 + Real.exp (-((α * √t + κ / √t) ^ 2).re)) := by
          gcongr
          exact Complex.norm_erfc_le_two_add_exp_neg_sq_re _
      _ ≤ 2 * Real.exp (-(s.re * t)) +
          Real.exp (-(2 * (α * κ).re)) * Real.exp (-((α ^ 2 + s).re * t)) := by
          linarith [hexp t ht]
      _ ≤ _ := by
          rw [add_mul]
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _

private theorem integrableOn_cexp_mul_erfc_add_div_sqrt (hκ : |κ.im| ≤ κ.re)
    (hs : 0 < (α ^ 2 + s).re) (hα : 0 ≤ α.re ∨ 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • Complex.erfc (α * √t + κ / √t)) (Ioi 0) := by
  obtain ⟨C, c, hc, hC⟩ := exists_norm_cexp_mul_erfc_add_div_sqrt_le hκ hs hα
  refine integrableOn_Ioi_of_norm_le_mul_exp_neg_mul hc
    (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) hC
  refine ContinuousOn.mul (by fun_prop) (Complex.differentiable_erfc.continuous.comp_continuousOn
    (ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)))
  exact fun t ht ↦ Complex.ofReal_sqrt_ne_zero ht

/-- A primitive of `t ↦ e^{−st} erfc (α √t + κ / √t)` for `s ≠ 0`, where `β² = α² + s`. -/
private def erfcSqrtPrimitive (α β κ s : ℂ) (t : ℝ) : ℂ :=
  (cexp (-(2 * (α * κ))) *
      ((α + β) / (2 * β) * cexp (2 * (β * κ)) * Complex.erfc (β * √t + κ / √t) +
        (α - β) / (2 * β) * cexp (-(2 * (β * κ))) * Complex.erfc (β * √t + -κ / √t)) -
    cexp (-s * t) * Complex.erfc (α * √t + κ / √t)) / s

private theorem hasDerivAt_erfcSqrtPrimitive (hβ0 : β ≠ 0) (hβs : β ^ 2 = α ^ 2 + s) (hs : s ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (erfcSqrtPrimitive α β κ s)
      (cexp (-s * t) * Complex.erfc (α * √t + κ / √t)) t := by
  refine (((((hasDerivAt_erfc_add_div_sqrt β κ ht).const_mul _).add
    ((hasDerivAt_erfc_add_div_sqrt β (-κ) ht).const_mul _)).const_mul _).sub
      ((Complex.hasDerivAt_exp_mul_ofReal (-s) t).mul (hasDerivAt_erfc_add_div_sqrt α κ ht))
        |>.div_const s).congr_deriv ?_
  have hBB : cexp (2 * (β * κ)) * cexp (-(2 * (β * κ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hX : cexp (-s * t) * cexp (-(α ^ 2 * t) - κ ^ 2 / t) =
      cexp (-(β ^ 2 * t) - κ ^ 2 / t) := by
    rw [← Complex.exp_add, hβs]
    congr 1
    ring
  rw [neg_sq, show -(2 * (β * -κ)) = 2 * (β * κ) by ring, ← hX, div_eq_iff hs]
  generalize cexp (2 * (β * κ)) = B at *
  generalize cexp (-(2 * (β * κ))) = B' at *
  generalize cexp (-(2 * (α * κ))) = A
  generalize cexp (-(α ^ 2 * t) - κ ^ 2 / t) = Y
  generalize cexp (-s * t) = X
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hr0 : (√t : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero ht
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  field_simp
  linear_combination (-(2 * β * (α * t - κ)) * A * X * Y) * hBB

private theorem tendsto_erfcSqrtPrimitive_nhdsGT (hκ : |κ.im| ≤ κ.re) (hβ0 : β ≠ 0)
    (hs' : s = (β - α) * (α + β)) (hs : s ≠ 0) :
    Tendsto (erfcSqrtPrimitive α β κ s) (𝓝[>] 0)
      (𝓝 (-(cexp (-(2 * κ * (α + β))) / (β * (α + β))))) := by
  obtain ⟨hβα, hαβ⟩ := mul_ne_zero_iff.1 (hs' ▸ hs)
  have hexp0 : Tendsto (fun t : ℝ ↦ cexp (-s * t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun t : ℝ ↦ cexp (-s * t) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases eq_or_ne κ 0 with rfl | hκ0
  · have h (γ : ℂ) : Tendsto (fun t : ℝ ↦ Complex.erfc (γ * √t)) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun t : ℝ ↦ Complex.erfc (γ * √t) :=
        Complex.differentiable_erfc.continuous.comp (by fun_prop)
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [funext_iff.2 fun t ↦ erfcSqrtPrimitive.eq_def α β 0 s t, neg_zero, zero_div,
      add_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul]
    refine ((((h β).const_mul _).add ((h β).const_mul _)).sub (hexp0.mul (h α))
      |>.div_const s).trans_eq ?_
    congr 1
    rw [hs']
    field_simp
    ring
  · have h1 := tendsto_erfc_add_div_sqrt_nhdsGT β hκ hκ0
    have h2 : Tendsto (fun t : ℝ ↦ Complex.erfc (β * √t + -κ / √t)) (𝓝[>] 0) (𝓝 2) := by
      have h := (tendsto_erfc_add_div_sqrt_nhdsGT (-β) hκ hκ0).const_sub 2
      rw [sub_zero] at h
      refine h.congr fun t ↦ ?_
      rw [← Complex.erfc_neg]
      congr 1
      ring
    refine ((((h1.const_mul _).add (h2.const_mul _)).const_mul _).sub
      (hexp0.mul (tendsto_erfc_add_div_sqrt_nhdsGT α hκ hκ0)) |>.div_const s).trans_eq ?_
    congr 1
    rw [show -(2 * κ * (α + β)) = -(2 * (α * κ)) + -(2 * (β * κ)) by ring, Complex.exp_add, hs']
    field_simp
    ring

/-- The transform of `erfc (α √t + κ / √t)` at `s ≠ 0`, with `β² = α² + s` and `|ph β| < π/4`. -/
private theorem hasLaplace_erfc_add_div_sqrt_of_ne_zero (hκ : |κ.im| ≤ κ.re)
    (hβ : |β.im| < β.re) (hβs : β ^ 2 = α ^ 2 + s) (hs : s ≠ 0) (hα : 0 ≤ α.re ∨ 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (α * √t + κ / √t)) s
      (cexp (-(2 * κ * (α + β))) / (β * (α + β))) := by
  have hs2 : 0 < (α ^ 2 + s).re := hβs ▸ sq_re_pos hβ
  have hβ0 : β ≠ 0 := ne_zero_of_re_pos ((abs_nonneg _).trans_lt hβ)
  have hint := integrableOn_cexp_mul_erfc_add_div_sqrt hκ hs2 hα
  obtain ⟨C, c, hc, hC⟩ := exists_norm_cexp_mul_erfc_add_div_sqrt_le hκ hs2 hα
  have h0 : Tendsto (fun t : ℝ ↦ cexp (-s * t) * Complex.erfc (α * √t + κ / √t)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono hC)
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hc)
  have hlim : Tendsto (erfcSqrtPrimitive α β κ s) atTop (𝓝 0) :=
    ((((((tendsto_erfc_add_div_sqrt_atTop κ hβ.le hβ0).const_mul _).add
      ((tendsto_erfc_add_div_sqrt_atTop (-κ) hβ.le hβ0).const_mul _)).const_mul _).sub
        h0).div_const s).trans_eq (by simp)
  refine HasLaplace.intro hint ?_
  simp only [smul_eq_mul] at hint ⊢
  rw [integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT
    (fun t ht ↦ hasDerivAt_erfcSqrtPrimitive hβ0 hβs hs ht) hint
    (tendsto_erfcSqrtPrimitive_nhdsGT hκ hβ0 (by linear_combination -hβs) hs) hlim, zero_sub,
    neg_neg]

/-- **The Laplace transform of `erfc (α √t + κ / √t)`.** Let `|ph κ| ≤ π/4` or `κ = 0`, let
`Re (α² + s) > 0`, and put `β = √(α² + s)`. If `Re α ≥ 0` or `Re s > 0`, the transform at `s` is
`e^{−2κ(α + β)} / (β (α + β))`. The two alternatives contain DLMF 7.14.4 and 7.14.4_5, where `α`
is the principal root of a complex number and its negative, respectively. -/
theorem hasLaplace_erfc_mul_sqrt_add_div_sqrt (hκ : |κ.im| ≤ κ.re) (hs : 0 < (α ^ 2 + s).re)
    (hα : 0 ≤ α.re ∨ 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (α * √t + κ / √t)) s
      (cexp (-(2 * κ * (α + sqrt (α ^ 2 + s)))) /
        (sqrt (α ^ 2 + s) * (α + sqrt (α ^ 2 + s)))) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · -- the primitive degenerates at `s = 0`; use continuity in `s`
    have hα' : 0 ≤ α.re := by simpa using hα
    rw [add_zero] at hs ⊢
    have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (α ^ 2 + z).re :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hs)
    refine (integrableOn_cexp_mul_erfc_add_div_sqrt (s := (-(α ^ 2).re / 2 : ℝ)) hκ
      (by rw [add_re, ofReal_re]; linarith) (Or.inl hα')).hasLaplace.of_tendsto (F := fun z ↦
        cexp (-(2 * κ * (α + sqrt (α ^ 2 + z)))) /
          (sqrt (α ^ 2 + z) * (α + sqrt (α ^ 2 + z))))
      (by rw [ofReal_re, zero_re]; linarith) ?_ ?_
    · filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
      exact hasLaplace_erfc_add_div_sqrt_of_ne_zero hκ (abs_im_sqrt_lt_re_iff.2 hz) (sq_sqrt _) hz0
        (Or.inl hα')
    · have hsqrt : ContinuousAt (fun z : ℂ ↦ sqrt (α ^ 2 + z)) 0 := by
        have h : ContinuousAt sqrt (α ^ 2 + 0) :=
          continuousAt_sqrt (Or.inl (by rw [add_zero]; exact hs.le))
        exact ContinuousAt.comp (f := fun z : ℂ ↦ α ^ 2 + z) h (by fun_prop)
      have h : ContinuousAt (fun z : ℂ ↦ cexp (-(2 * κ * (α + sqrt (α ^ 2 + z)))) /
          (sqrt (α ^ 2 + z) * (α + sqrt (α ^ 2 + z)))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by
          rw [add_zero]
          exact mul_ne_zero (sqrt_ne_zero_of_re_pos hs) (add_sqrt_ne_zero hα' (Or.inl hs)))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · exact hasLaplace_erfc_add_div_sqrt_of_ne_zero hκ (abs_im_sqrt_lt_re_iff.2 hs) (sq_sqrt _) hs0 hα

variable {a b c : ℂ}

/-- **DLMF 7.14.4**: for `Re b > 0` and `Re c ≥ 0`, with principal square roots,
`∫₀^∞ e^{(a − b)t} erfc (√(at) + √(c/t)) dt = e^{−2(√a √c + √b √c)} / (√b (√a + √b))`, as the
Laplace transform at `b − a`. DLMF assumes `|ph a| < π/2`, under which `√a √c = √(ac)`; in the
present form the formula holds for every complex `a`. -/
theorem hasLaplace_erfc_sqrt_add_sqrt_div (hb : 0 < b.re) (hc : 0 ≤ c.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (sqrt (a * t) + sqrt (c / t))) (b - a)
      (cexp (-(2 * (sqrt a * sqrt c + sqrt b * sqrt c))) / (sqrt b * (sqrt a + sqrt b))) := by
  have h := hasLaplace_erfc_mul_sqrt_add_div_sqrt (α := sqrt a) (s := b - a)
    (abs_im_sqrt_le_re_iff.2 hc) (by simpa using hb) (Or.inl (sqrt_re_nonneg a))
  rw [sq_sqrt, add_sub_cancel] at h
  convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 2
  · ring_nf
  · simp only [sqrt_mul_ofReal a ht.le, sqrt_div_ofReal c ht.le]

/-- **DLMF 7.14.4_5**: for `Re b > 0`, `Re (b − a) > 0` and `Re c ≥ 0`, with principal square
roots, `∫₀^∞ e^{(a − b)t} erfc (−√(at) + √(c/t)) dt = e^{2(√a √c − √b √c)} / (√b (√b − √a))`,
as the Laplace transform at `b − a`. DLMF assumes `|ph a| < π/2` in place of `Re b > 0`, which
follows from it. -/
theorem hasLaplace_erfc_neg_sqrt_add_sqrt_div (hb : 0 < b.re) (hab : 0 < (b - a).re)
    (hc : 0 ≤ c.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erfc (-sqrt (a * t) + sqrt (c / t))) (b - a)
      (cexp (2 * (sqrt a * sqrt c - sqrt b * sqrt c)) / (sqrt b * (sqrt b - sqrt a))) := by
  have h := hasLaplace_erfc_mul_sqrt_add_div_sqrt (α := -sqrt a) (s := b - a)
    (abs_im_sqrt_le_re_iff.2 hc) (by simpa using hb) (Or.inr hab)
  rw [neg_sq, sq_sqrt, add_sub_cancel] at h
  convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 2
  · ring_nf
  · ring
  · simp only [sqrt_mul_ofReal a ht.le, sqrt_div_ofReal c ht.le, neg_mul]

/-- **The Laplace transform of `erf √(bt)`**: for `Re a > 0` and `Re (a + b) > 0`, with principal
square roots, it is `√b / (a √(a + b))` at `a`. For `Re b ≥ 0` this is DLMF 7.14.3, see
`TauCeti.hasLaplace_erf_sqrt_of_re_nonneg`. -/
theorem hasLaplace_erf_sqrt (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    HasLaplace (fun t : ℝ ↦ Complex.erf (sqrt (b * t))) a (sqrt b / (a * sqrt (a + b))) := by
  have h := (hasLaplace_one ha).fun_sub (hasLaplace_erfc_mul_sqrt_add_div_sqrt (α := sqrt b)
    (s := a) (κ := 0) (by simp) (by rwa [sq_sqrt, add_comm]) (Or.inl (sqrt_re_nonneg b)))
  simp only [zero_div, add_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, sq_sqrt,
    Complex.erfc_def, sub_sub_cancel, add_comm b a] at h
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ha
  have h1 : sqrt (a + b) ≠ 0 := sqrt_ne_zero_of_re_pos hab
  have h2 : sqrt b + sqrt (a + b) ≠ 0 := add_sqrt_ne_zero (sqrt_re_nonneg b) (Or.inl hab)
  convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 1
  · field_simp
    linear_combination sq_sqrt b - sq_sqrt (a + b)
  · simp only [sqrt_mul_ofReal b ht.le]

/-- **DLMF 7.14.3**: for `Re a > 0` and `Re b ≥ 0`, with principal square roots,
`∫₀^∞ e^{−at} erf √(bt) dt = √(b/(a + b)) / a`. -/
theorem hasLaplace_erf_sqrt_of_re_nonneg (ha : 0 < a.re) (hb : 0 ≤ b.re) :
    HasLaplace (fun t : ℝ ↦ Complex.erf (sqrt (b * t))) a (sqrt (b / (a + b)) / a) := by
  have hab : 0 < (a + b).re := by rw [add_re]; linarith
  rw [sqrt_div_of_re_nonneg_of_re_pos hb hab, div_div, mul_comm]
  exact hasLaplace_erf_sqrt ha hab

end Sqrt

/-! ### The Laplace transform of `1 / √(t + z²)` -/

section InvSqrt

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
  filter_upwards [eventually_gt_atTop |(z ^ 2).re|] with t ht
  have hw : 0 < ((t : ℂ) + z ^ 2).re := by
    rw [add_re, ofReal_re]
    linarith [neg_abs_le (z ^ 2).re]
  refine (Complex.norm_erfc_le_exp_neg_sq_re ?_).trans_eq ?_
  · rw [← sqrt_mul_of_re_pos ha hw]
    exact sqrt_re_nonneg _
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
  have hre {t : ℝ} (ht : 0 ≤ t) : z.re ≤ (sqrt (t + z ^ 2)).re := by
    have h := sqrt_re_le_sqrt_ofReal_add_re ht (z ^ 2)
    rwa [hzs] at h
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-a * t) • (1 / sqrt (t + z ^ 2))) (Ioi 0) := by
    refine integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (σ := 0) (M := 1 / z.re)
      (ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_) ha
    · have hs : ContinuousAt (fun t : ℝ ↦ sqrt (t + z ^ 2)) t :=
        (differentiableAt_sqrt (hmem ht.le)).continuousAt.comp
          (f := fun t : ℝ ↦ (t : ℂ) + z ^ 2) (by fun_prop)
      exact (continuousAt_const.div hs
        (ne_zero_of_re_pos (hz.trans_le (hre ht.le)))).continuousWithinAt
    · rw [zero_mul, Real.exp_zero, mul_one, norm_div, norm_one]
      gcongr
      exact (hre ht.le).trans (re_le_norm _)
  refine HasLaplace.intro hint ?_
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hasDerivAt_erfc_sqrt_mul_sqrt (ne_zero_of_re_pos ha) (hmem ht)) hint
    ((tendsto_erfc_sqrt_mul_sqrt_atTop ha z).const_mul _), ofReal_zero, zero_add, hzs]
  ring

end InvSqrt

end TauCeti
