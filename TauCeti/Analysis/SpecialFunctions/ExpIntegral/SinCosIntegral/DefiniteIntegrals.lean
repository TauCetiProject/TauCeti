/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.PowerLog
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.LaplaceTransform

/-!
# Definite integrals of the sine and cosine integrals

The Laplace transforms of `Ci` and `si` and the integrals over `(0, ∞)` of their products with
each other and with `cos` and `sin` (DLMF §6.14).

The Laplace transform of `t ↦ Ein(ct)` is `(ln(s + c) − ln s)/s`
(`TauCeti.hasLaplace_expIntegralEin_mul`). Those of `Cin` and `Si` are its combinations at `c = ±i`,
and the transform of the logarithm gives those
of `Ci` and `si`. The other integrals come from explicit antiderivatives, such as
`t Ci(t)² − 2 sin t Ci(t) + Si(2t)` for `Ci(t)²`, and the bounds `|Ci(t)|, |si(t)| ≤ 1/t`.

## Main results

* `TauCeti.hasLaplace_cosIntegral`: `∫₀^∞ e^{−st} Ci(t) dt = −ln(1 + s²)/(2s)` (DLMF 6.14.2).
* `TauCeti.hasLaplace_sinIntegralTail`: `∫₀^∞ e^{−st} si(t) dt = −(arctan s)/s` (DLMF 6.14.3).
* `TauCeti.tendsto_integral_cos_mul_cosIntegral`,
  `TauCeti.tendsto_integral_sin_mul_sinIntegralTail`: the improper integrals
  `∫₀^∞ cos t Ci(t) dt = ∫₀^∞ sin t si(t) dt = −π/4` (DLMF 6.14.5).
* `TauCeti.integral_cosIntegral_sq`, `TauCeti.integral_sinIntegralTail_sq`:
  `∫₀^∞ Ci(t)² dt = ∫₀^∞ si(t)² dt = π/2` (DLMF 6.14.6).
* `TauCeti.integral_cosIntegral_mul_sinIntegralTail`: `∫₀^∞ Ci(t) si(t) dt = ln 2` (DLMF 6.14.7).

## References

* NIST *Digital Library of Mathematical Functions*, §6.14, <https://dlmf.nist.gov/6.14>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, Ex. 3.4, p. 43.

The evaluations follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>). The
statements of DLMF 6.14.2, 6.14.3 and 6.14.5–6.14.7 are those of `cosIntegral_laplace`,
`sinIntegralTail_laplace`, `cosIntegral_fourier_integral`, `trigIntegral_squared_integrals` and
`trigIntegral_product_integral` in `DLMF/ExpIntegrals/ZerosIntegrals.lean`. The antiderivatives
and integrations by parts behind 6.14.5–6.14.7 follow those in
`DLMF/ExpIntegrals/TransformTools/LaplaceAndFourier.lean`
(`tendsto_integral_cos_mul_cosIntegral`, `tendsto_integral_sin_mul_sinIntegralTail`) and
`DLMF/ExpIntegrals/TransformTools/CosIntegralMoments.lean` (`integral_cosIntegral_sq`,
`integral_sinIntegralTail_sq`, `integral_cosIntegral_mul_sinIntegralTail`). There the Laplace
transforms are obtained from those of `E₁`, `cos` and `sin`; here they come from that of `Ein`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Laplace transforms -/

/-- For `Re s > 0`, the function `Cin` has Laplace transform `(ln(1 + s²) − 2 ln s)/(2s)`. -/
theorem hasLaplace_cosIntegralCin {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ cosIntegralCin t) s ((log (1 + s ^ 2) - 2 * log s) / (2 * s)) := by
  have h₁ := hasLaplace_expIntegralEin_mul (c := I) hs (by simpa using hs)
  have h₂ := hasLaplace_expIntegralEin_mul (c := -I) hs (by simpa using hs)
  have hs0 := ne_zero_of_re_pos hs
  convert (h₁.add h₂).const_smul (1 / 2 : ℂ) using 1
  · ext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, cosIntegralCin_eq_expIntegralEin]
    ring
  · rw [log_one_add_sq_of_re_pos hs, ← sub_eq_add_neg, smul_eq_mul]
    field_simp
    ring

/-- For `Re s > 0`, the function `Si` has Laplace transform `(π/2 − arctan s)/s`. -/
theorem hasLaplace_sinIntegral {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ sinIntegral t) s ((π / 2 - arctan s) / s) := by
  have h₁ := hasLaplace_expIntegralEin_mul (c := I) hs (by simpa using hs)
  have h₂ := hasLaplace_expIntegralEin_mul (c := -I) hs (by simpa using hs)
  have hs0 := ne_zero_of_re_pos hs
  convert (h₁.sub h₂).const_smul (1 / (2 * I) : ℂ) using 1
  · ext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinIntegral_eq_expIntegralEin]
    ring
  · rw [arctan_eq_log_add_I_sub_log_sub_I hs, ← sub_eq_add_neg, smul_eq_mul]
    field_simp
    linear_combination (-(log (s + I) - log (s - I))) * I_sq

/-- **DLMF 6.14.2**: `∫₀^∞ e^{−st} Ci(t) dt = −ln(1 + s²)/(2s)` for `Re s > 0`. -/
theorem hasLaplace_cosIntegral {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ cosIntegral t) s (-log (1 + s ^ 2) / (2 * s)) := by
  have h := ((hasLaplace_cosIntegralCin hs).neg.add (hasLaplace_log hs)).add
    (hasLaplace_const (Real.eulerMascheroniConstant : ℂ) hs)
  have hs0 := ne_zero_of_re_pos hs
  convert (hasLaplace_congr_Ioi (g := fun t : ℝ ↦ cosIntegral t) fun t ht ↦ ?_).1 h using 1
  · rw [smul_eq_mul]
    field_simp
    ring
  · simp [cosIntegral_def, ofReal_log (mem_Ioi.1 ht).le]

/-- **DLMF 6.14.3**: `∫₀^∞ e^{−st} si(t) dt = −(arctan s)/s` for `Re s > 0`. -/
theorem hasLaplace_sinIntegralTail {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ sinIntegralTail t) s (-arctan s / s) := by
  convert (hasLaplace_sinIntegral hs).sub (hasLaplace_const (π / 2 : ℂ) hs) using 1
  · ext t
    exact sinIntegralTail_def t
  · rw [smul_eq_mul]
    ring

/-! ### Antiderivatives and improper integrals

The integrands below are real. Write `ci` for the real part of `Ci` on `(0, ∞)`, and `sit` for the
real function `si`. -/

/-- The real function `Ci` on `(0, ∞)`. -/
private def ci (x : ℝ) : ℝ := (cosIntegral x).re

/-- The real function `si`. -/
private def sit (x : ℝ) : ℝ := Real.sineIntegral x - π / 2

private theorem hasDerivAt_sineIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sineIntegral (Real.sin x / x) x :=
  Real.sinc_of_ne_zero hx ▸ Real.hasDerivAt_sineIntegral x

private theorem hasDerivAt_sit {x : ℝ} (hx : x ≠ 0) : HasDerivAt sit (Real.sin x / x) x := by
  have h := hasDerivAt_re_sinIntegralTail hx
  simp only [sinIntegralTail_ofReal, ofReal_re] at h
  exact h

private theorem continuous_sit : Continuous sit :=
  Real.continuous_sineIntegral.sub continuous_const

private theorem abs_ci_le {x : ℝ} (hx : 0 < x) : |ci x| ≤ 1 / x := by
  have h := norm_cosIntegral_le (z := x) hx
  rw [← ofReal_re_cosIntegral hx.le, norm_real] at h
  simpa [ci] using h

private theorem abs_sit_le {x : ℝ} (hx : 0 < x) : |sit x| ≤ 1 / x := by
  have h := norm_sinIntegralTail_le (z := x) hx
  rw [sinIntegralTail_ofReal, norm_real] at h
  simpa [sit] using h

private theorem tendsto_ci_atTop : Tendsto ci atTop (𝓝 0) :=
  (continuous_re.tendsto _).comp tendsto_cosIntegral_ofReal_atTop

private theorem tendsto_sit_atTop : Tendsto sit atTop (𝓝 0) := by
  refine ((continuous_re.tendsto _).comp tendsto_sinIntegralTail_ofReal_atTop).congr fun x ↦ ?_
  rw [Function.comp_apply, sinIntegralTail_ofReal, ofReal_re, sit]

/-- `ci(x) = γ + ln |x| − Cin(x)`. -/
private theorem ci_eq (x : ℝ) :
    ci x = Real.eulerMascheroniConstant + Real.log x - (cosIntegralCin x).re :=
  re_cosIntegral_ofReal x

private theorem intervalIntegrable_ci (a b : ℝ) : IntervalIntegrable ci volume a b := by
  rw [funext ci_eq]
  exact ((intervalIntegrable_const (c := Real.eulerMascheroniConstant)).add
    intervalIntegral.intervalIntegrable_log').sub
    (continuous_re_cosIntegralCin.intervalIntegrable a b)

/-- The logarithmic singularity of `ci` at `0` is weaker than every power. -/
private theorem tendsto_rpow_mul_ci {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x ↦ x ^ r * ci x) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using
      ((Real.continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds)
  have h₂ : Tendsto (fun x : ℝ ↦ Real.eulerMascheroniConstant - (cosIntegralCin x).re) (𝓝[>] 0)
      (𝓝 (Real.eulerMascheroniConstant - (cosIntegralCin (0 : ℝ)).re)) :=
    ((continuous_const.sub continuous_re_cosIntegralCin).tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (h₁.mul h₂).add (tendsto_log_mul_rpow_nhdsGT_zero hr)
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards with x
  rw [ci_eq]
  ring

/-- If `|g(x)| ≤ |x|` for all `x`, then `g(x) ci(x) → 0` as `x → 0+`. -/
private theorem tendsto_mul_ci {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ |x|) :
    Tendsto (fun x ↦ g x * ci x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_ci one_pos).norm
  rw [norm_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards with x
  rw [Real.rpow_one, norm_mul, norm_mul]
  gcongr
  exact hg x

/-- A function bounded by `1` on `(0, ∞)` times a function with limit `0` at `+∞` has limit `0`. -/
private theorem tendsto_mul_atTop_zero {g f : ℝ → ℝ} (hg : ∀ x, 0 < x → |g x| ≤ 1)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun x ↦ g x * f x) atTop (𝓝 0) := by
  refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of_eventually_le (a := 1) ?_) hf
  filter_upwards [eventually_gt_atTop 0] with x hx using hg x hx

private theorem abs_mul_ci_le {x : ℝ} (hx : 0 < x) : |x * ci x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hx, ← le_div_iff₀' hx]
  exact abs_ci_le hx

private theorem abs_mul_sit_le {x : ℝ} (hx : 0 < x) : |x * sit x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hx, ← le_div_iff₀' hx]
  exact abs_sit_le hx

private theorem hasDerivAt_sineIntegral_two_mul {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x ↦ Real.sineIntegral (2 * x)) (Real.sin (2 * x) / x) x := by
  refine ((hasDerivAt_sineIntegral (mul_ne_zero two_ne_zero hx)).comp x
    ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
  field_simp

private theorem tendsto_sineIntegral_two_mul :
    Tendsto (fun x ↦ Real.sineIntegral (2 * x)) atTop (𝓝 (π / 2)) := by
  have h := (tendsto_sit_atTop.comp (tendsto_id.const_mul_atTop two_pos)).add_const (π / 2)
  simpa [sit, Function.comp_def] using h

/-- `∫₀ᵀ cos t Ci(t) dt = sin T Ci(T) − Si(2T)/2`. -/
private theorem integral_cos_mul_ci {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.cos t * ci t =
      Real.sin T * ci T - Real.sineIntegral (2 * T) / 2 := by
  have hderiv {x : ℝ} (hx : x ≠ 0) :
      HasDerivAt (fun x ↦ Real.sin x * ci x - Real.sineIntegral (2 * x) / 2)
        (Real.cos x * ci x) x := by
    have h : HasDerivAt ci (Real.cos x / x) x := hasDerivAt_re_cosIntegral hx
    refine (((Real.hasDerivAt_sin x).mul h).sub
      ((hasDerivAt_sineIntegral_two_mul hx).div_const 2)).congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have h0 : Tendsto (fun x ↦ Real.sin x * ci x - Real.sineIntegral (2 * x) / 2) (𝓝[>] 0)
      (𝓝 (Real.sin 0 * ci 0 - Real.sineIntegral (2 * 0) / 2)) := by
    have h : Continuous fun x : ℝ ↦ Real.sineIntegral (2 * x) / 2 := by fun_prop
    simpa using (tendsto_mul_ci fun _ ↦ Real.abs_sin_le_abs).sub
      ((h.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (fun x hx ↦ ?_)
    (fun x hx ↦ hderiv hx.1.ne')
    ((intervalIntegrable_ci 0 T).continuousOn_mul Real.continuous_cos.continuousOn)]
  · simp
  · rcases hx.1.eq_or_lt with rfl | hx0
    · exact (continuousWithinAt_Ioi_iff_Ici.1 h0).mono Icc_subset_Ici_self
    · exact (hderiv hx0.ne').continuousAt.continuousWithinAt

/-- `∫₀ᵀ sin t si(t) dt = Si(2T)/2 − cos T si(T) − π/2`. -/
private theorem integral_sin_mul_sit {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.sin t * sit t =
      Real.sineIntegral (2 * T) / 2 - Real.cos T * sit T - π / 2 := by
  have hs := continuous_sit
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun x ↦ Real.sineIntegral (2 * x) / 2 - Real.cos x * sit x) (by fun_prop)
    (fun x hx ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [sit]
  · refine (((hasDerivAt_sineIntegral_two_mul hx.1.ne').div_const 2).sub
      ((Real.hasDerivAt_cos x).mul (hasDerivAt_sit hx.1.ne'))).congr_deriv ?_
    rw [Real.sin_two_mul]
    ring

/-- **DLMF 6.14.5**: `∫₀^∞ cos t Ci(t) dt = −π/4`, as an improper integral. -/
theorem tendsto_integral_cos_mul_cosIntegral :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.cos t * cosIntegral t) atTop
      (𝓝 (-(π / 4) : ℂ)) := by
  have h := (tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_sin_le_one x) tendsto_ci_atTop).sub
    (tendsto_sineIntegral_two_mul.div_const 2)
  have hlim : ((0 - π / 2 / 2 : ℝ) : ℂ) = -(π / 4) := by push_cast; ring
  rw [← hlim]
  refine ((continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [Function.comp_apply, ← integral_cos_mul_ci hT, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  rw [ofReal_mul, ofReal_cos, ci, ofReal_re_cosIntegral ht.1]

/-- **DLMF 6.14.5**: `∫₀^∞ sin t si(t) dt = −π/4`, as an improper integral. -/
theorem tendsto_integral_sin_mul_sinIntegralTail :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.sin t * sinIntegralTail t) atTop
      (𝓝 (-(π / 4) : ℂ)) := by
  have h := ((tendsto_sineIntegral_two_mul.div_const 2).sub
    (tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_cos_le_one x) tendsto_sit_atTop)).sub_const (π / 2)
  have hlim : ((π / 2 / 2 - 0 - π / 2 : ℝ) : ℂ) = -(π / 4) := by push_cast; ring
  rw [← hlim]
  refine ((continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [Function.comp_apply, ← integral_sin_mul_sit hT, ← intervalIntegral.integral_ofReal]
  simp only [ofReal_mul, ofReal_sin, sit, sinIntegralTail_ofReal]

/-! ### Integrals of products -/

private theorem integrableOn_ci_sq_and_integral_eq :
    IntegrableOn (fun t ↦ ci t ^ 2) (Ioi 0) ∧ ∫ t in Ioi 0, ci t ^ 2 = π / 2 := by
  have hderiv (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivAt (fun x ↦ x * ci x * ci x - 2 * (Real.sin x * ci x) + Real.sineIntegral (2 * x))
        (ci x ^ 2) x := by
    have hx : x ≠ 0 := (mem_Ioi.1 hx).ne'
    have h : HasDerivAt ci (Real.cos x / x) x := hasDerivAt_re_cosIntegral hx
    refine ((((hasDerivAt_id x).mul h).mul h).sub
      (((Real.hasDerivAt_sin x).mul h).const_mul 2) |>.add
      (hasDerivAt_sineIntegral_two_mul hx)).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    rw [Real.sin_two_mul]
    field_simp
    ring
  have h0 : ContinuousWithinAt
      (fun x ↦ x * ci x * ci x - 2 * (Real.sin x * ci x) + Real.sineIntegral (2 * x))
      (Ici 0) 0 := by
    have h₁ := (tendsto_rpow_mul_ci one_half_pos).pow 2
    have h₂ := (tendsto_mul_ci fun _ ↦ Real.abs_sin_le_abs).const_mul 2
    have h₃ : Continuous fun x : ℝ ↦ Real.sineIntegral (2 * x) := by fun_prop
    have h := (h₁.sub h₂).add ((h₃.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    refine continuousWithinAt_Ioi_iff_Ici.1 (Tendsto.congr' ?_ (by simpa using h))
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mul_pow, inv_eq_one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (mem_Ioi.1 hx).le]
    ring
  have htop : Tendsto
      (fun x ↦ x * ci x * ci x - 2 * (Real.sin x * ci x) + Real.sineIntegral (2 * x)) atTop
      (𝓝 (π / 2)) := by
    simpa using ((tendsto_mul_atTop_zero (fun _ ↦ abs_mul_ci_le) tendsto_ci_atTop).sub
      ((tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_sin_le_one x) tendsto_ci_atTop).const_mul 2)).add
      tendsto_sineIntegral_two_mul
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0 hderiv (fun _ _ ↦ sq_nonneg _) htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h0 hderiv (fun _ _ ↦ sq_nonneg _) htop]
  simp

private theorem integrableOn_sit_sq_and_integral_eq :
    IntegrableOn (fun t ↦ sit t ^ 2) (Ioi 0) ∧ ∫ t in Ioi 0, sit t ^ 2 = π / 2 := by
  have hderiv (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivAt (fun x ↦ x * sit x * sit x + 2 * (Real.cos x * sit x) - Real.sineIntegral (2 * x))
        (sit x ^ 2) x := by
    have hx : x ≠ 0 := (mem_Ioi.1 hx).ne'
    have h := hasDerivAt_sit hx
    refine ((((hasDerivAt_id x).mul h).mul h).add
      (((Real.hasDerivAt_cos x).mul h).const_mul 2) |>.sub
      (hasDerivAt_sineIntegral_two_mul hx)).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    rw [Real.sin_two_mul]
    field_simp
    ring
  have hs := continuous_sit
  have h0 : ContinuousWithinAt
      (fun x ↦ x * sit x * sit x + 2 * (Real.cos x * sit x) - Real.sineIntegral (2 * x))
      (Ici 0) 0 := Continuous.continuousWithinAt (by fun_prop)
  have htop : Tendsto
      (fun x ↦ x * sit x * sit x + 2 * (Real.cos x * sit x) - Real.sineIntegral (2 * x)) atTop
      (𝓝 (-(π / 2))) := by
    simpa using ((tendsto_mul_atTop_zero (fun _ ↦ abs_mul_sit_le) tendsto_sit_atTop).add
      ((tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_cos_le_one x) tendsto_sit_atTop).const_mul
        2)).sub tendsto_sineIntegral_two_mul
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0 hderiv (fun _ _ ↦ sq_nonneg _) htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h0 hderiv (fun _ _ ↦ sq_nonneg _) htop]
  simp only [sit, mul_zero, zero_mul, Real.cos_zero, Real.sineIntegral_zero]
  ring

private theorem integrableOn_ci_mul_sit : IntegrableOn (fun t ↦ ci t * sit t) (Ioi 0) := by
  have hc : ContinuousOn ci (Ioi 0) := fun x hx ↦
    (hasDerivAt_re_cosIntegral (mem_Ioi.1 hx).ne').continuousAt.continuousWithinAt
  have hci : MemLp ci 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Ioi)).2
      integrableOn_ci_sq_and_integral_eq.1
  have hsit : MemLp sit 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq continuous_sit.aestronglyMeasurable).2
      integrableOn_sit_sq_and_integral_eq.1
  exact hci.integrable_mul hsit

/-- An antiderivative of `Ci(t) si(t)` on `(0, ∞)`, continuous at `0`. -/
private def ciMulSitPrimitive (x : ℝ) : ℝ :=
  x * ci x * sit x - Real.sin x * sit x + (Real.cos x - 1) * ci x - (cosIntegralCin x).re +
    (cosIntegralCin (2 * x : ℝ)).re

private theorem hasDerivAt_ciMulSitPrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ciMulSitPrimitive (ci x * sit x) x := by
  have hc : HasDerivAt ci (Real.cos x / x) x := hasDerivAt_re_cosIntegral hx
  have hs := hasDerivAt_sit hx
  have h2 : HasDerivAt (fun x : ℝ ↦ (cosIntegralCin (2 * x : ℝ)).re) ((1 - Real.cos (2 * x)) / x)
      x := by
    refine ((hasDerivAt_re_cosIntegralCin (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    field_simp
  refine ((((((hasDerivAt_id x).mul hc).mul hs).sub ((Real.hasDerivAt_sin x).mul hs)).add
    (((Real.hasDerivAt_cos x).sub_const 1).mul hc)).sub (hasDerivAt_re_cosIntegralCin x) |>.add
    h2).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  rw [Real.cos_two_mul]
  field_simp
  linear_combination -Real.sin_sq_add_cos_sq x

private theorem tendsto_ciMulSitPrimitive_zero :
    Tendsto ciMulSitPrimitive (𝓝[>] 0) (𝓝 0) := by
  have hcont {f : ℝ → ℝ} (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos (x : ℝ) : |Real.cos x - 1| ≤ |x| := by
    simpa using Real.abs_cos_sub_cos_le x 0
  have h₁ := (tendsto_mul_ci fun _ ↦ le_rfl).mul (hcont continuous_sit)
  have h := (((h₁.sub (hcont (Real.continuous_sin.mul continuous_sit))).add
    (tendsto_mul_ci hcos)).sub (hcont continuous_re_cosIntegralCin)).add
    (hcont (continuous_re_cosIntegralCin.comp (continuous_const_mul (2 : ℝ))))
  simp only [Function.comp_apply, Pi.mul_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero,
    add_zero, ofReal_zero, cosIntegralCin_zero, zero_re] at h
  exact h.congr fun x ↦ by rw [ciMulSitPrimitive]

private theorem tendsto_ciMulSitPrimitive_atTop :
    Tendsto ciMulSitPrimitive atTop (𝓝 (Real.log 2)) := by
  have h := (((tendsto_mul_atTop_zero (fun _ ↦ abs_mul_ci_le) tendsto_sit_atTop).sub
    (tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_sin_le_one x) tendsto_sit_atTop)).add
    (tendsto_mul_atTop_zero (fun x _ ↦ Real.abs_cos_le_one x) tendsto_ci_atTop)).sub
    (tendsto_ci_atTop.comp (tendsto_id.const_mul_atTop two_pos)) |>.add_const (Real.log 2)
  simp only [sub_zero, add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h₁ := ci_eq x
  have h₂ := ci_eq (2 * x)
  rw [Real.log_mul two_ne_zero hx.ne'] at h₂
  simp only [ciMulSitPrimitive, Function.comp_apply, id]
  linear_combination h₁ - h₂

/-- **DLMF 6.14.6**: `∫₀^∞ Ci(t)² dt = π/2`. -/
theorem integral_cosIntegral_sq : ∫ t in Ioi (0 : ℝ), cosIntegral t ^ 2 = π / 2 := by
  rw [← ofReal_ofNat, ← ofReal_div, ← integrableOn_ci_sq_and_integral_eq.2,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ofReal_pow, ci, ofReal_re_cosIntegral (mem_Ioi.1 ht).le]

/-- **DLMF 6.14.6**: `∫₀^∞ si(t)² dt = π/2`. -/
theorem integral_sinIntegralTail_sq :
    ∫ t in Ioi (0 : ℝ), sinIntegralTail t ^ 2 = π / 2 := by
  rw [← ofReal_ofNat, ← ofReal_div, ← integrableOn_sit_sq_and_integral_eq.2,
    ← integral_complex_ofReal]
  simp only [ofReal_pow, sit, sinIntegralTail_ofReal]

/-- **DLMF 6.14.7**: `∫₀^∞ Ci(t) si(t) dt = ln 2`. -/
theorem integral_cosIntegral_mul_sinIntegralTail :
    ∫ t in Ioi (0 : ℝ), cosIntegral t * sinIntegralTail t = Real.log 2 := by
  have h0 : ciMulSitPrimitive 0 = 0 := by simp [ciMulSitPrimitive]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_Ioi_iff_Ici.1
      (tendsto_ciMulSitPrimitive_zero.trans_eq (congrArg 𝓝 h0.symm)))
    (fun x hx ↦ hasDerivAt_ciMulSitPrimitive (mem_Ioi.1 hx).ne') integrableOn_ci_mul_sit
    tendsto_ciMulSitPrimitive_atTop
  rw [h0, sub_zero] at h
  rw [← h, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ofReal_mul, ci, ofReal_re_cosIntegral (mem_Ioi.1 ht).le, sinIntegralTail_ofReal, sit]

end TauCeti
