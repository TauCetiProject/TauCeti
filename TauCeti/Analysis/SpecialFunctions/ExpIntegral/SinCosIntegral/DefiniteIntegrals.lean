/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.PowerLog
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Definite integrals of the sine and cosine integrals

The Laplace transforms of `Ci` and `si` and the integrals over `(0, ∞)` of their products with
each other and with `cos` and `sin` (DLMF §6.14).

The Laplace transform of `t ↦ Ein(ct)` is `(ln(s + c) − ln s)/s`, by Fubini's theorem. Those of
`Cin` and `Si` are its combinations at `c = ±i`, and the transform of the logarithm gives those
of `Ci` and `si`. The other integrals come from explicit antiderivatives, such as
`t Ci(t)² − 2 sin t Ci(t) + Si(2t)` for `Ci(t)²`, and the bounds `|Ci(t)|, |si(t)| ≤ 1/t`.

## Main results

* `TauCeti.hasLaplace_expIntegralEin_mul`: the Laplace transform of `t ↦ Ein(ct)`.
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
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Laplace transforms -/

/-- `‖e^{−st} (1 − e^{−ctu})/u‖ ≤ ‖c‖ t e^{−δt}` for `0 < u ≤ 1`, when `δ` is at most the real parts
of `s` and `s + c`. -/
private theorem norm_exp_mul_one_sub_exp_div_le {c s : ℂ} {δ t u : ℝ} (hδ : δ ≤ s.re)
    (hδ' : δ ≤ (s + c).re) (ht : 0 ≤ t) (hu : u ∈ Ioc (0 : ℝ) 1) :
    ‖cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u)‖ ≤ ‖c‖ * (t * Real.exp (-δ * t)) := by
  have hderiv (r : ℝ) : HasDerivAt (fun r : ℝ ↦ cexp (-(s + c * r) * t))
      (cexp (-(s + c * r) * t) * (-c * t)) r := by
    have h : HasDerivAt (fun r : ℂ ↦ -(s + c * r) * t) (-c * t) (r : ℂ) := by
      simpa using ((((hasDerivAt_id (r : ℂ)).const_mul c).const_add s).neg.mul_const (t : ℂ))
    exact h.cexp.comp_ofReal
  have hbound (r : ℝ) (hr : r ∈ Ico 0 u) :
      ‖cexp (-(s + c * r) * t) * (-c * t)‖ ≤ ‖c‖ * t * Real.exp (-δ * t) := by
    have hre : (-(s + c * r) * t).re ≤ -δ * t := by
      have hr1 : r ≤ 1 := hr.2.le.trans hu.2
      simp only [add_re] at hδ'
      simp only [mul_re, neg_re, add_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hr.1]) ht
    rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht, norm_exp, mul_comm]
    gcongr
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u)
    (fun r _ ↦ (hderiv r).hasDerivWithinAt) hbound u (right_mem_Icc.2 hu.1.le)
  have heq : cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
      -(cexp (-(s + c * u) * t) - cexp (-(s + c * (0 : ℝ)) * t)) / u := by
    rw [show -(s + c * u) * t = -s * t + -(c * t * u) by ring, Complex.exp_add]
    simp only [ofReal_zero, mul_zero, add_zero]
    ring
  rw [heq, norm_div, norm_neg, norm_real, Real.norm_of_nonneg hu.1.le, div_le_iff₀ hu.1]
  linarith

/-- The kernel of the double integral for the Laplace transform of `t ↦ Ein(ct)` is integrable on
`(0, ∞) × (0, 1]`. -/
private theorem integrable_exp_mul_one_sub_exp_div {c s : ℂ} (hs : 0 < s.re)
    (hsc : 0 < (s + c).re) :
    Integrable (Function.uncurry fun t u : ℝ ↦ cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hg : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-min s.re (s + c).re * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos
      (lt_min hs hsc)
  refine ((hg.const_mul ‖c‖).mul_prod (integrable_const (1 : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  rw [mul_one]
  exact norm_exp_mul_one_sub_exp_div_le (min_le_left _ _) (min_le_right _ _) hp.1.le hp.2

/-- If `s` and `s + c` lie in the open right half-plane, so does `s + cu` for `u ∈ [0, 1]`. -/
private theorem re_add_mul_ofReal_pos {c s : ℂ} (hs : 0 < s.re) (hsc : 0 < (s + c).re) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (s + c * u).re := by
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hsc ⊢
  rcases le_total 0 c.re with h | h
  · linarith [mul_nonneg h hu.1]
  · linarith [mul_le_mul_of_nonpos_left hu.2 h]

/-- The inner integral over `t` of the double integral for the Laplace transform of
`t ↦ Ein(ct)`. -/
private theorem integral_exp_mul_one_sub_exp_div {c s : ℂ} (hs : 0 < s.re)
    (hsc : 0 < (s + c).re) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
      c / (s + c * u) / s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.1.ne'
  have hsu := re_add_mul_ofReal_pos hs hsc (Ioc_subset_Icc_self hu)
  have hne : s + c * u ≠ 0 := fun h ↦ by simp [h] at hsu
  have h₂ := hasLaplace_cexp_mul (w := -(c * u)) (s := s)
    (by simp only [add_re] at hsu; rw [neg_re]; linarith)
  rw [sub_neg_eq_add] at h₂
  calc _ = (u : ℂ)⁻¹ • (s⁻¹ - (s + c * u)⁻¹) := by
        rw [← (((hasLaplace_one hs).sub h₂).const_smul (u : ℂ)⁻¹).integral_eq]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring_nf
    _ = _ := by rw [smul_eq_mul, inv_sub_inv hs0 hne]; field_simp; ring

/-- For `Re s > 0` and `Re (s + c) > 0`, the function `t ↦ Ein(ct)` has Laplace transform
`(ln(s + c) − ln s)/s`. -/
theorem hasLaplace_expIntegralEin_mul {c s : ℂ} (hs : 0 < s.re) (hsc : 0 < (s + c).re) :
    HasLaplace (fun t : ℝ ↦ expIntegralEin (c * t)) s ((log (s + c) - log s) / s) := by
  have hF := integrable_exp_mul_one_sub_exp_div hs hsc
  have hinner (t : ℝ) :
      ∫ u in Ioc (0 : ℝ) 1, cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
        cexp (-s * t) • expIntegralEin (c * t) := by
    rw [expIntegralEin_def, smul_eq_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
  refine .intro (hF.integral_prod_left.congr (.of_forall hinner)) ?_
  simp only [← hinner]
  rw [integral_integral_swap hF,
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ integral_exp_mul_one_sub_exp_div hs hsc hu,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hre {u : ℝ} (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < (s + c * u).re :=
    re_add_mul_ofReal_pos hs hsc (by rwa [uIcc_of_le zero_le_one] at hu)
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ ↦ log (s + c * u) / s) (c / (s + c * u) / s) u := by
    have h : HasDerivAt (fun u : ℂ ↦ s + c * u) c (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).const_mul c).const_add s
    exact ((h.clog (mem_slitPlane_iff.2 (.inl (hre hu)))).comp_ofReal).div_const s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.intervalIntegrable fun u hu ↦ ?_)]
  · simp [sub_div]
  · have hne : s + c * u ≠ 0 := fun h ↦ by simpa [h] using hre hu
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hne))

/-- For `Re s > 0`, the function `Cin` has Laplace transform `(ln(1 + s²) − 2 ln s)/(2s)`. -/
theorem hasLaplace_cosIntegralCin {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ cosIntegralCin t) s ((log (1 + s ^ 2) - 2 * log s) / (2 * s)) := by
  have h₁ := hasLaplace_expIntegralEin_mul (c := I) hs (by simpa using hs)
  have h₂ := hasLaplace_expIntegralEin_mul (c := -I) hs (by simpa using hs)
  have hre (c : ℂ) (hc : c.re = 0) : 0 < (s + c).re := by simpa [hc] using hs
  have hne {c : ℂ} (hc : c.re = 0) : s + c ≠ 0 := fun h ↦ by simpa [h] using hre c hc
  -- The arguments of `s ± i` lie in `(−π/2, π/2)`.
  have harg {c : ℂ} (hc : c.re = 0) : |arg (s + c)| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (.inl (hre c hc))
  have hlog : log (1 + s ^ 2) = log (s + I) + log (s + -I) := by
    have ha := abs_lt.1 (harg I_re)
    have hb := abs_lt.1 (harg (c := -I) (by simp))
    rw [← log_mul (hne I_re) (hne (by simp)) ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩]
    congr 1
    linear_combination I_sq
  have h := (h₁.add h₂).const_smul (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := by simpa using hne zero_re
  convert h using 1
  · ext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, cosIntegralCin_eq_expIntegralEin]
    ring
  · rw [hlog, smul_eq_mul]
    field_simp
    ring

/-- For `Re s > 0`, the function `Si` has Laplace transform `(π/2 − arctan s)/s`. -/
theorem hasLaplace_sinIntegral {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ sinIntegral t) s ((π / 2 - arctan s) / s) := by
  have h₁ := hasLaplace_expIntegralEin_mul (c := I) hs (by simpa using hs)
  have h₂ := hasLaplace_expIntegralEin_mul (c := -I) hs (by simpa using hs)
  have hre (c : ℂ) (hc : c.re = 0) : 0 < (s + c).re := by simpa [hc] using hs
  have hne {c : ℂ} (hc : c.re = 0) : s + c ≠ 0 := fun h ↦ by simpa [h] using hre c hc
  -- `(1 + is)/(1 − is) = e^{ln(s − i) − ln(s + i) + πi}`, with the exponent in the principal strip.
  have harctan : arctan s = π / 2 + I / 2 * (log (s + I) - log (s + -I)) := by
    have hexp : (1 + s * I) / (1 - s * I) =
        cexp (log (s + -I) - log (s + I) + π * I) := by
      have h1 : 1 - s * I ≠ 0 := by
        rw [show 1 - s * I = -I * (s + I) by linear_combination I_sq]
        exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (hne I_re)
      rw [Complex.exp_add, Complex.exp_sub, exp_log (hne I_re), exp_log (hne (by simp)),
        exp_pi_mul_I, div_mul_eq_mul_div, div_eq_div_iff h1 (hne I_re)]
      linear_combination 2 * s * I_sq
    have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hre I I_re)))
    have hb := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hre (-I) (by simp))))
    have hlt : arg (s + -I) ≤ arg (s + I) := by
      rw [arg_eq_arctan_of_re_pos (hre _ (by simp)), arg_eq_arctan_of_re_pos (hre _ I_re)]
      refine Real.arctan_mono ?_
      simp only [add_im, neg_im, I_im, add_re, neg_re, I_re, neg_zero, add_zero]
      gcongr
      norm_num
    rw [arctan, hexp, log_exp (by simp [log_im]; linarith) (by simp [log_im]; linarith)]
    linear_combination (-(π : ℂ) / 2) * I_sq
  have h := (h₁.sub h₂).const_smul (1 / (2 * I) : ℂ)
  have hs0 : s ≠ 0 := by simpa using hne zero_re
  convert h using 1
  · ext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinIntegral_eq_expIntegralEin]
    ring
  · rw [harctan, smul_eq_mul]
    field_simp
    linear_combination (-(log (s + I) - log (s + -I))) * I_sq

/-- **DLMF 6.14.2**: `∫₀^∞ e^{−st} Ci(t) dt = −ln(1 + s²)/(2s)` for `Re s > 0`. -/
theorem hasLaplace_cosIntegral {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ cosIntegral t) s (-log (1 + s ^ 2) / (2 * s)) := by
  have h := ((hasLaplace_cosIntegralCin hs).neg.add (hasLaplace_log hs)).add
    (hasLaplace_const (Real.eulerMascheroniConstant : ℂ) hs)
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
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

private theorem ofReal_ci {x : ℝ} (hx : 0 ≤ x) : (ci x : ℂ) = cosIntegral x :=
  ofReal_re_cosIntegral hx

private theorem ofReal_sit (x : ℝ) : (sit x : ℂ) = sinIntegralTail x :=
  (sinIntegralTail_ofReal x).symm

private theorem hasDerivAt_ci {x : ℝ} (hx : 0 < x) : HasDerivAt ci (Real.cos x / x) x :=
  hasDerivAt_re_cosIntegral hx

private theorem hasDerivAt_sineIntegral {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sineIntegral (Real.sin x / x) x :=
  Real.sinc_of_ne_zero hx.ne' ▸ Real.hasDerivAt_sineIntegral x

private theorem hasDerivAt_sit {x : ℝ} (hx : 0 < x) : HasDerivAt sit (Real.sin x / x) x :=
  (hasDerivAt_sineIntegral hx).sub_const _

private theorem continuous_sit : Continuous sit :=
  Real.continuous_sineIntegral.sub continuous_const

private theorem abs_ci_le {x : ℝ} (hx : 0 < x) : |ci x| ≤ 1 / x := by
  have h := norm_cosIntegral_le (z := x) hx
  rw [← ofReal_ci hx.le, norm_real] at h
  simpa using h

private theorem abs_sit_le {x : ℝ} (hx : 0 < x) : |sit x| ≤ 1 / x := by
  have h := norm_sinIntegralTail_le (z := x) hx
  rw [← ofReal_sit, norm_real] at h
  simpa using h

private theorem tendsto_ci_atTop : Tendsto ci atTop (𝓝 0) :=
  (continuous_re.tendsto _).comp tendsto_cosIntegral_ofReal_atTop

private theorem tendsto_sit_atTop : Tendsto sit atTop (𝓝 0) := by
  refine ((continuous_re.tendsto _).comp tendsto_sinIntegralTail_ofReal_atTop).congr fun x ↦ ?_
  rw [Function.comp_apply, ← ofReal_sit, ofReal_re]

/-- `ci(x) = γ + ln x − Cin(x)`. -/
private theorem ci_eq {x : ℝ} (hx : 0 ≤ x) :
    ci x = Real.eulerMascheroniConstant + Real.log x - (cosIntegralCin x).re := by
  simp only [ci, cosIntegral_def, ← ofReal_log hx, add_re, neg_re, ofReal_re]
  ring

private theorem continuous_re_cosIntegralCin : Continuous fun x : ℝ ↦ (cosIntegralCin x).re :=
  continuous_re.comp (differentiable_cosIntegralCin.continuous.comp continuous_ofReal)

private theorem intervalIntegrable_ci {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable ci volume 0 T := by
  refine ((intervalIntegrable_const (c := Real.eulerMascheroniConstant)).add
    intervalIntegral.intervalIntegrable_log').sub
    (continuous_re_cosIntegralCin.intervalIntegrable 0 T) |>.congr fun x hx ↦ ?_
  rw [uIoc_of_le hT] at hx
  exact (ci_eq hx.1.le).symm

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
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ci_eq (mem_Ioi.1 hx).le]
  ring

/-- If `|g(x)| ≤ x` for `x > 0`, then `g(x) ci(x) → 0` as `x → 0+`. -/
private theorem tendsto_mul_ci {g : ℝ → ℝ} (hg : ∀ x, 0 < x → |g x| ≤ x) :
    Tendsto (fun x ↦ g x * ci x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_ci one_pos).norm
  rw [norm_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  rw [Real.rpow_one, norm_mul, norm_mul, Real.norm_of_nonneg hx.le]
  gcongr
  exact hg x hx

private theorem abs_sin_le_self {x : ℝ} (hx : 0 < x) : |Real.sin x| ≤ x := by
  simpa [abs_of_pos hx] using Real.abs_sin_le_abs (x := x)

/-- A function bounded by `1` on `(0, ∞)` times a function with limit `0` at `+∞` has limit `0`. -/
private theorem tendsto_mul_atTop_zero {g f : ℝ → ℝ} (hg : ∀ x, 0 < x → |g x| ≤ 1)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun x ↦ g x * f x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (norm_zero (E := ℝ) ▸ hf.norm)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x hx)

private theorem abs_mul_ci_le {x : ℝ} (hx : 0 < x) : |x * ci x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hx, ← le_div_iff₀' hx]
  exact abs_ci_le hx

private theorem abs_mul_sit_le {x : ℝ} (hx : 0 < x) : |x * sit x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hx, ← le_div_iff₀' hx]
  exact abs_sit_le hx

private theorem hasDerivAt_re_cosIntegralCin (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (cosIntegralCin x).re) ((1 - Real.cos x) / x) x := by
  have h := (hasDerivAt_cosIntegralCin x).real_of_complex
  rwa [← ofReal_cos, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re] at h

private theorem hasDerivAt_sineIntegral_two_mul {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ Real.sineIntegral (2 * x)) (Real.sin (2 * x) / x) x := by
  refine ((hasDerivAt_sineIntegral (by positivity : 0 < 2 * x)).comp x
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
  have hderiv {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun x ↦ Real.sin x * ci x - Real.sineIntegral (2 * x) / 2)
        (Real.cos x * ci x) x := by
    refine (((Real.hasDerivAt_sin x).mul (hasDerivAt_ci hx)).sub
      ((hasDerivAt_sineIntegral_two_mul hx).div_const 2)).congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have h0 : Tendsto (fun x ↦ Real.sin x * ci x - Real.sineIntegral (2 * x) / 2) (𝓝[>] 0)
      (𝓝 (Real.sin 0 * ci 0 - Real.sineIntegral (2 * 0) / 2)) := by
    have h : Continuous fun x : ℝ ↦ Real.sineIntegral (2 * x) / 2 := by fun_prop
    simpa using (tendsto_mul_ci fun _ ↦ abs_sin_le_self).sub
      ((h.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (fun x hx ↦ ?_)
    (fun x hx ↦ hderiv hx.1)
    ((intervalIntegrable_ci hT).continuousOn_mul Real.continuous_cos.continuousOn)]
  · simp
  · rcases hx.1.eq_or_lt with rfl | hx0
    · exact (continuousWithinAt_Ioi_iff_Ici.1 h0).mono Icc_subset_Ici_self
    · exact (hderiv hx0).continuousAt.continuousWithinAt

/-- `∫₀ᵀ sin t si(t) dt = Si(2T)/2 − cos T si(T) − π/2`. -/
private theorem integral_sin_mul_sit {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.sin t * sit t =
      Real.sineIntegral (2 * T) / 2 - Real.cos T * sit T - π / 2 := by
  have hs := continuous_sit
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun x ↦ Real.sineIntegral (2 * x) / 2 - Real.cos x * sit x) (by fun_prop)
    (fun x hx ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [sit]
  · refine (((hasDerivAt_sineIntegral_two_mul hx.1).div_const 2).sub
      ((Real.hasDerivAt_cos x).mul (hasDerivAt_sit hx.1))).congr_deriv ?_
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
  rw [ofReal_mul, ofReal_cos, ofReal_ci ht.1]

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
  simp only [ofReal_mul, ofReal_sin, ofReal_sit]

/-! ### Integrals of products -/

private theorem integrableOn_ci_sq_and_integral_eq :
    IntegrableOn (fun t ↦ ci t ^ 2) (Ioi 0) ∧ ∫ t in Ioi 0, ci t ^ 2 = π / 2 := by
  have hderiv (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivAt (fun x ↦ x * ci x * ci x - 2 * (Real.sin x * ci x) + Real.sineIntegral (2 * x))
        (ci x ^ 2) x := by
    have hx : 0 < x := hx
    have h := hasDerivAt_ci hx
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
    have h₂ := (tendsto_mul_ci fun _ ↦ abs_sin_le_self).const_mul 2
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
    have hx : 0 < x := hx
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
  have hc : ContinuousOn (fun t ↦ ci t * sit t) (Ioi 0) := fun x hx ↦
    ((hasDerivAt_ci hx).continuousAt.mul continuous_sit.continuousAt).continuousWithinAt
  refine (integrableOn_ci_sq_and_integral_eq.1.add integrableOn_sit_sq_and_integral_eq.1).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [Pi.add_apply] <;> nlinarith [sq_nonneg (ci x + sit x),
    sq_nonneg (ci x - sit x), sq_nonneg (ci x), sq_nonneg (sit x)]

/-- An antiderivative of `Ci(t) si(t)` on `(0, ∞)`, continuous at `0`. -/
private def ciMulSitPrimitive (x : ℝ) : ℝ :=
  x * ci x * sit x - Real.sin x * sit x + (Real.cos x - 1) * ci x - (cosIntegralCin x).re +
    (cosIntegralCin (2 * x : ℝ)).re

private theorem hasDerivAt_ciMulSitPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt ciMulSitPrimitive (ci x * sit x) x := by
  have hc := hasDerivAt_ci hx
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
  have hcos (x : ℝ) (hx : 0 < x) : |Real.cos x - 1| ≤ x := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one x))]
    have h := Real.abs_sin_le_one (x / 2)
    have h' := abs_sin_le_self (half_pos hx)
    have hc := Real.cos_sq' (x / 2)
    rw [Real.cos_sq, mul_div_cancel₀ x two_ne_zero] at hc
    nlinarith [abs_nonneg (Real.sin (x / 2)), sq_abs (Real.sin (x / 2))]
  have h₁ := (tendsto_mul_ci fun x hx ↦ (abs_of_pos hx).le).mul (hcont continuous_sit)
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
  have h₁ := ci_eq hx.le
  have h₂ := ci_eq (by positivity : 0 ≤ 2 * x)
  rw [Real.log_mul two_ne_zero hx.ne'] at h₂
  simp only [ciMulSitPrimitive, Function.comp_apply, id]
  linear_combination h₁ - h₂

/-- **DLMF 6.14.6**: `∫₀^∞ Ci(t)² dt = π/2`. -/
theorem integral_cosIntegral_sq : ∫ t in Ioi (0 : ℝ), cosIntegral t ^ 2 = π / 2 := by
  rw [← ofReal_ofNat, ← ofReal_div, ← integrableOn_ci_sq_and_integral_eq.2,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ofReal_pow, ofReal_ci (mem_Ioi.1 ht).le]

/-- **DLMF 6.14.6**: `∫₀^∞ si(t)² dt = π/2`. -/
theorem integral_sinIntegralTail_sq :
    ∫ t in Ioi (0 : ℝ), sinIntegralTail t ^ 2 = π / 2 := by
  rw [← ofReal_ofNat, ← ofReal_div, ← integrableOn_sit_sq_and_integral_eq.2,
    ← integral_complex_ofReal]
  simp only [ofReal_pow, ofReal_sit]

/-- **DLMF 6.14.7**: `∫₀^∞ Ci(t) si(t) dt = ln 2`. -/
theorem integral_cosIntegral_mul_sinIntegralTail :
    ∫ t in Ioi (0 : ℝ), cosIntegral t * sinIntegralTail t = Real.log 2 := by
  have h0 : ciMulSitPrimitive 0 = 0 := by simp [ciMulSitPrimitive]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_Ioi_iff_Ici.1
      (tendsto_ciMulSitPrimitive_zero.trans_eq (congrArg 𝓝 h0.symm)))
    (fun x hx ↦ hasDerivAt_ciMulSitPrimitive hx) integrableOn_ci_mul_sit
    tendsto_ciMulSitPrimitive_atTop
  rw [h0, sub_zero] at h
  rw [← h, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ofReal_mul, ofReal_ci (mem_Ioi.1 ht).le, ofReal_sit]

end TauCeti
