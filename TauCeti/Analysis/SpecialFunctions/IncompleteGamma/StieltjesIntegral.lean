/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Integrals

/-!
# The upper incomplete Gamma function as an integral of Stieltjes type

For `Re a < 1`, the kernel `t^{−a}/(1 + t)` is holomorphic on the slit plane, so the integral in

`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`   (`Re z > 0`)

may be taken along any ray `arg t = θ` with `|θ| < π`. The rotated integral converges for
`|arg z + θ| < π/2`, where `arg z` is continued beyond the principal range, and it represents the
continuation `Complex.upperIncompleteGammaLog` of `Γ(a, ·)` to the logarithmic plane there.
Together the rays cover `|arg z| < 3π/2`.

Two choices of the ray give formulas of DLMF §8.6. The ray `θ = −arg z` turns the exponential into
`e^{−t}` on the positive axis and gives DLMF 8.6.4 on the whole cut plane. For the argument
`z e^{±πi}`, on the far side of the cut, the substitution `t ↦ −t` gives the integral of
`t^a e^{−zt}/(t − 1)` of DLMF 8.6.9, along a ray that avoids the pole at `t = 1`.

## Main results

* `Complex.upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace`: the integral along the
  ray `θ`, on the strip `|Im w + θ| < π/2`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_exp_neg_div_Gamma_mul_integral`: DLMF 8.6.4 on
  `slitPlane`.
* `Complex.upperIncompleteGammaLog_neg_log_add_pi_mul_I` and
  `Complex.upperIncompleteGammaLog_neg_log_sub_pi_mul_I`: DLMF 8.6.9, for the two signs.

## References

* NIST *Digital Library of Mathematical Functions*, §8.6(i)–(ii), 8.6.4 and 8.6.9,
  <https://dlmf.nist.gov/8.6>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (11.10), p. 279.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Complex

/-- **DLMF 8.6.4 along a rotated ray.** For `Re a < 1`, `|θ| < π` and `|Im w + θ| < π/2`,
`Γ(a, e^w) = e^{−e^w} Γ(1 − a)⁻¹ ∫ t^{−a} e^{−e^w t}/(1 + t) dt`, where the integral is taken along
the ray from `0` to `∞ e^{iθ}` and the left side is the continuation of `Γ(a, ·)` to the
logarithmic plane. -/
theorem upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace {a w : ℂ} (ha : a.re < 1)
    {θ : ℝ} (hθ : |θ| < π) (hw : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog a w =
      cexp (-cexp w) / Gamma (1 - a) *
        TauCeti.rayLaplace (fun t => t ^ (-a) / (1 + t)) θ w := by
  have hker : (fun t : ℂ => t ^ (-a) / (1 + t)) =
      fun t => t ^ ((1 - a) - 1) * (1 + t) ^ (-1 : ℂ) := by
    funext t
    rw [cpow_neg_one, div_eq_mul_inv, sub_sub_cancel_left]
  rw [hker]
  set S : Set ℂ := {u | |u.im + θ| < π / 2} with hS
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSc : IsPreconnected S := by
    simpa [preimage, hS] using
      ((TauCeti.convex_setOf_abs_im_lt (π / 2)).translate_preimage_left (θ * I)).isPreconnected
  -- both sides are holomorphic on the strip, and they agree where it meets `|Im u| < π/2`
  have hL : AnalyticOnNhd ℂ (upperIncompleteGammaLog a) S :=
    (differentiable_upperIncompleteGammaLog a).differentiableOn.analyticOnNhd hSo
  have hR : AnalyticOnNhd ℂ (fun u => cexp (-cexp u) / Gamma (1 - a) *
      TauCeti.rayLaplace (fun t => t ^ ((1 - a) - 1) * (1 + t) ^ (-1 : ℂ)) θ u) S :=
    (DifferentiableOn.mul (by fun_prop)
      (differentiableOn_rayLaplace_cpow_mul_one_add_cpow (1 - a) (-1) θ)).analyticOnNhd hSo
  have hθ2 : |θ / 2| < π / 2 := by
    rw [abs_div, abs_two]
    linarith
  have hu₀ : (-(θ / 2 : ℝ) * I : ℂ) ∈ S := by
    simp only [hS, mem_ofPred_eq]
    convert hθ2 using 2
    simp
    ring
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hSc hu₀ ?_ hw
  have h0 : ∀ᶠ u in 𝓝 (-(θ / 2 : ℝ) * I : ℂ), |u.im| < π / 2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [abs_div] using hθ2)
  filter_upwards [h0, hSo.mem_nhds hu₀] with u hu huS
  rw [eqOn_rayLaplace_cpow_mul_one_add_cpow (1 - a) (-1) hθ (θ' := 0) (by simp [Real.pi_pos])
      ⟨huS, by simpa using hu⟩,
    upperIncompleteGammaLog_eq_upperIncompleteGamma_exp a (hu.trans (half_lt_self Real.pi_pos)),
    upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral ha (re_exp_pos_of_abs_im_lt hu),
    ← hker, TauCeti.rayLaplace_zero_angle]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  ring

/-- **DLMF 8.6.4** on the cut plane: for `Re a < 1` and `z ∈ slitPlane`,
`Γ(a, z) = z^a e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−t}/(z + t) dt`. -/
theorem upperIncompleteGamma_eq_cpow_mul_exp_neg_div_Gamma_mul_integral {a z : ℂ} (ha : a.re < 1)
    (hz : z ∈ slitPlane) :
    upperIncompleteGamma a z =
      z ^ a * cexp (-z) / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-t) / (z + t) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have harg : z.arg ≠ π := (mem_slitPlane_iff_arg.1 hz).1
  have hθ : |-z.arg| < π := by
    rw [abs_neg, abs_lt]
    exact ⟨neg_pi_lt_arg z, (arg_le_pi z).lt_of_ne harg⟩
  -- take the ray `θ = −arg z`, on which `z t` is positive
  rw [← upperIncompleteGammaLog_log hz,
    upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace ha hθ
      (by rw [log_im, add_neg_cancel, abs_zero]; positivity),
    exp_log hz0, TauCeti.rayLaplace_def]
  have hphase : cexp ((-z.arg : ℝ) * I) = ‖z‖ / z := by
    rw [ofReal_neg, neg_mul, Complex.exp_neg, exp_arg_mul_I hz0, inv_div]
  have hexp : cexp (log z + (-z.arg : ℝ) * I) = ‖z‖ := by
    rw [Complex.exp_add, exp_log hz0, hphase, mul_div_cancel₀ _ hz0]
  -- substitute `t = |z| r`
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ => cexp (-t) * ((t / z : ℂ) ^ (-a) / (1 + t / z))) 0 hr
  rw [mul_zero] at hsub
  have hint : ∫ r in Ioi (0 : ℝ), cexp (-(cexp (log z + (-z.arg : ℝ) * I) * r)) •
      ((r * cexp ((-z.arg : ℝ) * I)) ^ (-a) / (1 + r * cexp ((-z.arg : ℝ) * I))) =
      ‖z‖⁻¹ • ∫ t in Ioi (0 : ℝ), cexp (-t) * ((t / z : ℂ) ^ (-a) / (1 + t / z)) := by
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [hexp, hphase, smul_eq_mul, ofReal_mul]
    rw [show (r : ℂ) * (‖z‖ / z) = ‖z‖ * r / z by ring]
  have hterm : ∫ t in Ioi (0 : ℝ), cexp (-t) * ((t / z : ℂ) ^ (-a) / (1 + t / z)) =
      z ^ a * z * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-t) / (z + t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hpow : (t / z : ℂ) ^ (-a) = (t : ℂ) ^ (-a) * z ^ a := by
      rw [div_eq_mul_inv, ofReal_mul_cpow (le_of_lt ht), inv_cpow _ _ harg, cpow_neg z, inv_inv]
    have hzt : z + t ≠ 0 := by
      rw [add_comm]
      exact slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz (le_of_lt ht))
    simp only [hpow]
    field_simp
  rw [hint, hterm, hphase, real_smul, smul_eq_mul, ofReal_inv]
  have : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  field_simp

/-- The two signs of DLMF 8.6.9 at once: `s = ±π`, and the ray is `θ` in the variable of DLMF. -/
private theorem upperIncompleteGammaLog_neg_log_add_mul_I {a z : ℂ} (ha : -1 < a.re) (hz : z ≠ 0)
    {s θ : ℝ} (hs : cexp (s * I) = -1) (hθs : |θ - s| < π) (hθ₁ : -π < θ) (hθ₂ : θ ≤ π)
    (h : |z.arg + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (log z + s * I) =
      cexp z * cexp (-(s * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ (log z) := by
  have hexp : cexp (log z + s * I) = -z := by
    rw [Complex.exp_add, exp_log hz, hs, mul_neg_one]
  have hphase : cexp ((θ - s : ℝ) * I) = -cexp (θ * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, hs, div_neg, div_one]
  have hrot : cexp (log z + s * I + (θ - s : ℝ) * I) = cexp (log z + θ * I) := by
    push_cast
    ring_nf
  rw [upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (by simpa [neg_lt] using ha) hθs
      (by simpa [add_assoc, log_im] using h), hexp, neg_neg, sub_neg_eq_add, neg_neg,
    TauCeti.rayLaplace_def, TauCeti.rayLaplace_def, hrot, mul_div_right_comm, mul_assoc]
  congr 1
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm, hphase, neg_mul, ← mul_neg, ← integral_neg,
    ← integral_const_mul (cexp (-(s * I * a)))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  -- on the ray, `(−t)^a = e^{−sia} t^a`
  have hpow : (r * -cexp (θ * I)) ^ a = cexp (-(s * I * a)) * (r * cexp (θ * I)) ^ a := by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hθs
    rw [← hphase, ofReal_mul_cpow (le_of_lt hr), ofReal_mul_cpow (le_of_lt hr),
      cpow_def_of_ne_zero (exp_ne_zero _), cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by simpa using h₁) (by simpa using h₂.le), log_exp (by simpa) (by simpa),
      mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hden : 1 + r * -cexp (θ * I) = -(r * cexp (θ * I) - 1) := by ring
  simp only [smul_eq_mul, hpow, hden, div_neg]
  ring

/-- **DLMF 8.6.9**, upper sign. For `Re a > −1` and `|arg z + θ| < π/2` with `0 < θ ≤ π`,
`Γ(−a, z e^{πi}) = e^z e^{−πia} Γ(1 + a)⁻¹ ∫ t^a e^{−zt}/(t − 1) dt`, where the integral is taken
along the ray from `0` to `∞ e^{iθ}`, above the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. For `Re z > 0` every small enough `θ > 0` is
allowed. -/
theorem upperIncompleteGammaLog_neg_log_add_pi_mul_I {a z : ℂ} (ha : -1 < a.re) (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioc 0 π) (h : |z.arg + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (log z + π * I) =
      cexp z * cexp (-(π * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ (log z) :=
  upperIncompleteGammaLog_neg_log_add_mul_I ha hz exp_pi_mul_I
    (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩)
    (by linarith [hθ.1, Real.pi_pos]) hθ.2 h

/-- **DLMF 8.6.9**, lower sign. For `Re a > −1` and `|arg z + θ| < π/2` with `−π < θ < 0`,
`Γ(−a, z e^{−πi}) = e^z e^{πia} Γ(1 + a)⁻¹ ∫ t^a e^{−zt}/(t − 1) dt`, where the integral is taken
along the ray from `0` to `∞ e^{iθ}`, below the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. For `Re z > 0` every `θ < 0` close enough to
`0` is allowed. -/
theorem upperIncompleteGammaLog_neg_log_sub_pi_mul_I {a z : ℂ} (ha : -1 < a.re) (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioo (-π) 0) (h : |z.arg + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (log z - π * I) =
      cexp z * cexp (π * I * a) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ (log z) := by
  have key := upperIncompleteGammaLog_neg_log_add_mul_I (s := -π) ha hz
    (by rw [ofReal_neg, neg_mul, exp_neg_pi_mul_I])
    (abs_lt.2 ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩) hθ.1
    (by linarith [hθ.2, Real.pi_pos]) h
  simpa only [ofReal_neg, neg_mul, neg_neg, ← sub_eq_add_neg] using key

end Complex
