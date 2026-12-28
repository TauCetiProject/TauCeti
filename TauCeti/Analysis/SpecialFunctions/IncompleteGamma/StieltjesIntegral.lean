/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.IncompleteGamma
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Integrals
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The upper incomplete Gamma function as an integral of Stieltjes type

For `Re a < 1`, the kernel `t^{−a}/(1 + t)` is holomorphic on the slit plane, so the integral in

`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`   (`Re z > 0`)

may be taken along any ray `arg t = θ` with `|θ| < π`. The rotated integral converges for
`|arg z + θ| < π/2`, where `arg z` is continued beyond the principal range, and it represents the
continuation `Complex.upperIncompleteGammaLog` of `Γ(a, ·)` to the logarithmic plane there.
Together the rays cover `|arg z| < 3π/2`.

For the argument `z e^{±πi}`, on the far side of the cut, the substitution `t ↦ −t` gives the
integral of `t^a e^{−zt}/(t − 1)` of DLMF 8.6.9, along a ray that avoids the pole at `t = 1`.

On the cut plane, DLMF 8.6.4 with the integral of `t^{−a} e^{−t}/(z + t)` over the positive axis is
the case `b = a` of the Laplace integral of Tricomi's function, by
`U(1 − a, 1 − a, z) = e^z Γ(a, z)`.

## Main results

* `Complex.upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace`: the integral along the
  ray `θ`, on the strip `|Im w + θ| < π/2`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_exp_neg_div_Gamma_mul_integral`: DLMF 8.6.4 on
  `slitPlane`.
* `Complex.upperIncompleteGammaLog_neg_add_pi_mul_I` and
  `Complex.upperIncompleteGammaLog_neg_sub_pi_mul_I`: DLMF 8.6.9 on the logarithmic plane, for the
  two signs.
* `Complex.upperIncompleteGammaLog_neg_log_add_pi_mul_I` and
  `Complex.upperIncompleteGammaLog_neg_log_sub_pi_mul_I`: the same at `w = log z`, in the variable
  `z` of DLMF.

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
  -- both sides are `e^{−z} U(1 − a, 1 − a, z)`
  have h := (kummerU_self (1 - a) hz).symm.trans
    (kummerU_eq_cpow_mul_integral (b := 1 - a) (by simpa using ha) hz)
  simp only [sub_sub_cancel, sub_sub_cancel_left, sub_self, zero_sub, cpow_neg_one,
    ← div_eq_mul_inv, add_comm _ z] at h
  rw [mul_div_right_comm, mul_right_comm, ← h, mul_right_comm, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

/-- The two signs of DLMF 8.6.9 at once: `s = ±π`, and the ray is `θ` in the variable of DLMF. -/
private theorem upperIncompleteGammaLog_neg_add_mul_I {a w : ℂ} (ha : -1 < a.re)
    {s θ : ℝ} (hs : cexp (s * I) = -1) (hθs : |θ - s| < π) (hθ : θ ∈ Ioc (-π) π)
    (h : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (w + s * I) =
      cexp (cexp w) * cexp (-(s * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ w := by
  have hexp : cexp (w + s * I) = -cexp w := by
    rw [Complex.exp_add, hs, mul_neg_one]
  have hphase : cexp ((θ - s : ℝ) * I) = -cexp (θ * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, hs, div_neg, div_one]
  have hrot : cexp (w + s * I + (θ - s : ℝ) * I) = cexp (w + θ * I) := by
    push_cast
    ring_nf
  rw [upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (by simpa [neg_lt] using ha) hθs
      (by simpa [add_assoc] using h), hexp, neg_neg, sub_neg_eq_add, neg_neg,
    TauCeti.rayLaplace_def, TauCeti.rayLaplace_def, hrot, mul_div_right_comm, mul_assoc]
  congr 1
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm, hphase, neg_mul, ← mul_neg, ← integral_neg,
    ← integral_const_mul (cexp (-(s * I * a)))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  -- on the ray, `(−t)^a = e^{−sia} t^a`
  have hpow : (r * -cexp (θ * I)) ^ a = cexp (-(s * I * a)) * (r * cexp (θ * I)) ^ a := by
    have hneg : cexp ((-s : ℝ) * I) = -1 := by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, hs, inv_neg_one]
    have harg := (arg_mul_exp_mul_I_eq_add_iff (z := r * cexp (θ * I)) (φ := -s)
      (mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hr)) (exp_ne_zero _))).2 <| by
        rw [arg_ofReal_mul_exp_mul_I hr hθ, ← sub_eq_add_neg]
        exact Ioo_subset_Ioc_self (abs_lt.1 hθs)
    have key := TauCeti.mul_exp_mul_I_cpow_of_arg_eq harg a
    rwa [hneg, mul_neg_one, ← mul_neg, ofReal_neg, neg_mul, neg_mul] at key
  have hden : 1 + r * -cexp (θ * I) = -(r * cexp (θ * I) - 1) := by ring
  simp only [smul_eq_mul, hpow, hden, div_neg]
  ring

/-- **DLMF 8.6.9**, upper sign, on the logarithmic plane. For `Re a > −1` and `|Im w + θ| < π/2`
with `0 < θ ≤ π`,
`Γ(−a, e^w e^{πi}) = e^{e^w} e^{−πia} Γ(1 + a)⁻¹ ∫ t^a e^{−e^w t}/(t − 1) dt`, where the integral is
taken along the ray from `0` to `∞ e^{iθ}`, above the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. -/
theorem upperIncompleteGammaLog_neg_add_pi_mul_I {a w : ℂ} (ha : -1 < a.re)
    {θ : ℝ} (hθ : θ ∈ Ioc 0 π) (h : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (w + π * I) =
      cexp (cexp w) * cexp (-(π * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ w :=
  upperIncompleteGammaLog_neg_add_mul_I ha exp_pi_mul_I
    (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩)
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ h

/-- **DLMF 8.6.9**, lower sign, on the logarithmic plane. For `Re a > −1` and `|Im w + θ| < π/2`
with `−π < θ < 0`,
`Γ(−a, e^w e^{−πi}) = e^{e^w} e^{πia} Γ(1 + a)⁻¹ ∫ t^a e^{−e^w t}/(t − 1) dt`, where the integral is
taken along the ray from `0` to `∞ e^{iθ}`, below the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. -/
theorem upperIncompleteGammaLog_neg_sub_pi_mul_I {a w : ℂ} (ha : -1 < a.re)
    {θ : ℝ} (hθ : θ ∈ Ioo (-π) 0) (h : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (w - π * I) =
      cexp (cexp w) * cexp (π * I * a) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ w := by
  have key := upperIncompleteGammaLog_neg_add_mul_I (s := -π) ha
    (by rw [ofReal_neg, neg_mul, exp_neg_pi_mul_I])
    (abs_lt.2 ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)
    ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ h
  simpa only [ofReal_neg, neg_mul, neg_neg, ← sub_eq_add_neg] using key

/-- **DLMF 8.6.9**, upper sign. For `Re a > −1` and `|arg z + θ| < π/2` with `0 < θ ≤ π`,
`Γ(−a, z e^{πi}) = e^z e^{−πia} Γ(1 + a)⁻¹ ∫ t^a e^{−zt}/(t − 1) dt`, where the integral is taken
along the ray from `0` to `∞ e^{iθ}`, above the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. For `Re z > 0` every small enough `θ > 0` is
allowed. -/
theorem upperIncompleteGammaLog_neg_log_add_pi_mul_I {a z : ℂ} (ha : -1 < a.re) (hz : z ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Ioc 0 π) (h : |z.arg + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (log z + π * I) =
      cexp z * cexp (-(π * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ (log z) := by
  have key := upperIncompleteGammaLog_neg_add_pi_mul_I (w := log z) ha hθ (by rwa [log_im])
  rwa [exp_log hz] at key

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
  have key := upperIncompleteGammaLog_neg_sub_pi_mul_I (w := log z) ha hθ (by rwa [log_im])
  rwa [exp_log hz] at key

end Complex
