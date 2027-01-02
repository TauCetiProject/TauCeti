/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.IncompleteGamma
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The upper incomplete Gamma function as an integral of Stieltjes type

For `Re a < 1`, the kernel `t^{−a}/(1 + t)` is holomorphic on the slit plane, so the integral in

`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`   (`Re z > 0`)

may be taken along any ray `arg t = θ` with `|θ| < π`. The rotated integral converges for
`|arg z + θ| < π/2`, where `arg z` is continued beyond the principal range, and it represents the
continuation `Complex.upperIncompleteGammaLog` of `Γ(a, ·)` to the logarithmic plane there.
Together the rays cover `|arg z| < 3π/2`. This is the case `b = a` of the rotated Laplace integral
of Tricomi's function, by `U(1 − a, 1 − a, z) = e^z Γ(a, z)`. The displayed formula is the ray
`θ = 0`.

For `Re a > −1`, the substitution `t ↦ −t` turns this into the integral of `t^a e^{−zt}/(t − 1)` of
DLMF 8.6.9, which represents `Γ(−a, ·)` at the logarithmic coordinate `w ± πi`, where `z = e^w`. The
integral is taken along a ray `arg t = θ` that avoids the pole at `t = 1`: above it (`0 < θ ≤ π`)
for `w + πi`, and below it (`−π < θ < 0`) for `w − πi`, with `|Im w + θ| < π/2` in both cases.

On the cut plane, for `Re a < 1`, DLMF 8.6.4 with the integral of `t^{−a} e^{−t}/(z + t)` over the
positive axis is the same case of the rescaled Laplace integral of Tricomi's function on
`slitPlane`.

## Main results

* `Complex.upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace`: the integral along the
  ray `θ`, on the strip `|Im w + θ| < π/2`, for `Re a < 1`.
* `Complex.upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral`: its case `θ = 0`, for
  `Re a < 1` and `Re z > 0`.
* `Complex.upperIncompleteGamma_eq_cpow_mul_exp_neg_div_Gamma_mul_integral`: DLMF 8.6.4 for
  `Re a < 1` on `slitPlane`.
* `Complex.integrableOn_cexp_neg_mul_smul_ray_cpow_div_sub_one`: absolute convergence of the
  integral of DLMF 8.6.9 along every ray that avoids the pole, for `Re a > −1`.
* `Complex.upperIncompleteGammaLog_neg_add_pi_mul_I` and
  `Complex.upperIncompleteGammaLog_neg_sub_pi_mul_I`: DLMF 8.6.9 on the logarithmic plane, for the
  two signs and `Re a > −1`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.6(i)–(ii), 8.6.4 and 8.6.9,
  <https://dlmf.nist.gov/8.6>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (11.10), p. 279.
* N. M. Temme, *Uniform asymptotics for the incomplete gamma functions starting from negative
  values of the parameters*, Methods Appl. Anal. 3 (1996), 335–344, §3, (3.1)–(3.3): both signs of
  DLMF 8.6.9, by rotating the path of integration.
-/

public section

open MeasureTheory Set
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
  -- both sides are `e^{−e^w} U(1 − a, 1 − a, e^w)`
  have h := (kummerULog_self (1 - a) w).symm.trans
    (kummerULog_eq_inv_Gamma_mul_rayLaplace (b := 1 - a) (by simpa using ha) hθ hw)
  simp only [sub_sub_cancel, sub_sub_cancel_left, sub_self, zero_sub, cpow_neg_one,
    ← div_eq_mul_inv] at h
  have he : cexp (-cexp w) * cexp (cexp w) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination cexp (-cexp w) * h - upperIncompleteGammaLog a w * he

/-- **DLMF 8.6.4** on the right half-plane: for `Re a < 1` and `Re z > 0`,
`Γ(a, z) = e^{−z} Γ(1 − a)⁻¹ ∫₀^∞ t^{−a} e^{−zt}/(1 + t) dt`. -/
theorem upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral {a z : ℂ} (ha : a.re < 1)
    (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      cexp (-z) / Gamma (1 - a) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(z * t)) / (1 + t) := by
  -- the ray `θ = 0` at `w = log z`
  have hzs : z ∈ slitPlane := Or.inl hz
  have h := upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (w := log z) (θ := 0) ha
    (by simp [Real.pi_pos]) (by simpa [log_im] using abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  simpa only [upperIncompleteGammaLog_log hzs, TauCeti.rayLaplace_zero_angle,
    exp_log (slitPlane_ne_zero hzs), smul_eq_mul, mul_div_left_comm, mul_div_assoc] using h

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
  have he : cexp (-z) * cexp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination cexp (-z) * h - upperIncompleteGamma a z * he

/-- **Convergence of DLMF 8.6.9 along a ray.** For `Re a > −1`, `0 < |θ| ≤ π` and `Re w > 0`, the
integrand `e^{−wr} q(r e^{iθ})` of `TauCeti.rayLaplace`, with `q(t) = t^a/(t − 1)`, is absolutely
integrable on `(0, ∞)`. For `θ = 0` the ray meets the pole at `t = 1`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_cpow_div_sub_one {a : ℂ} (ha : -1 < a.re) {θ : ℝ}
    (hθ₀ : θ ≠ 0) (hθ : |θ| ≤ π) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ a / (r * cexp (θ * I) - 1))) (Ioi 0) := by
  obtain ⟨hθ₁, hθ₂⟩ := abs_le.1 hθ
  -- the opposite ray `φ` avoids the negative axis, and `t^a` is a multiple of `(−t)^a` along it
  obtain ⟨φ, hφ, hexp⟩ : ∃ φ : ℝ, |φ| < π ∧ cexp (φ * I) = -cexp (θ * I) := by
    rcases hθ₀.lt_or_gt with h | h
    · refine ⟨θ + π, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
    · refine ⟨θ - π, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [ofReal_sub, sub_mul, Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]
  refine IntegrableOn.congr_fun ((integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow
    (a := a + 1) (by simpa [neg_lt_iff_pos_add] using ha) (-1) hφ hw).const_mul
      (-(cexp (θ * I) ^ a / cexp (φ * I) ^ a))) (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  have hden : r * cexp (θ * I) - 1 = -(1 + r * cexp (φ * I)) := by rw [hexp]; ring
  simp only [add_sub_cancel_right, cpow_neg_one, ofReal_mul_cpow hr.le, hden, smul_eq_mul]
  field_simp

/-- The substitution `t ↦ −t = t e^{−is}`, `s = ±π`, in the ray integral of `t^a/(1 + t)`: the ray
`θ − s` at `w + si` becomes the ray `θ` at `w`. -/
private theorem rayLaplace_cpow_div_one_add_sub {s θ : ℝ} (hs : cexp (s * I) = -1)
    (hθs : |θ - s| < π) (hθ : θ ∈ Ioc (-π) π) (a w : ℂ) :
    TauCeti.rayLaplace (fun t => t ^ a / (1 + t)) (θ - s) (w + s * I) =
      cexp (-(s * I * a)) * TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ w := by
  have hphase : cexp ((θ - s : ℝ) * I) = -cexp (θ * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, hs, div_neg, div_one]
  have hrot : cexp (w + s * I + (θ - s : ℝ) * I) = cexp (w + θ * I) := by
    push_cast
    ring_nf
  -- on the ray, `(−t)^a = e^{−sia} t^a`
  have hpow (r : ℝ) (hr : 0 < r) :
      (r * -cexp (θ * I)) ^ a = cexp (-(s * I * a)) * (r * cexp (θ * I)) ^ a := by
    have hneg : cexp ((-s : ℝ) * I) = -1 := by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, hs, inv_neg_one]
    have harg := (arg_mul_exp_mul_I_eq_add_iff (z := r * cexp (θ * I)) (φ := -s)
      (mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _))).2 <| by
        rw [arg_ofReal_mul_exp_mul_I hr hθ, ← sub_eq_add_neg]
        exact Ioo_subset_Ioc_self (abs_lt.1 hθs)
    have key := TauCeti.mul_exp_mul_I_cpow_of_arg_eq harg a
    rwa [hneg, mul_neg_one, ← mul_neg, ofReal_neg, neg_mul, neg_mul] at key
  have hint : ∫ r in Ioi (0 : ℝ), cexp (-(cexp (w + θ * I) * r)) •
        ((r * -cexp (θ * I)) ^ a / (1 + r * -cexp (θ * I))) =
      -cexp (-(s * I * a)) * ∫ r in Ioi (0 : ℝ), cexp (-(cexp (w + θ * I) * r)) •
        ((r * cexp (θ * I)) ^ a / (r * cexp (θ * I) - 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hden : 1 + r * -cexp (θ * I) = -(r * cexp (θ * I) - 1) := by ring
    simp only [smul_eq_mul, hpow r hr, hden, div_neg]
    ring
  rw [TauCeti.rayLaplace_def, TauCeti.rayLaplace_def, hrot, hphase, hint, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The two signs of DLMF 8.6.9 at once: `s = ±π`, and the ray is `θ` in the variable of DLMF. -/
private theorem upperIncompleteGammaLog_neg_add_mul_I {a w : ℂ} (ha : -1 < a.re)
    {s θ : ℝ} (hs : cexp (s * I) = -1) (hθs : |θ - s| < π) (hθ : θ ∈ Ioc (-π) π)
    (h : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog (-a) (w + s * I) =
      cexp (cexp w) * cexp (-(s * I * a)) / Gamma (1 + a) *
        TauCeti.rayLaplace (fun t => t ^ a / (t - 1)) θ w := by
  have hexp : cexp (w + s * I) = -cexp w := by
    rw [Complex.exp_add, hs, mul_neg_one]
  have hG := upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (a := -a)
    (w := w + s * I) (θ := θ - s) (by simpa [neg_lt] using ha) hθs (by simpa [add_assoc] using h)
  rw [hexp, neg_neg, neg_neg, sub_neg_eq_add, rayLaplace_cpow_div_one_add_sub hs hθs hθ] at hG
  rw [hG]
  ring

/-- **DLMF 8.6.9**, upper sign, on the logarithmic plane. For `Re a > −1` and `|Im w + θ| < π/2`
with `0 < θ ≤ π`,
`Γ(−a, e^w e^{πi}) = e^{e^w} e^{−πia} Γ(1 + a)⁻¹ ∫ t^a e^{−e^w t}/(t − 1) dt`, where the integral is
taken along the ray from `0` to `∞ e^{iθ}`, above the pole at `t = 1`, and the left side is the
continuation of `Γ(−a, ·)` to the logarithmic plane. For the variable `z ≠ 0` of DLMF take
`w = log z` and rewrite with `Complex.log_im` and `Complex.exp_log`; for `Re z > 0` every small
enough `θ > 0` is then allowed. -/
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
continuation of `Γ(−a, ·)` to the logarithmic plane. For the variable `z ≠ 0` of DLMF take
`w = log z` and rewrite with `Complex.log_im` and `Complex.exp_log`; for `Re z > 0` every `θ < 0`
close enough to `0` is then allowed. -/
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

end Complex
