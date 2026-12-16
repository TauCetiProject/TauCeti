/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.LaplaceTransform.Bromwich

/-!
# Haar's method

Haar's method gives the behaviour as `t → +∞` of an inverse Laplace transform
`q(t) = (2πi)⁻¹ ∫_{c-i∞}^{c+i∞} e^{tz} Q(z) dz` by comparing `Q` on the line `Re z = c` with a
function `F` whose inverse transform `f` is known. If the difference `Q - F` is integrable along
the line, then `q(t) = f(t) + o(e^{ct})`; if also the derivatives of `Q - F` along the line up to
order `m` are integrable, then `q(t) = f(t) + o(t^{-m} e^{ct})` (DLMF 2.4.6–2.4.9).

The inverse transforms are improper integrals, the limits as `η → ∞` of the symmetric truncations
`(2πi)⁻¹ ∫_{c-iη}^{c+iη}`, as in `TauCeti.tendsto_inverseLaplace_of_differentiableAt`; neither
`Q` nor `F` is assumed integrable along the line. Only the values on the line enter, except in the
last statement, where `Q` and `F` are holomorphic at the points of the line and their complex
derivatives are used.

## Main results

* `TauCeti.sub_eq_integral_of_tendsto_inverseLaplace`: the difference `q(t) - f(t)` is the
  absolutely convergent integral `(2π)⁻¹ ∫ e^{t(c+iy)} (Q - F)(c + iy) dy` (DLMF 2.4.6–2.4.7).
* `TauCeti.isLittleO_exp_of_tendsto_inverseLaplace`: `q(t) - f(t) = o(e^{ct})` (DLMF 2.4.8).
* `TauCeti.isLittleO_exp_div_pow_of_tendsto_inverseLaplace`,
  `TauCeti.isLittleO_exp_div_pow_of_tendsto_inverseLaplace_of_analyticAt`:
  `q(t) - f(t) = o(t^{-m} e^{ct})` (DLMF 2.4.9), under hypotheses on the derivatives along the
  line, respectively on the complex derivatives.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(ii), <https://dlmf.nist.gov/2.4.ii>, equations 2.4.6–2.4.9.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/AsymptoticApproximations/Integrals/Watson.lean` (`haar_sub`, `haar_isLittleO`,
`haar_isLittleO_pow'`), where the integrals of the difference are assumed to converge uniformly
for large `t`; here the difference is integrable.
-/

public section

open MeasureTheory Set Filter Complex Asymptotics
open scoped Topology Real FourierTransform

namespace TauCeti

variable {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ}

/-- Multiplying by `e^{t(c+iy)}` does not change integrability along the line `Re z = c`. -/
private theorem intervalIntegrable_cexp_mul_iff {G : ℝ → ℂ} (t a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ cexp (t * (c + y * I)) * G y * I) volume a b ↔
      IntervalIntegrable G volume a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.continuousOn_mul (by fun_prop)).mul_const I⟩
  refine (h.continuousOn_mul (g := fun y : ℝ ↦ cexp (-(t * (c + y * I))) * -I)
    (by fun_prop)).congr fun y _ ↦ ?_
  have hI := I_mul_I
  have he : cexp (-(t * (c + y * I))) * cexp (t * (c + y * I)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-G y * (I * I)) * he - G y * hI

/-- **The difference of two inverse Laplace transforms** (DLMF 2.4.6–2.4.7). Let the symmetric
truncations of the Bromwich integrals of `Q` and of `F` on the line `Re z = c` tend to `v` and to
`w` at `t`. If `F` is locally integrable and `Q - F` is integrable along the line, then
`v - w = (2π)⁻¹ ∫ e^{t(c+iy)} (Q - F)(c + iy) dy`. -/
theorem sub_eq_integral_of_tendsto_inverseLaplace {t : ℝ} {v w : ℂ}
    (hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hq : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 v))
    (hf : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 w)) :
    v - w = (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (c + y * I)) * (Q (c + y * I) - F (c + y * I)) := by
  have he : Integrable fun y : ℝ ↦ cexp (t * (c + y * I)) * (Q - F) (c + y * I) := by
    refine hQF.bdd_mul (c := Real.exp (t * c)) (by fun_prop) (.of_forall fun y ↦ ?_)
    simp [norm_exp]
  refine tendsto_nhds_unique (hq.sub hf)
    ((tendsto_inverseLaplace_of_integrable he).congr fun η ↦ ?_)
  have hFi : IntervalIntegrable (fun y : ℝ ↦ F (c + y * I)) volume (-η) η :=
    (hF.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hQi : IntervalIntegrable (fun y : ℝ ↦ Q (c + y * I)) volume (-η) η := by
    simpa only [sub_add_cancel] using hQF.intervalIntegrable.add hFi
  rw [← mul_sub, ← intervalIntegral.integral_sub ((intervalIntegrable_cexp_mul_iff t _ _).mpr hQi)
    ((intervalIntegrable_cexp_mul_iff t _ _).mpr hFi)]
  simp only [Pi.sub_apply, mul_sub, sub_mul]

/-- If `F` is not locally integrable along the line while `Q - F` is integrable, then the truncated
Bromwich integrals of `Q` and `F` are eventually both `0` by convention, and so are their limits. -/
private theorem eq_of_not_locallyIntegrable {t : ℝ} {v w : ℂ}
    (hF : ¬ LocallyIntegrable fun y : ℝ ↦ F (c + y * I))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hq : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 v))
    (hf : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 w)) : v = w := by
  have hev : ∀ᶠ η : ℝ in atTop,
      ¬ IntervalIntegrable (fun y : ℝ ↦ F (c + y * I)) volume (-η) η := by
    by_contra h
    refine hF (locallyIntegrable_iff.mpr fun K hK ↦ ?_)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨η, hη, hRη⟩ := ((not_eventually.mp h).and_eventually
      (eventually_ge_atTop (max R 0 + 1))).exists
    have h0 : (0 : ℝ) ≤ η := by linarith [le_max_right R 0]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (not_not.mp hη)).mono_set fun y hy ↦ ?_
    have hy' := hR hy
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hy'
    have := le_max_left R 0
    exact ⟨by linarith, by linarith⟩
  have hzero {G : ℂ → ℂ} {u : ℂ}
      (hG : ∀ᶠ η : ℝ in atTop, ¬ IntervalIntegrable (fun y : ℝ ↦ G (c + y * I)) volume (-η) η)
      (hu : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
        ∫ y in -η..η, cexp (t * (c + y * I)) * G (c + y * I) * I) atTop (𝓝 u)) : u = 0 := by
    refine tendsto_nhds_unique (hu.congr' ?_) tendsto_const_nhds
    filter_upwards [hG] with η hη
    rw [intervalIntegral.integral_undef (mt (intervalIntegrable_cexp_mul_iff t _ _).mp hη),
      mul_zero]
  rw [hzero hev hf]
  refine hzero (hev.mono fun η hη h ↦ hη ?_) hq
  simpa only [sub_sub_cancel] using h.sub hQF.intervalIntegrable

/-- The integral of `sub_eq_integral_of_tendsto_inverseLaplace` as a Fourier transform. -/
private theorem integral_cexp_mul_eq_fourier (D : ℝ → ℂ) (t : ℝ) :
    ∫ y : ℝ, cexp (t * (c + y * I)) * D y = cexp (c * t) * 𝓕 D (-((2 * π)⁻¹ * t)) := by
  have h := integral_exp_smul_eq_fourier D (-t)
  rw [smul_eq_mul, mul_neg] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- If the Fourier transform of the difference along the line is `o(g)` as the frequency tends to
infinity, then `q(t) - f(t) = o(e^{ct} g(t))`. -/
private theorem isLittleO_of_fourier {g : ℝ → ℝ}
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hg : (fun t : ℝ ↦ 𝓕 (fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) (-((2 * π)⁻¹ * t)))
      =o[atTop] g)
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) * g t := by
  by_cases hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I)
  · have h1 : (fun t : ℝ ↦ (2 * π : ℂ)⁻¹ * cexp (c * t)) =O[atTop] fun t ↦ Real.exp (c * t) := by
      refine IsBigO.const_mul_left (.of_norm_le fun t ↦ ?_) _
      simp [norm_exp]
    refine (h1.mul_isLittleO hg).congr' ?_ .rfl
    filter_upwards [hq, hf] with t hqt hft
    rw [sub_eq_integral_of_tendsto_inverseLaplace hF hQF hqt hft, integral_cexp_mul_eq_fourier,
      mul_assoc]
  · refine (isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [hq, hf] with t hqt hft
    rw [eq_of_not_locallyIntegrable hF hQF hqt hft, sub_self]

/-- The frequency `-(2π)⁻¹ t` tends to infinity with `t`. -/
private theorem tendsto_neg_inv_two_pi_mul_atTop :
    Tendsto (fun t : ℝ ↦ -((2 * π)⁻¹ * t)) atTop (cocompact ℝ) :=
  (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (by positivity))).mono_right atBot_le_cocompact

/-- **Haar's method** (DLMF 2.4.8). Let the symmetric truncations of the Bromwich integrals of `Q`
and of `F` on the line `Re z = c` tend to `q t` and to `f t` for all large `t`. If `Q - F` is
integrable along the line, then `q(t) = f(t) + o(e^{ct})` as `t → +∞`. -/
theorem isLittleO_exp_of_tendsto_inverseLaplace
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) := by
  have h := isLittleO_of_fourier (g := fun _ ↦ 1) hQF ((isLittleO_one_iff ℝ).mpr
    ((Real.zero_at_infty_fourier _).comp tendsto_neg_inv_two_pi_mul_atTop)) hq hf
  simpa only [mul_one] using h

/-- **Haar's method with `m` derivatives** (DLMF 2.4.9). Let the symmetric truncations of the
Bromwich integrals of `Q` and of `F` on the line `Re z = c` tend to `q t` and to `f t` for all
large `t`. If the function `y ↦ Q(c + iy) - F(c + iy)` is `m` times differentiable and its
derivatives of order at most `m` are integrable, then `q(t) = f(t) + o(t^{-m} e^{ct})` as
`t → +∞`. -/
theorem isLittleO_exp_div_pow_of_tendsto_inverseLaplace {m : ℕ}
    (hD : ∀ j < m, Differentiable ℝ
      (iteratedDeriv j fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)))
    (hQF : ∀ j ≤ m, Integrable (iteratedDeriv j fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)))
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  refine isLittleO_of_fourier (by simpa using hQF 0 m.zero_le) ?_ hq hf
  refine ((isLittleO_fourier_of_integrable_iteratedDeriv hD hQF).comp_tendsto
    tendsto_neg_inv_two_pi_mul_atTop).trans_isBigO ?_
  refine .of_bound ((2 * π) ^ m) (.of_forall fun t ↦ le_of_eq ?_)
  simp only [Function.comp_apply, norm_inv, norm_pow, norm_neg, norm_mul, mul_pow, mul_inv,
    inv_pow, inv_inv, norm_norm, Real.norm_of_nonneg Real.pi_nonneg, Real.norm_ofNat]

/-- **Haar's method with `m` derivatives, for holomorphic functions** (DLMF 2.4.9). Let `Q` and `F`
be holomorphic at every point of the line `Re z = c`, and let the symmetric truncations of their
Bromwich integrals on this line tend to `q t` and to `f t` for all large `t`. If `Q⁽ʲ⁾ - F⁽ʲ⁾` is
integrable along the line for every `j ≤ m`, then `q(t) = f(t) + o(t^{-m} e^{ct})` as
`t → +∞`. -/
theorem isLittleO_exp_div_pow_of_tendsto_inverseLaplace_of_analyticAt {m : ℕ}
    (hQ : ∀ y : ℝ, AnalyticAt ℂ Q (c + y * I)) (hF : ∀ y : ℝ, AnalyticAt ℂ F (c + y * I))
    (hQF : ∀ j ≤ m, Integrable fun y : ℝ ↦
      iteratedDeriv j Q (c + y * I) - iteratedDeriv j F (c + y * I))
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  have hA (y : ℝ) : AnalyticAt ℂ (Q - F) (c + y * I) := (hQ y).sub (hF y)
  have hl : ContDiff ℝ m fun y : ℝ ↦ (c : ℂ) + y * I :=
    contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  have hcd : ContDiff ℝ m fun y : ℝ ↦ Q (c + y * I) - F (c + y * I) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      ((hA y).contDiffAt.restrict_scalars ℝ).comp y hl.contDiffAt
  refine isLittleO_exp_div_pow_of_tendsto_inverseLaplace
    (fun j hj ↦ hcd.differentiable_iteratedDeriv j (mod_cast hj)) (fun j hj ↦ ?_) hq hf
  have h := iteratedDeriv_comp_ofReal_add_mul_I hA j
  simp only [Pi.sub_apply, smul_eq_mul] at h
  rw [h]
  refine ((hQF j hj).const_mul (I ^ j)).congr (.of_forall fun y ↦ ?_)
  simp only [iteratedDeriv_sub (hQ y).contDiffAt (hF y).contDiffAt]

end TauCeti
