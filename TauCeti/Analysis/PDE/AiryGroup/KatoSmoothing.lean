/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.PDE.AiryGroup.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Substitution
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Kato's smoothing identity for the Airy group

For a Schwartz function `f` on the line, the solution `u(t) = W(t) f` of the Airy equation
`∂ₜu + ∂ₓ³u = 0` with `u(0) = f` gains one derivative in space, in `L²` in time, at every point:

`∫_ℝ |∂ₓ W(t) f (x)|² dt = ‖f‖₂² / 3` for every `x ∈ ℝ`.

This is the sharp global form, due to Kenig, Ponce and Vega, of the local smoothing effect that
Kato found for the Korteweg–de Vries equation. Writing
`∂ₓ W(t) f (x) = ∫ 𝐞(t Ψ(ξ)) g(ξ) dξ` with `Ψ(ξ) = 4π²ξ³`, so that `2πtΨ(ξ) = t (2πξ)³`, and
`g(ξ) = 2πiξ 𝐞(xξ) 𝓕f(ξ)`, the identity is Plancherel's theorem in `t` after the substitution
`η = Ψ(ξ)` (`TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`): its right-hand side is
`∫ |2πξ 𝓕f(ξ)|² / (12π²ξ²) dξ = ‖𝓕f‖₂² / 3`, and `‖𝓕f‖₂ = ‖f‖₂`. The constant does not depend on
the normalization of the Fourier transform, since both sides are defined without it.

## Main statements

* `SchwartzMap.lintegral_eNorm_deriv_rieszAiry_sq`: `∫ ‖∂ₓ W(t) f (x)‖² dt = ‖f‖₂² / 3`.

## References

* C. E. Kenig, G. Ponce, L. Vega, *Oscillatory integrals and regularity of dispersive equations*,
  Indiana Univ. Math. J. 40 (1991), Theorem 4.1 and identity (4.4).
* T. Kato, *On the Cauchy problem for the (generalized) Korteweg–de Vries equation*, Studies in
  Applied Mathematics, Adv. Math. Suppl. Stud. 8 (1983), Section 6.
-/

public section

open FourierTransform MeasureTheory Real
open scoped ENNReal SchwartzMap

namespace SchwartzMap

/-- The amplitude `2πiξ 𝐞(xξ) 𝓕f(ξ)` of `∂ₓ W(t) f (x)` as an oscillatory integral in `ξ`. -/
private noncomputable def katoAmplitude (f : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : ℂ :=
  (2 * π * Complex.I * ξ) * ((𝐞 (ξ * x) : ℂ) * 𝓕 f ξ)

private theorem norm_katoAmplitude (f : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    ‖katoAmplitude f x ξ‖ = 2 * π * |ξ| * ‖𝓕 f ξ‖ := by
  simp [katoAmplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem integrable_katoAmplitude (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (katoAmplitude f x) := by
  refine (((𝓕 f).integrable_pow_mul volume 1).const_mul (2 * π)).mono' ?_
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · unfold katoAmplitude
    fun_prop
  · rw [norm_katoAmplitude, pow_one, Real.norm_eq_abs, mul_assoc]

/-- The derivative of the Airy evolution is the oscillatory integral of the amplitude
`katoAmplitude` against the phase `𝐞(t · 4π²ξ³) = exp(i t (2πξ)³)`. -/
private theorem deriv_rieszAiry_eq_integral (f : 𝓢(ℝ, ℂ)) (t x : ℝ) :
    deriv (f.rieszAiry 0 t) x = ∫ ξ, 𝐞 (t * (4 * π ^ 2 * ξ ^ 3)) • katoAmplitude f x ξ := by
  rw [f.deriv_rieszAiry (by norm_num) t, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have he : ((2 * π * (t * (4 * π ^ 2 * ξ ^ 3)) : ℝ) : ℂ) = ((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [katoAmplitude, Real.rpow_zero, one_smul, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, he, RCLike.inner_apply, conj_trivial]
  ring_nf

/-- Off `ξ = 0`, the weight `|Ψ'(ξ)| = 12π²ξ²` exactly absorbs the factor `|2πξ|²` of the
amplitude, up to the constant `3`. -/
private theorem eNorm_katoAmplitude_sq_div (f : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖katoAmplitude f x ξ‖ₑ ^ 2 / ‖12 * π ^ 2 * ξ ^ 2‖ₑ = 3⁻¹ * ‖𝓕 f ξ‖ₑ ^ 2 := by
  have hpos : 0 < 12 * π ^ 2 * ξ ^ 2 := by positivity
  have key : ‖katoAmplitude f x ξ‖ ^ 2 / (12 * π ^ 2 * ξ ^ 2) = 3⁻¹ * ‖𝓕 f ξ‖ ^ 2 := by
    rw [norm_katoAmplitude]
    field_simp
    rw [sq_abs]
    ring
  simpa [← ofReal_norm, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
    ENNReal.ofReal_inv_of_pos, hpos, abs_of_pos hpos] using congrArg ENNReal.ofReal key

/-- **Kato's smoothing identity for the Airy group.** For a Schwartz function `f` on the line and
every `x ∈ ℝ`, the solution `W(t) f = e^{-t∂ₓ³} f` of `∂ₜu + ∂ₓ³u = 0` satisfies
`∫_ℝ |∂ₓ W(t) f (x)|² dt = ‖f‖₂² / 3`. -/
theorem lintegral_eNorm_deriv_rieszAiry_sq (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫⁻ t, ‖deriv (f.rieszAiry 0 t) x‖ₑ ^ 2 = 3⁻¹ * eLpNorm f 2 volume ^ 2 := by
  have hΨ : ∀ ξ : ℝ, HasDerivAt (fun ξ ↦ 4 * π ^ 2 * ξ ^ 3) (12 * π ^ 2 * ξ ^ 2) ξ := by
    intro ξ
    convert (hasDerivAt_pow 3 ξ).const_mul (4 * π ^ 2) using 1
    ring
  have hinj : Function.Injective fun ξ : ℝ ↦ 4 * π ^ 2 * ξ ^ 3 :=
    ((Odd.strictMono_pow (by decide : Odd 3)).const_mul (by positivity)).injective
  have hrhs : ∫⁻ ξ, ‖katoAmplitude f x ξ‖ₑ ^ 2 / ‖12 * π ^ 2 * ξ ^ 2‖ₑ =
      3⁻¹ * eLpNorm f 2 volume ^ 2 := by
    rw [lintegral_congr_ae ((Measure.ae_ne volume 0).mono fun ξ hξ ↦
        eNorm_katoAmplitude_sq_div f x hξ),
      lintegral_const_mul' _ _ (by simp),
      ← TauCeti.eLpNorm_two_sq_eq_lintegral (𝓕 f).continuous.aestronglyMeasurable,
      fourier_coe, f.integrable.eLpNorm_fourier_two_eq (f.memLp 2 two_ne_zero)]
  rw [← setLIntegral_univ] at hrhs
  simp_rw [deriv_rieszAiry_eq_integral]
  rw [TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq MeasurableSet.univ
      (fun ξ _ ↦ (hΨ ξ).hasDerivWithinAt) hinj.injOn (integrable_katoAmplitude f x)
      (.of_forall fun ξ hξ ↦ absurd (Set.mem_univ ξ) hξ)
      (hrhs ▸ ENNReal.mul_ne_top (by simp)
        (ENNReal.pow_ne_top (f.memLp 2 two_ne_zero).eLpNorm_ne_top)),
    hrhs]

end SchwartzMap
