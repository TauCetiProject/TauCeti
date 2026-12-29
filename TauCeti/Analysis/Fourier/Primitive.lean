/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Fourier transform of a primitive

If an integrable function `f : ℝ → E` is a primitive of an integrable function `g`, then
`𝓕 g ξ = 2πi ξ 𝓕 f ξ`. No pointwise differentiability is assumed: this is the absolutely continuous
form of Mathlib's `Real.fourier_deriv`. The proof uses translations: the increment `f (· + h) - f`
is the convolution of `g` with the indicator of `[-h, 0]`.

## Main results

* `MeasureTheory.Integrable.fourier_eq_smul_fourier_primitive`: `𝓕 g ξ = 2πi ξ 𝓕 f ξ` for an
  integrable primitive `f` of an integrable function `g`.
-/

public section

open MeasureTheory Set Real
open scoped FourierTransform Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E}

namespace MeasureTheory.Integrable

/-- **Fourier transform of an absolutely continuous function.** If `g` is integrable and its
primitive `f` is integrable, then `𝓕 g ξ = 2πi ξ 𝓕 f ξ` for every `ξ`. Mathlib's
`Real.fourier_deriv` is the case where `f` is differentiable everywhere. -/
theorem fourier_eq_smul_fourier_primitive (hg : Integrable g) (hf : Integrable f)
    (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (ξ : ℝ) :
    𝓕 g ξ = (2 * π * Complex.I * ξ) • 𝓕 f ξ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [Real.fourier_eq, integral_of_not_completeSpace hE]
  -- For `h ≥ 0` the increment `f (· + h) - f` is the convolution of `1_[-h, 0]` with `g`.
  have key {h : ℝ} (hh : 0 ≤ h) : 𝓕 ((Icc (-h) 0).indicator (1 : ℝ → ℂ)) ξ • 𝓕 g ξ =
      ((𝐞 (h * ξ) : ℂ) - 1) • 𝓕 f ξ := by
    have hind : Integrable ((Icc (-h) 0).indicator (1 : ℝ → ℂ)) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hF := hf.fourier_comp_add_right_sub h ξ
    rw [RCLike.inner_apply, conj_trivial, mul_comm ξ h] at hF
    rw [← hF, ← Real.fourier_smul_convolution_eq hind hg]
    refine congrArg (fun u : ℝ → E ↦ 𝓕 u ξ) (funext fun x ↦ ?_)
    have hinc : f (x + h) - f x = ∫ t in x..x + h, g t := by
      rw [hfg (x + h), hfg x, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        hg.intervalIntegrable hg.intervalIntegrable]
    have hsmul (t : ℝ) : (Icc (-h) 0).indicator (1 : ℝ → ℂ) t • g (x - t) =
        (Icc (-h) 0).indicator (fun t ↦ g (x - t)) t := by
      by_cases ht : t ∈ Icc (-h) 0 <;> simp [ht]
    simp only [convolution, ContinuousLinearMap.lsmul_apply, hsmul]
    rw [hinc, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left]
    simp
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h := key zero_le_one
    rw [TauCeti.fourier_indicator_Icc_one (by simp)] at h
    simpa using h
  · -- Take `h = 1 / (2 |ξ|)`, for which `𝐞 (h ξ) ≠ 1`, and cancel the factor `𝐞 (h ξ) - 1`.
    have hne : (𝐞 ((2 * |ξ|)⁻¹ * ξ) : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, Circle.coe_eq_one, Real.fourierChar_eq_one_iff]
      rintro ⟨n, hn⟩
      have habs : (2 : ℝ)⁻¹ = |(n : ℝ)| := by
        rw [← hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * |ξ|)⁻¹)]
        field_simp
      have h2 : (2 * |n| : ℤ) = 1 := by
        rify
        linarith
      lia
    have hh : 0 ≤ (2 * |ξ|)⁻¹ := by positivity
    have hind := TauCeti.two_pi_mul_I_mul_fourier_indicator_Icc_one (neg_nonpos.2 hh) ξ
    simp only [neg_mul, neg_neg, zero_mul, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one]
      at hind
    refine smul_right_injective E hne ?_
    beta_reduce
    rw [← hind, mul_smul, key hh, hind, smul_comm]

end MeasureTheory.Integrable
