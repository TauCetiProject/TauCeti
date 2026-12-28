/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.BoundedVariation.OneDimensional.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Fourier decay for functions of bounded variation

The Fourier transform of a function `f : ℝ → E` of total variation `V` satisfies
`‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` for `ξ ≠ 0`. Instead of integrating by parts against the Stieltjes measure
of `f`, we use translations. The Fourier transform of `f (· + h) - f` is `(𝐞 (h ξ) - 1) 𝓕 f ξ`,
and its `L¹` norm is at most `|h| V`. Dividing by `h` and letting `h → 0` gives the bound with its
sharp constant, for values in an arbitrary normed space.

If moreover `f` is a primitive of an integrable function `g`, then `𝓕 g ξ = 2πi ξ 𝓕 f ξ`. No
pointwise differentiability is assumed: this is the absolutely continuous form of Mathlib's
`Real.fourier_deriv`. When `g` has bounded variation, `𝓕 f` therefore decays quadratically.

Integrability of `f` is not assumed in the first bound: Mathlib's `𝓕 f` is `0` when `f` is not
integrable, so the bound has content only for integrable `f`.

## Main results

* `BoundedVariationOn.norm_fourier_le_eVariationOn_div`: `‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` for `ξ ≠ 0`;
  `BoundedVariationOn.two_pi_mul_abs_mul_norm_fourier_le` is the form without division, which
  holds for all `ξ`.
* `MeasureTheory.Integrable.fourier_eq_smul_fourier_primitive`: `𝓕 g ξ = 2πi ξ 𝓕 f ξ` for an
  integrable primitive `f` of an integrable function `g`.
* `BoundedVariationOn.norm_fourier_primitive_le`,
  `BoundedVariationOn.one_add_sq_mul_norm_fourier_primitive_le`: quadratic decay of `𝓕 f` when `g`
  has bounded variation.

## References

* A. Kontorovich, T. Tao, et al., *Prime Number Theorem And ...*, Lemmas 3.1.4 to 3.1.6.
* Y. Katznelson, *An introduction to harmonic analysis*, Chapter I (Fourier coefficients of
  functions of bounded variation on the circle).
-/

public section

open MeasureTheory Set Filter Real
open scoped FourierTransform Topology Convolution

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

namespace BoundedVariationOn

/-- **Fourier decay for bounded variation**, without division: `2π |ξ| ‖𝓕 f ξ‖ ≤ V` for every
`ξ`, where `V` is the total variation of `f` on the line. -/
theorem two_pi_mul_abs_mul_norm_fourier_le (hf : BoundedVariationOn f univ) (ξ : ℝ) :
    2 * π * |ξ| * ‖𝓕 f ξ‖ ≤ (eVariationOn f univ).toReal := by
  by_cases hfi : Integrable f
  swap
  · simp [Real.fourier_eq_zero_of_not_integrable hfi]
  -- Compare the Fourier transform of `f (· + h) - f` with its `L¹` norm, and divide by `h`.
  have hbound (h : ℝ) (hh : h ≠ 0) :
      ‖h⁻¹ • ((𝐞 ((0 + h) * ξ) : ℂ) - 𝐞 (0 * ξ))‖ * ‖𝓕 f ξ‖ ≤ (eVariationOn f univ).toReal := by
    have h1 := (Real.norm_fourier_le_integral_norm (fun x ↦ f (x + h) - f x) ξ).trans
      (hf.integral_norm_comp_add_right_sub_le h)
    rw [hfi.fourier_comp_add_right_sub, norm_smul] at h1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_assoc, inv_mul_le_iff₀ (abs_pos.2 hh)]
    simpa [mul_comm ξ h] using h1
  have hderiv : HasDerivAt (fun h : ℝ ↦ (𝐞 (h * ξ) : ℂ)) (ξ • (2 * π * Complex.I)) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_fourierChar (0 * ξ)).scomp 0 (hasDerivAt_mul_const ξ)
  refine le_of_eq_of_le ?_ (le_of_tendsto (hderiv.tendsto_slope_zero.norm.mul_const ‖𝓕 f ξ‖)
    (eventually_mem_nhdsWithin.mono hbound))
  simp [abs_of_pos pi_pos, mul_comm]

/-- **Fourier decay for bounded variation.** A function `f` of total variation `V` on the line
satisfies `‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` for `ξ ≠ 0`. The constant is attained by the indicator of
`[0, 1]` at `ξ = 1 / 2`. -/
theorem norm_fourier_le_eVariationOn_div (hf : BoundedVariationOn f univ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (eVariationOn f univ).toReal / (2 * π * |ξ|) := by
  rw [le_div_iff₀' (by positivity)]
  exact hf.two_pi_mul_abs_mul_norm_fourier_le ξ

/-- Quadratic Fourier decay, without division: if `f` is an integrable primitive of an integrable
function `g` of total variation `V₁`, then `(2π |ξ|)² ‖𝓕 f ξ‖ ≤ V₁` for every `ξ`. -/
theorem two_pi_mul_abs_sq_mul_norm_fourier_primitive_le (hg : BoundedVariationOn g univ)
    (hgi : Integrable g) (hf : Integrable f) (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (ξ : ℝ) :
    (2 * π * |ξ|) ^ 2 * ‖𝓕 f ξ‖ ≤ (eVariationOn g univ).toReal := by
  refine le_of_eq_of_le ?_ (hg.two_pi_mul_abs_mul_norm_fourier_le ξ)
  rw [hgi.fourier_eq_smul_fourier_primitive hf hfg, norm_smul]
  simp [abs_of_pos pi_pos]
  ring

/-- **Quadratic Fourier decay.** If `f` is an integrable primitive of an integrable function `g` of
total variation `V₁`, then `‖𝓕 f ξ‖ ≤ V₁ / (2π |ξ|)²` for `ξ ≠ 0`. -/
theorem norm_fourier_primitive_le (hg : BoundedVariationOn g univ) (hgi : Integrable g)
    (hf : Integrable f) (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (eVariationOn g univ).toReal / (2 * π * |ξ|) ^ 2 := by
  rw [le_div_iff₀' (by positivity)]
  exact hg.two_pi_mul_abs_sq_mul_norm_fourier_primitive_le hgi hf hfg ξ

/-- **Quadratic Fourier decay**, uniformly in `ξ`: if `f` is an integrable primitive of an
integrable function `g` of total variation `V₁`, then
`(1 + ξ²) ‖𝓕 f ξ‖ ≤ ∫ ‖f‖ + V₁ / (4π²)` for every `ξ`. -/
theorem one_add_sq_mul_norm_fourier_primitive_le (hg : BoundedVariationOn g univ)
    (hgi : Integrable g) (hf : Integrable f) (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (ξ : ℝ) :
    (1 + ξ ^ 2) * ‖𝓕 f ξ‖ ≤ (∫ x, ‖f x‖) + (eVariationOn g univ).toReal / (4 * π ^ 2) := by
  rw [add_mul, one_mul]
  refine add_le_add (Real.norm_fourier_le_integral_norm f ξ) ?_
  rw [le_div_iff₀' (by positivity)]
  refine le_of_eq_of_le ?_ (hg.two_pi_mul_abs_sq_mul_norm_fourier_primitive_le hgi hf hfg ξ)
  rw [mul_pow, sq_abs]
  ring

end BoundedVariationOn
