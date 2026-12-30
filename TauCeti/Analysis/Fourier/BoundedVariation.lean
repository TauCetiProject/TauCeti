/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.BoundedVariation.OneDimensional.Integrable
import TauCeti.Analysis.BoundedVariation.OneDimensional.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Primitive

/-!
# Fourier decay for functions of bounded variation

The Fourier transform of a function `f : ℝ → E` of total variation `V` satisfies
`‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` for `ξ ≠ 0`. Instead of integrating by parts against the Stieltjes measure
of `f`, we use translations. The Fourier transform of `f (· + h) - f` is `(𝐞 (h ξ) - 1) 𝓕 f ξ`,
and its `L¹` norm is at most `|h| V`. Dividing by `h` and letting `h → 0` gives the bound with its
sharp constant, for values in an arbitrary normed space.

If `f` is an integrable primitive of an integrable function `g`, then `𝓕 g ξ = 2πi ξ 𝓕 f ξ`
(`MeasureTheory.Integrable.fourier_eq_smul_fourier_primitive`). When `g` has bounded variation,
`𝓕 f` therefore decays quadratically; here integrability of `g` follows from that of `f`.

Integrability of `f` is not assumed in the bounds: Mathlib's `𝓕 f` is `0` when `f` is not
integrable, so they have content only for integrable `f`.

## Main results

* `BoundedVariationOn.norm_fourier_le_eVariationOn_div`: `‖𝓕 f ξ‖ ≤ V / (2π |ξ|)` for `ξ ≠ 0`;
  `BoundedVariationOn.two_pi_mul_abs_mul_norm_fourier_le` is the form without division, which
  holds for all `ξ`.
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
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E}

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

/-- Quadratic Fourier decay, without division: if `f` is a primitive of a function `g` of total
variation `V₁`, then `(2π |ξ|)² ‖𝓕 f ξ‖ ≤ V₁` for every `ξ`. -/
theorem two_pi_mul_abs_sq_mul_norm_fourier_primitive_le (hg : BoundedVariationOn g univ)
    (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (ξ : ℝ) :
    (2 * π * |ξ|) ^ 2 * ‖𝓕 f ξ‖ ≤ (eVariationOn g univ).toReal := by
  -- `𝓕 f` is `0` if `E` is not complete or `f` is not integrable; otherwise `g` is integrable.
  by_cases hE : CompleteSpace E
  swap
  · simp [Real.fourier_eq, integral_of_not_completeSpace hE]
  by_cases hf : Integrable f
  swap
  · simp [Real.fourier_eq_zero_of_not_integrable hf]
  refine le_of_eq_of_le ?_ (hg.two_pi_mul_abs_mul_norm_fourier_le ξ)
  have hnorm : ‖(2 * π * Complex.I * ξ : ℂ)‖ = 2 * π * |ξ| := by simp [abs_of_pos pi_pos]
  rw [(hg.integrable_of_integrable_primitive hf hfg).fourier_eq_smul_fourier_primitive hf hfg,
    norm_smul, hnorm]
  ring

/-- **Quadratic Fourier decay.** If `f` is a primitive of a function `g` of total variation `V₁`,
then `‖𝓕 f ξ‖ ≤ V₁ / (2π |ξ|)²` for `ξ ≠ 0`. -/
theorem norm_fourier_primitive_le (hg : BoundedVariationOn g univ)
    (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (eVariationOn g univ).toReal / (2 * π * |ξ|) ^ 2 := by
  rw [le_div_iff₀' (by positivity)]
  exact hg.two_pi_mul_abs_sq_mul_norm_fourier_primitive_le hfg ξ

/-- **Quadratic Fourier decay**, uniformly in `ξ`: if `f` is a primitive of a function `g` of total
variation `V₁`, then `(1 + ξ²) ‖𝓕 f ξ‖ ≤ ∫ ‖f‖ + V₁ / (4π²)` for every `ξ`. -/
theorem one_add_sq_mul_norm_fourier_primitive_le (hg : BoundedVariationOn g univ)
    (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) (ξ : ℝ) :
    (1 + ξ ^ 2) * ‖𝓕 f ξ‖ ≤ (∫ x, ‖f x‖) + (eVariationOn g univ).toReal / (4 * π ^ 2) := by
  rw [add_mul, one_mul]
  refine add_le_add (Real.norm_fourier_le_integral_norm f ξ) ?_
  rw [le_div_iff₀' (by positivity)]
  refine le_of_eq_of_le ?_ (hg.two_pi_mul_abs_sq_mul_norm_fourier_primitive_le hfg ξ)
  rw [mul_pow, sq_abs]
  ring

end BoundedVariationOn
