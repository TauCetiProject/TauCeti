/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.FirstMoment

/-!
# The Barron norm

For a real function `f` on a finite-dimensional real inner-product space `E`, the *Barron norm*
is `barronNorm f = ∫ 2π ‖ξ‖ ‖𝓕 f ξ‖ dξ`, with Mathlib's Fourier transform
`𝓕 f ξ = ∫ exp(-2πi⟪x, ξ⟫) f x dx` of `f` viewed as a complex function. It is Barron's constant
`∫ |ω| |g(ω)| dω` for the unit ball, where `g` is the Fourier transform of `f` in Barron's
normalization `g(ω) = (2π)⁻ᵈ 𝓕 f (ω / 2π)` on a space of dimension `d`, after the substitution
`ω = 2πξ`. When
`ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖` is not integrable the integral, and hence `barronNorm f`, is `0` by
convention.

Let `f` be continuous and integrable with `ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖` integrable. Then `𝓕 f` is integrable
and the Fourier inversion formula holds at every point
(`Continuous.fourierInv_fourier_eq_of_integrable_norm_mul`), and `f` is Lipschitz with constant
`barronNorm f`: `|f x - f y| ≤ ‖x - y‖ · barronNorm f`, since
`|exp(2πi⟪ξ, x⟫) - exp(2πi⟪ξ, y⟫)| ≤ 2π ‖ξ‖ ‖x - y‖`.

For the Gaussian `x ↦ exp(-πx²)` on `ℝ`, which is its own Fourier transform, the Barron norm is
`2π ∫ |ξ| exp(-πξ²) dξ = 2`.

## Main definitions

* `TauCeti.barronNorm`: the Barron norm, with `TauCeti.barronNorm_def`.

## Main results

* `TauCeti.barronNorm_nonneg`, `TauCeti.barronNorm_of_subsingleton`: `barronNorm f ≥ 0`, and
  `barronNorm f = 0` on the zero space.
* `TauCeti.abs_sub_le_norm_sub_mul_barronNorm`: `|f x - f y| ≤ ‖x - y‖ · barronNorm f`.
* `TauCeti.abs_sub_apply_zero_le_norm_mul_barronNorm`: `|f x - f 0| ≤ ‖x‖ · barronNorm f`.
* `TauCeti.barronNorm_gaussian`: the Gaussian `x ↦ exp(-πx²)` has Barron norm `2`.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Definition 3.1, p. 17,
  where the Barron norm is written `∫ ‖(∇f)^(ξ)‖ dξ`.
* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*,
  IEEE Trans. Inform. Theory 39 (1993), 930–945.
-/

public section

open MeasureTheory Real Set
open scoped FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *Barron norm* `∫ 2π ‖ξ‖ ‖𝓕 f ξ‖ dξ` of a real function `f`, with Mathlib's Fourier
transform `𝓕 f ξ = ∫ exp(-2πi⟪x, ξ⟫) f x dx` of `f` viewed as a complex function. It is `0` by
convention when `ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖` is not integrable. -/
noncomputable def barronNorm (f : E → ℝ) : ℝ :=
  ∫ ξ, 2 * π * ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖

theorem barronNorm_def (f : E → ℝ) :
    barronNorm f = ∫ ξ, 2 * π * ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ := by
  rw [barronNorm]

/-- The Barron norm is `2π` times the first moment `∫ ‖ξ‖ ‖𝓕 f ξ‖ dξ`. -/
theorem barronNorm_eq_two_pi_mul_integral (f : E → ℝ) :
    barronNorm f = 2 * π * ∫ ξ, ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ := by
  simp_rw [barronNorm_def, mul_assoc, integral_const_mul]

/-- The Barron norm is nonnegative. -/
theorem barronNorm_nonneg (f : E → ℝ) : 0 ≤ barronNorm f :=
  integral_nonneg fun _ ↦ by positivity

/-- On the zero space the Barron norm vanishes, since `‖ξ‖ = 0` for every `ξ`. -/
@[simp]
theorem barronNorm_of_subsingleton [Subsingleton E] (f : E → ℝ) : barronNorm f = 0 := by
  simp [barronNorm_def, Subsingleton.elim _ (0 : E)]

/-- A continuous integrable real function `f` whose Fourier transform has an integrable first
moment `ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖` is Lipschitz with constant `barronNorm f`:
`|f x - f y| ≤ ‖x - y‖ · barronNorm f`. -/
theorem abs_sub_le_norm_sub_mul_barronNorm {f : E → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (x y : E) :
    |f x - f y| ≤ ‖x - y‖ * barronNorm f := by
  have h := Real.norm_fourierInv_sub_fourierInv_le hB x y
  rw [Continuous.fourierInv_fourier_eq_of_integrable_norm_mul (f := fun x => (f x : ℂ))
    (by fun_prop) hfi.ofReal hB, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rw [barronNorm_eq_two_pi_mul_integral]
  linarith

/-- A continuous integrable real function `f` whose Fourier transform has an integrable first
moment satisfies `|f x - f 0| ≤ ‖x‖ · barronNorm f`. -/
theorem abs_sub_apply_zero_le_norm_mul_barronNorm {f : E → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (hB : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖) (x : E) :
    |f x - f 0| ≤ ‖x‖ * barronNorm f := by
  simpa using abs_sub_le_norm_sub_mul_barronNorm hf hfi hB x 0

/-- The Gaussian `x ↦ exp(-πx²)` on `ℝ` is its own Fourier transform, and its Barron norm is
`2π ∫ |ξ| exp(-πξ²) dξ = 2`. -/
theorem barronNorm_gaussian : barronNorm (fun x : ℝ ↦ exp (-π * x ^ 2)) = 2 := by
  have hF : (𝓕 fun x : ℝ ↦ ((exp (-π * x ^ 2) : ℝ) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-π * (t : ℂ) ^ 2) := by
    simpa using fourier_gaussian_pi (b := 1) (by simp)
  have hn (ξ : ℝ) : ‖Complex.exp (-π * (ξ : ℂ) ^ 2)‖ = exp (-π * |ξ| ^ 2) := by
    rw [sq_abs, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  have hI : ∫ t in Ioi (0 : ℝ), t * exp (-π * t ^ 2) = (2 * π)⁻¹ := by
    have h := integral_mul_cexp_neg_mul_sq (b := π) (by simpa using pi_pos)
    have hc (t : ℝ) :
        (t : ℂ) * Complex.exp (-π * (t : ℂ) ^ 2) = ((t * exp (-π * t ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow]
    simp only [hc] at h
    exact_mod_cast h
  rw [barronNorm_def, hF]
  simp only [hn, Real.norm_eq_abs]
  rw [integral_comp_abs (f := fun t ↦ 2 * π * t * exp (-π * t ^ 2))]
  simp_rw [mul_assoc, integral_const_mul, hI]
  field_simp

end TauCeti
