/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The Fourier transform of the derivatives of a Schwartz function on the line

For a Schwartz function `f` on `ℝ`, the Fourier transform turns the `n`-th derivative into
multiplication by `(2πiξ) ^ n`. We record this for the operator `SchwartzMap.derivCLM ^ n` on
Schwartz space, so that `ξ ↦ (2πiξ) ^ n • 𝓕 f ξ` is seen to be again a Schwartz function.

The resulting decay `‖𝓕 f ξ‖ = O(|ξ| ^ (-n))` is stated for all compositions `L ∘ f` with a
continuous linear map `L` into a complex space, with a constant proportional to `‖L‖`. This is the
form needed to estimate a function with values in a real Banach space, which has no Fourier
transform of its own, by testing it against continuous linear forms.

## Main results

* `SchwartzMap.fourier_derivCLM_apply`, `SchwartzMap.fourier_derivCLM_pow_apply`:
  `𝓕 f' ξ = 2πiξ 𝓕 f ξ` and `𝓕 (f^{(n)}) ξ = (2πiξ) ^ n 𝓕 f ξ`.
* `SchwartzMap.one_add_pow_mul_norm_fourier_postcompCLM_le`:
  `(1 + |ξ| ^ n) ‖𝓕 (L ∘ f) ξ‖ ≤ ‖L‖ (∫ ‖f‖ + (2π) ^ (-n) ∫ ‖f^{(n)}‖)`.
-/

public section

open MeasureTheory
open scoped FourierTransform Real SchwartzMap

namespace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier transform of the `n`-th derivative of a Schwartz function on the line is
`(2πiξ) ^ n` times its Fourier transform. -/
theorem fourier_derivCLM_pow_apply (f : 𝓢(ℝ, F)) (n : ℕ) (ξ : ℝ) :
    𝓕 ((derivCLM ℂ F ^ n) f) ξ = (2 * π * Complex.I * ξ) ^ n • 𝓕 f ξ := by
  have h := Real.fourier_iteratedDeriv (N := ⊤) (f.smooth ⊤)
    (fun k _ ↦ f.coe_derivCLM_pow (𝕜 := ℂ) k ▸ SchwartzMap.integrable _) (le_top (a := (n : ℕ∞)))
  rw [fourier_coe, coe_derivCLM_pow, h, fourier_coe]

/-- The Fourier transform of the derivative of a Schwartz function on the line is `2πiξ` times its
Fourier transform. -/
theorem fourier_derivCLM_apply (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    𝓕 (derivCLM ℂ F f) ξ = (2 * π * Complex.I * ξ) • 𝓕 f ξ := by
  simpa only [pow_one] using f.fourier_derivCLM_pow_apply 1 ξ

/-- **Decay of the Fourier transform of `L ∘ f`, uniformly in `L`.** For a Schwartz function `f` on
the line with values in a real normed space and a continuous linear map `L` into a complex normed
space, `𝓕 (L ∘ f)` decays like `|ξ| ^ (-n)`, with a constant proportional to `‖L‖`. -/
theorem one_add_pow_mul_norm_fourier_postcompCLM_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(ℝ, E)) (L : E →L[ℝ] F) (n : ℕ) (ξ : ℝ) :
    (1 + |ξ| ^ n) * ‖𝓕 (f.postcompCLM L) ξ‖ ≤
      ‖L‖ * ((∫ x, ‖f x‖) + ((2 * π) ^ n)⁻¹ * ∫ x, ‖iteratedDeriv n f x‖) := by
  have hb (k : ℕ) : ∫ x, ‖iteratedDeriv k (f.postcompCLM L) x‖ ≤
      ‖L‖ * ∫ x, ‖iteratedDeriv k f x‖ := by
    rw [coe_postcompCLM]
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      f.integral_norm_iteratedFDeriv_comp_left_le (μ := volume) L k
  have h := Real.one_add_pow_mul_norm_fourier_le (n := n) ((f.postcompCLM L).smooth n)
    (fun k _ ↦ (f.postcompCLM L).coe_derivCLM_pow (𝕜 := ℝ) k ▸ SchwartzMap.integrable _) ξ
  rw [fourier_coe]
  calc _ ≤ _ := h
    _ ≤ ‖L‖ * (∫ x, ‖f x‖) + ((2 * π) ^ n)⁻¹ * (‖L‖ * ∫ x, ‖iteratedDeriv n f x‖) := by
        gcongr
        · simpa only [iteratedDeriv_zero] using hb 0
        · exact hb n
    _ = _ := by ring

end SchwartzMap
