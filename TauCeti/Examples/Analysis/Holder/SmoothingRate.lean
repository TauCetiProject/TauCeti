/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Smoothing `ψ(x) |x|^s` at `0`

For `0 < s ≤ 1`, smoothing a `C^s` function `u` by convolution with a mollifier rescaled to
width `ε` gives the uniform bound `sup ‖u - u ⋆ ρ_ε‖ ≤ C ε^s ‖u‖_{C^s}`; for larger `s` a
mollifier without vanishing moments only gives a lower power of `ε`. This file computes the value
at `0` of the standard example showing that the exponent `s` is sharp for `0 < s ≤ 1`. On `ℝ`,
let `u(x) = ψ(x) |x|^s` with `ψ` equal to one on `[-δ, δ]`, and let `ρ` vanish outside `[-1, 1]`,
with rescaling `ρ_ε(x) = ε⁻¹ ρ(x / ε)` (`Examples.SmoothingRate.rescale`). For `0 < ε ≤ δ`,

`(u ⋆ ρ_ε)(0) = ε^s ∫ |z|^s ρ(z) dz`

(`Examples.SmoothingRate.convolution_rescale_zero`), while `u(0) = 0` for `s > 0`. So
`|(u ⋆ ρ_ε)(0) - u(0)| = ε^s |∫ |z|^s ρ(z) dz|`
(`Examples.SmoothingRate.abs_convolution_rescale_zero_sub`). No evenness, smoothness or
integrability of `ρ` is assumed.

For `0 < s ≤ 1`, together with the facts that `u` is `C^s` for smooth compactly supported `ψ`,
and that `∫ |z|^s ρ(z) dz ≠ 0` (for instance for a nonnegative integrable `ρ` that is not zero
almost everywhere), this shows the exponent `s` in the bound cannot be improved; those two facts
are not proved here.
-/

public section

open MeasureTheory
open scoped Convolution

namespace TauCeti.Examples.SmoothingRate

/-- The rescaled mollifier `ρ_ε(x) = ε⁻¹ ρ(ε⁻¹ x)` on the line. -/
noncomputable def rescale (ρ : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * ρ (ε⁻¹ * x)

/-- Unfolding lemma for `rescale`. -/
@[simp]
theorem rescale_apply (ρ : ℝ → ℝ) (ε x : ℝ) : rescale ρ ε x = ε⁻¹ * ρ (ε⁻¹ * x) := (rfl)

/-- **The value at `0` of a smoothed power.** For `u(x) = ψ(x) |x|^s` with `ψ = 1` on `[-δ, δ]`
and `ρ` vanishing outside `[-1, 1]`, `(u ⋆ ρ_ε)(0) = ε^s ∫ |z|^s ρ(z) dz` for `0 < ε ≤ δ`. -/
theorem convolution_rescale_zero {ψ ρ : ℝ → ℝ} {s δ ε : ℝ} (hψ : ∀ x, |x| ≤ δ → ψ x = 1)
    (hρ : ∀ z, 1 < |z| → ρ z = 0) (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ((fun x ↦ ψ x * |x| ^ s) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] rescale ρ ε) 0 =
      ε ^ s * ∫ z, |z| ^ s * ρ z := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub, rescale_apply]
  -- Where `ρ_ε(-t) ≠ 0`, `|t| ≤ ε ≤ δ`, so `ψ t = 1`.
  have h1 (t : ℝ) : ψ t * |t| ^ s * (ε⁻¹ * ρ (ε⁻¹ * -t)) =
      (fun z ↦ |ε * z| ^ s * (ε⁻¹ * ρ (-z))) (ε⁻¹ * t) := by
    simp only [mul_inv_cancel_left₀ hε.ne', mul_neg]
    by_cases ht : |t| ≤ ε
    · rw [hψ t (ht.trans hεδ), one_mul]
    · have hout : 1 < |ε⁻¹ * t| := by
        rw [abs_mul, abs_inv, abs_of_pos hε, lt_inv_mul_iff₀ hε, mul_one]
        exact lt_of_not_ge ht
      rw [hρ _ (by rwa [abs_neg]), mul_zero, mul_zero, mul_zero]
  have h3 := Measure.integral_comp_mul_left (fun z ↦ |ε * z| ^ s * (ε⁻¹ * ρ (-z))) ε⁻¹
  simp_rw [h1]
  rw [h3, inv_inv, abs_of_pos hε, smul_eq_mul, ← integral_const_mul]
  have h2 (z : ℝ) : ε * (|ε * z| ^ s * (ε⁻¹ * ρ (-z))) = ε ^ s * (|z| ^ s * ρ (-z)) := by
    rw [abs_mul, abs_of_pos hε, Real.mul_rpow hε.le (abs_nonneg z)]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, ← integral_neg_eq_self]
  simp

/-- **The smoothing error of a power at `0`.** For `s > 0`, `u(x) = ψ(x) |x|^s` vanishes at `0`
and its smoothing at width `ε ≤ δ` differs from it at `0` by exactly `ε^s |∫ |z|^s ρ(z) dz|`. -/
theorem abs_convolution_rescale_zero_sub {ψ ρ : ℝ → ℝ} {s δ ε : ℝ} (hs : 0 < s)
    (hψ : ∀ x, |x| ≤ δ → ψ x = 1) (hρ : ∀ z, 1 < |z| → ρ z = 0) (hε : 0 < ε) (hεδ : ε ≤ δ) :
    |((fun x ↦ ψ x * |x| ^ s) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] rescale ρ ε) 0 -
        ψ 0 * |0| ^ s| = ε ^ s * |∫ z, |z| ^ s * ρ z| := by
  rw [convolution_rescale_zero hψ hρ hε hεδ, abs_zero, Real.zero_rpow hs.ne', mul_zero, sub_zero,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε s)]

end TauCeti.Examples.SmoothingRate
