/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Limits
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula

/-!
# The modulus and the complementary modulus of the theta functions

The modulus and the complementary modulus attached to `τ` are the quotients of theta constants

  `k = θ₂²(0|τ)/θ₃²(0|τ)`,  `k′ = θ₄²(0|τ)/θ₃²(0|τ)`

(DLMF 20.9.1, 22.2.2). For `0 < τ.im` they satisfy `k² + k′² = 1`, by Jacobi's quartic identity
`θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. For `τ.im ≤ 0` both are `0`.

## Main definitions

* `TauCeti.thetaModulus τ`: the modulus `k`.
* `TauCeti.thetaComplModulus τ`: the complementary modulus `k′`.

## Main results

* `TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`: `k² + k′² = 1`.
* `TauCeti.one_add_thetaComplModulus_ne_zero`: `1 + k′ ≠ 0` for every `τ`.
* `TauCeti.thetaModulus_ne_zero`, `TauCeti.thetaComplModulus_ne_zero`: `k ≠ 0` and `k′ ≠ 0` for
  `0 < τ.im`.
* `TauCeti.thetaModulus_neg_inv`, `TauCeti.thetaComplModulus_neg_inv`: inversion interchanges
  the modulus and complementary modulus.
* `TauCeti.tendsto_thetaModulus_comap_im_atTop`, `TauCeti.tendsto_thetaComplModulus_comap_im_atTop`:
  `k → 0` and `k′ → 1` as `im τ → ∞`.
* `TauCeti.differentiableAt_thetaModulus`, `TauCeti.differentiableAt_thetaComplModulus`: `k` and
  `k′` are holomorphic on the upper half-plane.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.61.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.1.7).
* NIST *Digital Library of Mathematical Functions*, 20.9.1, 22.2.2.
-/

public section

open Complex

namespace TauCeti

/-- The modulus `k = θ₂²(0|τ)/θ₃²(0|τ)` attached to `τ`. It is `0` for `τ.im ≤ 0`. -/
noncomputable def thetaModulus (τ : ℂ) : ℂ := jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The complementary modulus `k′ = θ₄²(0|τ)/θ₃²(0|τ)` attached to `τ`. It is `0` for
`τ.im ≤ 0`. -/
noncomputable def thetaComplModulus (τ : ℂ) : ℂ :=
  jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The defining formula of the modulus `k`. -/
theorem thetaModulus_def (τ : ℂ) :
    thetaModulus τ = jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The defining formula of the complementary modulus `k′`. -/
theorem thetaComplModulus_def (τ : ℂ) :
    thetaComplModulus τ = jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The modulus `k` is `0` for `τ.im ≤ 0`. -/
theorem thetaModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaModulus τ = 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_undef _ hτ]

/-- The complementary modulus `k′` is `0` for `τ.im ≤ 0`. -/
theorem thetaComplModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaComplModulus τ = 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_undef _ hτ]

/-- The modulus `k` does not vanish for `0 < τ.im`. -/
theorem thetaModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaModulus τ ≠ 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- The complementary modulus `k′` does not vanish for `0 < τ.im`. -/
theorem thetaComplModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaComplModulus τ ≠ 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- `k² + k′² = 1` (DLMF 20.9.1), from Jacobi's quartic identity
`θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. -/
@[simp]
theorem thetaModulus_sq_add_thetaComplModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaModulus τ ^ 2 + thetaComplModulus τ ^ 2 = 1 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [thetaModulus_def, thetaComplModulus_def]
  field_simp
  linear_combination -(jacobiThetaThree_zero_pow_four τ)

/-- `1 + k′ ≠ 0` for every `τ`: for `0 < τ.im`, `k′ = -1` would give `k² = 1 - k′² = 0`, and for
`τ.im ≤ 0` one has `k′ = 0`. -/
theorem one_add_thetaComplModulus_ne_zero (τ : ℂ) : 1 + thetaComplModulus τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [thetaComplModulus_undef hτ]
  refine fun h ↦ thetaModulus_ne_zero hτ ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linear_combination thetaModulus_sq_add_thetaComplModulus_sq hτ + (1 - thetaComplModulus τ) * h

/-- **The modulus at `-1/τ`**: `k(-1/τ) = k′(τ)`, for every `τ`. -/
@[simp]
theorem thetaModulus_neg_inv (τ : ℂ) : thetaModulus (-1 / τ) = thetaComplModulus τ := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [thetaModulus_undef, thetaComplModulus_undef]
  rw [thetaModulus_def, thetaComplModulus_def, jacobiThetaTwo_zero_neg_inv,
    jacobiThetaThree_zero_neg_inv, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (neg_I_mul_cpow_half_ne_zero hτ))]

/-- **The complementary modulus at `-1/τ`**: `k′(-1/τ) = k(τ)`, for every `τ`. It is the
modulus law at `-1/τ`, since `τ ↦ -1/τ` is an involution. -/
@[simp]
theorem thetaComplModulus_neg_inv (τ : ℂ) : thetaComplModulus (-1 / τ) = thetaModulus τ := by
  simpa [neg_div] using (thetaModulus_neg_inv (-1 / τ)).symm

open Filter Topology
open scoped Real

/-- `k′(τ) → 1` as `im τ → ∞`. -/
theorem tendsto_thetaComplModulus_comap_im_atTop :
    Tendsto thetaComplModulus (comap im atTop) (𝓝 1) := by
  have h₃ := tendsto_jacobiThetaThree_zero_comap_im_atTop
  have h := (tendsto_jacobiThetaFour_zero_comap_im_atTop.pow 2).div (h₃.pow 2) (by simp)
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (thetaComplModulus_def τ).symm

/-- `k(τ) → 0` as `im τ → ∞`, since `k² = 1 - k′²` and `k′ → 1`. -/
theorem tendsto_thetaModulus_comap_im_atTop :
    Tendsto thetaModulus (comap im atTop) (𝓝 0) := by
  have h : Tendsto (fun τ ↦ 1 - thetaComplModulus τ ^ 2) (comap im atTop) (𝓝 0) := by
    simpa using (tendsto_thetaComplModulus_comap_im_atTop.pow 2).const_sub 1
  have hsq : Tendsto (fun τ ↦ thetaModulus τ ^ 2) (comap im atTop) (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with τ hτ
    rw [← thetaModulus_sq_add_thetaComplModulus_sq hτ, add_sub_cancel_right]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hsq.norm

/-- The complementary modulus `k′` is holomorphic on the upper half-plane. -/
theorem differentiableAt_thetaComplModulus {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaComplModulus τ := by
  have h₃ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaThree 0 σ) τ :=
    by simpa only [jacobiThetaThree_def] using differentiableAt_jacobiTheta₂_snd (0 / π) hτ
  have h₄ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaFour 0 σ) τ :=
    by simpa only [jacobiThetaFour_def] using differentiableAt_jacobiTheta₂_snd (0 / π + 1 / 2) hτ
  rw [funext thetaComplModulus_def]
  exact (h₄.pow 2).div (h₃.pow 2) (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))

/-- The modulus `k` is holomorphic on the upper half-plane, since `k(τ) = k′(-1/τ)`. -/
theorem differentiableAt_thetaModulus {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaModulus τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  rw [← funext thetaComplModulus_neg_inv]
  exact (differentiableAt_thetaComplModulus (im_neg_one_div_pos hτ)).comp τ
    (by fun_prop (disch := exact hτ₀))

end TauCeti
