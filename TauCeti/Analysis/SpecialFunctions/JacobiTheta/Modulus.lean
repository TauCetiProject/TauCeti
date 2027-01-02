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
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Watson

/-!
# The modulus and the complementary modulus of the theta functions

The modulus and the complementary modulus attached to `τ` are the quotients of theta constants

  `k = θ₂²(0|τ)/θ₃²(0|τ)`,  `k′ = θ₄²(0|τ)/θ₃²(0|τ)`

(DLMF 20.9.1, 22.2.2). For `0 < τ.im` they satisfy `k² + k′² = 1`, by Jacobi's quartic identity
`θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. For `τ.im ≤ 0` both are `0`.

For `0 < τ.im`, under the doubling `τ ↦ 2τ` the moduli change by Landen's rule
`k(2τ) = (1 − k′(τ))/(1 + k′(τ))` (DLMF 22.7.1), and under the halving `τ ↦ τ/2` by Gauss's rule
`k′(τ/2) = (1 − k(τ))/(1 + k(τ))` (DLMF 22.7.5); both follow from Watson's identities
`θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)` and `θ₄²(0|τ) = θ₃²(0|2τ) − θ₂²(0|2τ)`.

## Main definitions

* `TauCeti.thetaModulus τ`: the modulus `k`.
* `TauCeti.thetaComplModulus τ`: the complementary modulus `k′`.

## Main results

* `TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`: `k² + k′² = 1`.
* `TauCeti.one_add_thetaModulus_ne_zero`, `TauCeti.one_add_thetaComplModulus_ne_zero`: `1 + k ≠ 0`
  and `1 + k′ ≠ 0` for every `τ`.
* `TauCeti.thetaModulus_ne_zero`, `TauCeti.thetaComplModulus_ne_zero`: `k ≠ 0` and `k′ ≠ 0` for
  `0 < τ.im`.
* `TauCeti.thetaModulus_neg_inv`, `TauCeti.thetaComplModulus_neg_inv`: inversion interchanges
  the modulus and complementary modulus.
* `TauCeti.thetaModulus_two_mul`, `TauCeti.thetaComplModulus_div_two`: the moduli at `2τ` and at
  `τ/2`, for `0 < τ.im`.
* `TauCeti.one_add_thetaModulus_two_mul_mul_jacobiThetaThree_zero_sq`,
  `TauCeti.one_add_thetaComplModulus_mul_jacobiThetaThree_zero_sq`:
  `(1 + k(2τ)) θ₃²(0|2τ) = θ₃²(0|τ)` and `(1 + k′(τ)) θ₃²(0|τ) = 2 θ₃²(0|2τ)`, for every `τ`.
* `TauCeti.tendsto_thetaModulus_comap_im_atTop`, `TauCeti.tendsto_thetaComplModulus_comap_im_atTop`:
  `k → 0` and `k′ → 1` as `im τ → ∞`.
* `TauCeti.differentiableAt_thetaModulus`, `TauCeti.differentiableAt_thetaComplModulus`: `k` and
  `k′` are holomorphic on the upper half-plane.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.61.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.1.7).
* NIST *Digital Library of Mathematical Functions*, 20.9.1, 22.2.2, 22.7.1, 22.7.5.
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

open scoped ComplexConjugate in
/-- `k(-conj τ) = conj (k(τ))` for the modulus `k(τ) = thetaModulus τ`. -/
theorem _root_.Complex.thetaModulus_neg_conj (τ : ℂ) :
    thetaModulus (-conj τ) = conj (thetaModulus τ) := by
  have h2 := jacobiThetaTwo_conj 0 τ
  have h3 := jacobiThetaThree_conj 0 τ
  rw [map_zero] at h2 h3
  rw [thetaModulus_def, thetaModulus_def, h2, h3, map_div₀, map_pow, map_pow]

open scoped ComplexConjugate in
/-- The complementary modulus satisfies `k′(-conj τ) = conj (k′(τ))`. -/
theorem _root_.Complex.thetaComplModulus_neg_conj (τ : ℂ) :
    thetaComplModulus (-conj τ) = conj (thetaComplModulus τ) := by
  have h4 := jacobiThetaFour_conj 0 τ
  have h3 := jacobiThetaThree_conj 0 τ
  rw [map_zero] at h4 h3
  rw [thetaComplModulus_def, thetaComplModulus_def, h4, h3, map_div₀, map_pow, map_pow]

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

/-- `1 + k ≠ 0` for every `τ`: this is `1 + k′ ≠ 0` at `-1/τ`. -/
theorem one_add_thetaModulus_ne_zero (τ : ℂ) : 1 + thetaModulus τ ≠ 0 := by
  rw [← thetaComplModulus_neg_inv]
  exact one_add_thetaComplModulus_ne_zero _

/-- **The modulus at `2τ`** (Landen's modulus, DLMF 22.7.1):
`k(2τ) = (1 - k′(τ))/(1 + k′(τ))` for `0 < τ.im`. -/
theorem thetaModulus_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    thetaModulus (2 * τ) = (1 - thetaComplModulus τ) / (1 + thetaComplModulus τ) := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h3' := jacobiThetaThree_zero_ne_zero (τ := 2 * τ) (by simpa using hτ)
  have hs : jacobiThetaThree 0 (2 * τ) ^ 2 + jacobiThetaTwo 0 (2 * τ) ^ 2 ≠ 0 :=
    jacobiThetaThree_zero_sq τ ▸ pow_ne_zero 2 h3
  rw [thetaModulus_def, thetaComplModulus_def, jacobiThetaFour_zero_sq τ,
    jacobiThetaThree_zero_sq τ]
  field_simp
  ring

/-- **The complementary modulus at `τ/2`** (Gauss's complementary modulus, DLMF 22.7.5):
`k′(τ/2) = (1 - k(τ))/(1 + k(τ))` for `0 < τ.im`. -/
theorem thetaComplModulus_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    thetaComplModulus (τ / 2) = (1 - thetaModulus τ) / (1 + thetaModulus τ) := by
  -- `x ↦ (1 - x)/(1 + x)` is an involution, so this is the modulus law at `2 (τ/2)`
  obtain ⟨τ, rfl⟩ : ∃ σ, τ = 2 * σ := ⟨τ / 2, by ring⟩
  rw [mul_div_cancel_left₀ τ two_ne_zero, thetaModulus_two_mul (by simpa using hτ)]
  have h := one_add_thetaComplModulus_ne_zero τ
  field_simp
  ring

/-- `(1 + k(2τ)) θ₃²(0|2τ) = θ₃²(0|τ)` for every `τ`, by `θ₃²(0|τ) = θ₃²(0|2τ) + θ₂²(0|2τ)`. -/
theorem one_add_thetaModulus_two_mul_mul_jacobiThetaThree_zero_sq (τ : ℂ) :
    (1 + thetaModulus (2 * τ)) * jacobiThetaThree 0 (2 * τ) ^ 2 = jacobiThetaThree 0 τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h2τ]
  have h3 := jacobiThetaThree_zero_ne_zero (τ := 2 * τ) (by simpa using hτ)
  rw [thetaModulus_def, jacobiThetaThree_zero_sq τ]
  field_simp

/-- `(1 + k′(τ)) θ₃²(0|τ) = 2 θ₃²(0|2τ)` for every `τ`: the arithmetic-mean half of the AGM
step. -/
theorem one_add_thetaComplModulus_mul_jacobiThetaThree_zero_sq (τ : ℂ) :
    (1 + thetaComplModulus τ) * jacobiThetaThree 0 τ ^ 2 = 2 * jacobiThetaThree 0 (2 * τ) ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    simp [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h2τ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [thetaComplModulus_def]
  field_simp
  linear_combination jacobiThetaThree_zero_sq τ + jacobiThetaFour_zero_sq τ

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
