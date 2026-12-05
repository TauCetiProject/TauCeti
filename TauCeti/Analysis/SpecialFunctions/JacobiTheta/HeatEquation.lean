/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.HeatEquation

/-!
# The heat equation for the theta functions

Mathlib's two-variable theta function `θ(z, τ) = jacobiTheta₂ z τ = ∑_{n∈ℤ} e^{2πinz + πin²τ}`
satisfies the heat equation `∂θ/∂τ = (4πi)⁻¹ ∂²θ/∂z²` for `0 < τ.im`
(`TauCeti.hasDerivAt_jacobiTheta₂_snd`). In the variable `z/π` of Jacobi's four theta functions
this becomes (DLMF 20.13.1)

  `∂θⱼ/∂τ (z|τ) = -(iπ/4) ∂²θⱼ/∂z² (z|τ)`,  `j = 1, 2, 3, 4`.

The functions `θ₁` and `θ₂` carry the multiplier `e^{iz + iπτ/4}` and the shift `τ/2` in the
argument; both are instances of `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, which satisfies the same
equation for all complex `b` and `c`.

The equations are stated for `τ.im ≠ 0`: for `τ.im < 0` all these functions are Mathlib's junk
value `0` near `τ`, so both sides vanish, while on the real axis `σ ↦ θ(0, σ)` is not even
continuous (it is `0` at `σ = 0` and at least `1` at `σ = it`, `t > 0`).

## Main results

* `TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`: the heat equation for
  `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`.
* `TauCeti.hasDerivAt_jacobiThetaOne_snd`, …, `TauCeti.hasDerivAt_jacobiThetaFour_snd`: the heat
  equation for `θ₁, …, θ₄` (DLMF 20.13.1).

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.4.
* K. Chandrasekharan, *Elliptic Functions*, Ch. V, (4.1).
* NIST *Digital Library of Mathematical Functions*, 20.13.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The second `z`-derivative of `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`. -/
private theorem iterate_deriv_two_cexp_mul_jacobiTheta₂ (b c z τ : ℂ) :
    deriv^[2] (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        jacobiTheta₂ (w / π + c + b * τ) τ) z =
      cexp (2 * I * b * z + π * I * b ^ 2 * τ) *
        ((2 * I * b) ^ 2 * jacobiTheta₂ (z / π + c + b * τ) τ +
          4 * I * b * (π : ℂ)⁻¹ * jacobiTheta₂' (z / π + c + b * τ) τ +
            (π : ℂ)⁻¹ ^ 2 * deriv (jacobiTheta₂' · τ) (z / π + c + b * τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiTheta₂_undef _ hτ, jacobiTheta₂'_undef _ hτ]
  have hE (w : ℂ) : HasDerivAt (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ))
      (2 * I * b * cexp (2 * I * b * w + π * I * b ^ 2 * τ)) w := by
    refine (((hasDerivAt_id w).const_mul (2 * I * b)).add_const (π * I * b ^ 2 * τ)).cexp
      |>.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hu (w : ℂ) : HasDerivAt (fun w => w / π + c + b * τ) (π : ℂ)⁻¹ w := by
    simpa [one_div] using (((hasDerivAt_id w).div_const (π : ℂ)).add_const c).add_const (b * τ)
  have hθ (w : ℂ) : HasDerivAt (fun w => jacobiTheta₂ (w / π + c + b * τ) τ)
      (jacobiTheta₂' (w / π + c + b * τ) τ * (π : ℂ)⁻¹) w :=
    (hasDerivAt_jacobiTheta₂_fst _ hτ).comp w (hu w)
  have hθ' (w : ℂ) : HasDerivAt (fun w => jacobiTheta₂' (w / π + c + b * τ) τ)
      (deriv (jacobiTheta₂' · τ) (w / π + c + b * τ) * (π : ℂ)⁻¹) w :=
    (differentiableAt_jacobiTheta₂'_fst _ τ).hasDerivAt.comp w (hu w)
  have hD : deriv (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
      jacobiTheta₂ (w / π + c + b * τ) τ) = fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        (2 * I * b * jacobiTheta₂ (w / π + c + b * τ) τ +
          (π : ℂ)⁻¹ * jacobiTheta₂' (w / π + c + b * τ) τ) :=
    funext fun w => by
      refine ((hE w).mul (hθ w)).deriv.trans ?_
      ring
  have hD2 : HasDerivAt (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
      (2 * I * b * jacobiTheta₂ (w / π + c + b * τ) τ +
        (π : ℂ)⁻¹ * jacobiTheta₂' (w / π + c + b * τ) τ)) _ z :=
    (hE z).mul (((hθ z).const_mul (2 * I * b)).add ((hθ' z).const_mul (π : ℂ)⁻¹))
  rw [Function.iterate_succ_apply', Function.iterate_one, hD, hD2.deriv]
  ring

/-- **The heat equation for shifted theta functions.** For complex `b`, `c` and `τ.im ≠ 0`, the
function `F(z, τ) = e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, with `θ = jacobiTheta₂`, satisfies
`∂F/∂τ = -(iπ/4) ∂²F/∂z²`; for `τ.im < 0` both sides are `0`. -/
theorem hasDerivAt_cexp_mul_jacobiTheta₂_snd (b c z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ => cexp (2 * I * b * z + π * I * b ^ 2 * σ) *
        jacobiTheta₂ (z / π + c + b * σ) σ)
      (-(I * π / 4) * deriv^[2] (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        jacobiTheta₂ (w / π + c + b * τ) τ) z) τ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hEτ : HasDerivAt (fun σ => cexp (2 * I * b * z + π * I * b ^ 2 * σ))
      (π * I * b ^ 2 * cexp (2 * I * b * z + π * I * b ^ 2 * τ)) τ := by
    refine (((hasDerivAt_id τ).const_mul (π * I * b ^ 2)).const_add (2 * I * b * z)).cexp
      |>.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  rw [iterate_deriv_two_cexp_mul_jacobiTheta₂ b c z τ]
  refine (hEτ.mul (hasDerivAt_jacobiTheta₂_add_mul_snd (z / π + c) b hτ)).congr_deriv ?_
  generalize jacobiTheta₂ (z / π + c + b * τ) τ = A
  generalize jacobiTheta₂' (z / π + c + b * τ) τ = B
  generalize deriv (jacobiTheta₂' · τ) (z / π + c + b * τ) = C
  generalize cexp (2 * I * b * z + π * I * b ^ 2 * τ) = E
  -- after clearing the denominators `π` and `I`, the identity reduces to `I ^ 2 = -1`
  field_simp
  linear_combination E * (4 * π * I * b * (π * I * b * A + B) + C) * I_sq

/-- **The heat equation for `θ₃`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₃/∂τ (z|τ) = -(iπ/4) ∂²θ₃/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaThree_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaThree z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaThree w τ) z) τ := by
  simpa [jacobiThetaThree_def] using hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 0 z hτ

/-- **The heat equation for `θ₄`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₄/∂τ (z|τ) = -(iπ/4) ∂²θ₄/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaFour_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaFour z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaFour w τ) z) τ := by
  simpa [jacobiThetaFour_def] using
    hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 (1 / 2) z hτ

/-- `θ₂` as the shifted theta function `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)` with `b = 1/2`,
`c = 0`. -/
private theorem jacobiThetaTwo_eq_cexp_mul (z τ : ℂ) :
    jacobiThetaTwo z τ = cexp (2 * I * (1 / 2) * z + π * I * (1 / 2) ^ 2 * τ) *
      jacobiTheta₂ (z / π + 0 + 1 / 2 * τ) τ := by
  rw [jacobiThetaTwo_def, thetaMultiplier_def]
  congr 2 <;> ring

/-- **The heat equation for `θ₂`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₂/∂τ (z|τ) = -(iπ/4) ∂²θ₂/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaTwo_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaTwo z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaTwo w τ) z) τ := by
  simp only [jacobiThetaTwo_eq_cexp_mul]
  exact hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) 0 z hτ

/-- **The heat equation for `θ₁`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₁/∂τ (z|τ) = -(iπ/4) ∂²θ₁/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaOne_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaOne z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaOne w τ) z) τ := by
  -- `θ₁` is `-i` times the shifted theta function with `b = c = 1/2`
  have h (w σ : ℂ) : jacobiThetaOne w σ = -I * (cexp (2 * I * (1 / 2) * w +
      π * I * (1 / 2) ^ 2 * σ) * jacobiTheta₂ (w / π + 1 / 2 + 1 / 2 * σ) σ) := by
    rw [jacobiThetaOne_def, thetaMultiplier_def, mul_assoc]
    congr 3 <;> ring
  simp only [h, Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_const_mul_field']
  exact (hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) (1 / 2) z hτ).const_mul (-I)
    |>.congr_deriv
    (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring)

end TauCeti
