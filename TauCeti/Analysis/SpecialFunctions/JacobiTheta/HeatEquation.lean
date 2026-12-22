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
equation for all complex `b` and `c` (`TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`).

The equations are stated for `τ.im ≠ 0`: for `τ.im < 0` all these functions are Mathlib's junk
value `0` near `τ`, so both sides vanish, while on the real axis `σ ↦ θ(0, σ)` is not even
continuous (it is `0` at `σ = 0` and at least `1` at `σ = it`, `t > 0`).

## Main results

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
