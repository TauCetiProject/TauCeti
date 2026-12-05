/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct

/-!
# Jacobi's product formula and nonvanishing of the theta function

Specializing the field-general quadratic theta product formula (`TauCeti.tsum_zpow_sq`) and
nonvanishing theorem (`TauCeti.tsum_zpow_sq_ne_zero`) from
`TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct` to `q = e^{π i τ}` on the upper
half-plane gives the infinite product formula and nonvanishing of Mathlib's `jacobiTheta`.

## Main results

* `TauCeti.jacobiTheta_eq_tsum_zpow_sq`: `jacobiTheta τ` written as
  `∑' k : ℤ, (e^{π i τ}) ^ (k ^ 2)`.
* `TauCeti.jacobiTheta_eq_tprod`: the infinite product expansion of `jacobiTheta τ` on the upper
  half-plane.
* `TauCeti.jacobiTheta_ne_zero`, `TauCeti.jacobiTheta_two_mul_ne_zero`: `jacobiTheta τ ≠ 0` and
  `jacobiTheta (2 * z) ≠ 0` on the upper half-plane.

## References

* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum* (1829), §61.
* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), 440–481.
-/

public section

open Complex
open scoped Real UpperHalfPlane

namespace TauCeti


/-- `jacobiTheta τ` written as the quadratic nome series `∑' k : ℤ, (e^{π i τ}) ^ (k ^ 2)`. -/
theorem jacobiTheta_eq_tsum_zpow_sq (τ : ℂ) :
    jacobiTheta τ = ∑' k : ℤ, cexp (π * I * τ) ^ (k ^ 2) := by
  rw [jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- **Jacobi's product formula** for `jacobiTheta` on the upper half-plane: with `s = e^{π i τ}`
and `q = e^{2π i τ}`,
`θ(τ) = (∏_{n ≥ 0} (1 + s^{2n+1}))² ∏_{n ≥ 1} (1 - qⁿ)`. -/
theorem jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  rw [jacobiTheta_eq_tsum_zpow_sq,
    tsum_zpow_sq (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ),
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]

/-- The Jacobi theta function `jacobiTheta` does not vanish on the upper half-plane. -/
theorem jacobiTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  rw [jacobiTheta_eq_tsum_zpow_sq]
  exact tsum_zpow_sq_ne_zero (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)

/-- `jacobiTheta (2 * z)` does not vanish for `z` in the upper half-plane. -/
@[simp]
theorem jacobiTheta_two_mul_ne_zero (z : ℍ) : jacobiTheta (2 * (z : ℂ)) ≠ 0 :=
  jacobiTheta_ne_zero (by simpa using mul_pos two_pos z.im_pos)

end TauCeti
