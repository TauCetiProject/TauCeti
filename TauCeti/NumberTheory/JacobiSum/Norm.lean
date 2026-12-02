/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.MulChar.Real

/-!
# Absolute values of complex Jacobi sums

For nontrivial complex multiplicative characters `χ` and `ψ` of a finite field `F`, the Jacobi sum
`J(χ, ψ)` has absolute value `1` when `χ * ψ = 1` (since `J(χ, χ⁻¹) = -χ(-1)` by
`jacobiSum_nontrivial_inv`) and `√(#F)` when `χ * ψ ≠ 1` (from the Gauss-sum factorization
`jacobiSum_mul_nontrivial` against `TauCeti.FiniteField.stdAddChar` and `TauCeti.norm_gaussSum`).

## Main results

* `TauCeti.norm_jacobiSum_of_mul_eq_one`: `‖J(χ, ψ)‖ = 1` when `χ ≠ 1` and `χ * ψ = 1`.
* `TauCeti.norm_jacobiSum_of_mul_ne_one`: `‖J(χ, ψ)‖ = √(#F)` when `χ ≠ 1`, `ψ ≠ 1`, and
  `χ * ψ ≠ 1`.
* `TauCeti.norm_jacobiSum`: `‖J(χ, ψ)‖ = if χ * ψ = 1 then 1 else √(#F)` when `χ ≠ 1` and
  `ψ ≠ 1`.
-/

public section

namespace TauCeti

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` is `1` when `χ ≠ 1` and `χ * ψ = 1`. -/
theorem norm_jacobiSum_of_mul_eq_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hmul : χ * ψ = 1) : ‖jacobiSum χ ψ‖ = 1 := by
  have hψ : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [hψ, jacobiSum_nontrivial_inv hχ, norm_neg, ← Units.coe_neg_one, MulChar.norm_apply_unit]

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` is `√(#F)` when `χ ≠ 1`, `ψ ≠ 1`, and
`χ * ψ ≠ 1`. -/
theorem norm_jacobiSum_of_mul_ne_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : χ * ψ ≠ 1) : ‖jacobiSum χ ψ‖ = √(Fintype.card F) := by
  have hφ := FiniteField.isPrimitive_stdAddChar F
  have hJ := congrArg norm (jacobiSum_mul_nontrivial hmul (FiniteField.stdAddChar F))
  rw [norm_mul, norm_mul, norm_gaussSum hmul hφ, norm_gaussSum hχ hφ, norm_gaussSum hψ hφ] at hJ
  have hpos : 0 < √(Fintype.card F) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  exact mul_left_cancel₀ hpos.ne' hJ

/-- The absolute value of a complex Jacobi sum `J(χ, ψ)` for nontrivial characters `χ` and `ψ`
is `1` if `χ * ψ = 1` and `√(#F)` if `χ * ψ ≠ 1`. -/
theorem norm_jacobiSum {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    [Decidable (χ * ψ = 1)] (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = if χ * ψ = 1 then 1 else √(Fintype.card F) := by
  split_ifs with hmul
  · exact norm_jacobiSum_of_mul_eq_one hχ hmul
  · exact norm_jacobiSum_of_mul_ne_one hχ hψ hmul

end TauCeti
