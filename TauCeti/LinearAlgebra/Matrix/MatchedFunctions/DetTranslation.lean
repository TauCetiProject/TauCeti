/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Block
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Twisted translations of functions of matrices

Let `χ` be a multiplicative character of a commutative ring `R`. The group `GL n R` acts on the
functions of matrices with rows `n` by the twisted translations
`(A • Ψ) x = χ (det A) * Ψ (A⁻¹ * x)`. The row block function `TauCeti.blockRowFunction χ f`,
`x = [x₁ | x₂] ↦ χ (det x₂) * f (x₂⁻¹ * x₁)`, is invariant under this action: the
factor `χ (det A)` cancels the change of `χ (det x₂)`, and `x₂⁻¹ * x₁` does not change.

## Main definitions

* `TauCeti.detTranslation χ`: the representation of `GL n R` by twisted translations.

## Main results

* `TauCeti.detTranslation_blockRowFunction`: the row block function is invariant.

## References

The action and the invariance follow `New.Rows.twistedTranslate` and
`New.Rows.twistedTranslate_fullDatum` in `src/New/OneLift/ComparisonOperator/OneExchange.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti

variable {n c R C : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommSemiring C]
  (χ : MulChar R C)

/-- The action of `GL n R` on functions of matrices with rows `n` by twisted translations:
`A` sends `Ψ` to `x ↦ χ (det A) * Ψ (A⁻¹ * x)`. -/
noncomputable def detTranslation : Representation C (GL n R) (Matrix n c R → C) :=
  (Representation.ofLinearCharacter
    (χ.toUnitHom.comp GeneralLinearGroup.det)).funLeft (Matrix n c R)

/-- The value of a twisted translate. -/
@[simp]
theorem detTranslation_apply (A : GL n R) (Ψ : Matrix n c R → C) (x : Matrix n c R) :
    detTranslation χ A Ψ x = χ (A : Matrix n n R).det * Ψ ((↑A⁻¹ : Matrix n n R) * x) := by
  simp [detTranslation]

variable {χ}

/-- **The row block function is invariant under twisted translations.** The factor `χ (det A)`
cancels the change of `χ (det x₂)`, and `x₂⁻¹ * x₁` does not change. -/
@[simp]
theorem detTranslation_blockRowFunction (A : GL n R) (f : Matrix n c R → C) :
    detTranslation χ A (blockRowFunction χ f) = blockRowFunction χ f := by
  ext x
  rw [← x.fromCols_toCols]
  generalize x.toCols₂ = y
  by_cases hy : IsUnit y
  · obtain ⟨Y, rfl⟩ := hy
    simp [blockRowFunction_apply, mul_fromCols, ← mul_assoc (χ _), ← map_mul, ← det_mul,
      Matrix.mul_inv_rev, Matrix.mul_assoc]
  · have hy' : ¬IsUnit ((↑A⁻¹ : Matrix n n R) * y) := by simpa using hy
    rw [detTranslation_apply, mul_fromCols, blockRowFunction_eq_zero (by simpa using hy'),
      blockRowFunction_eq_zero (by simpa using hy), mul_zero]

end TauCeti
