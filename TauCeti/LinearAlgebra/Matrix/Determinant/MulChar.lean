/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Multiplicative characters of matrix determinants

For a multiplicative character `χ : MulChar R S`, the function `x ↦ χ x.det` on square matrices
over `R` is supported on the invertible matrices, and translation by an invertible matrix rescales
it. This file records both facts as identities of functions. When `GL n R` is finite, the first
writes `x ↦ χ x.det` as a combination of point masses at the elements of `GL n R`, so that a linear
functional, such as a period, is determined on it by its values on those point masses.

* `MulChar.det_eq_sum_gl`: if `GL n R` is finite, the function `x ↦ χ x.det` expands as
  `∑ y : GL n R, χ (y : Matrix n n R).det • Pi.single (y : Matrix n n R) 1`.
* `MulChar.smul_det_inv_mul_eq`: `x ↦ χ x.det` is an eigenfunction for left translation: for
  `k : GL n R`, multiplying the translate `x ↦ χ (k⁻¹ * x).det` by `χ (k : Matrix n n R).det`
  recovers `x ↦ χ x.det`.

## Provenance

Adapted from `New.Rows.detPeriod_eq_stdClassSum_sum` and
`New.Rows.stdLevel_le_rightStabilizer_detKernel` in
`grh/src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from residue rings of a CM field and `ℂ`
to arbitrary commutative rings `R` and arbitrary commutative semirings/monoids with zero `S`.
-/

public section

namespace MulChar

variable {R S n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Scaling the left-translated determinant character `y ↦ χ (k⁻¹ * y).det` by `χ k.det` recovers
`y ↦ χ y.det` for every `k : GL n R`. -/
theorem smul_det_inv_mul_eq [CommMonoidWithZero S] (χ : MulChar R S) (k : GL n R) :
    χ (k : Matrix n n R).det • (fun y : Matrix n n R ↦ χ (((k⁻¹ : GL n R) : Matrix n n R) * y).det)
      = fun y : Matrix n n R ↦ χ y.det := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← Matrix.det_mul, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]

/-- If `GL n R` is finite, for instance if `R` is finite, the determinant character `x ↦ χ x.det`
expands as the sum over `GL n R` of `χ y.det` times the indicator `Pi.single y 1`. -/
theorem det_eq_sum_gl [CommSemiring S] [Fintype (GL n R)] [DecidableEq R] (χ : MulChar R S) :
    (fun x : Matrix n n R ↦ χ x.det) =
      ∑ y : GL n R, χ (y : Matrix n n R).det • Pi.single (y : Matrix n n R) (1 : S) := by
  funext x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [Finset.sum_apply, Pi.single_apply, Units.val_inj]
  · have hne (y : GL n R) : x ≠ y := fun h ↦ hx (h ▸ y.isUnit)
    simp [Finset.sum_apply, hne, χ.map_nonunit (mt (Matrix.isUnit_iff_isUnit_det x).2 hx)]

end MulChar
