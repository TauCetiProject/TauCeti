/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases

/-!
# The Weyl element `!![0, -1; 1, 0]` and the big cell of `2 × 2` matrices

The Weyl element `!![0, -1; 1, 0]` of the Bruhat decomposition of `2 × 2` matrices is invertible
over every ring (`TauCeti.isUnit_weylElement_fin_two`), and conjugation by it exchanges the two
diagonal entries of a matrix (`TauCeti.weylElement_mul_mul_inv_fin_two`). Over a division ring,
every `2 × 2` matrix whose lower left entry is nonzero is an upper triangular matrix times the
Weyl element times a unipotent upper triangular matrix
(`TauCeti.eq_upper_mul_weylElement_mul_upper_fin_two`).

This matrix is the underlying matrix of `TauCeti.transvectionWeylElement` for the indices `1, 0`,
the three-factor transvection word. The permutation matrix `!![0, 1; 1, 0]`
(`TauCeti.GL2WeylElement`) represents the same element of the Weyl group but differs by a sign.
-/

public section

namespace TauCeti

/-- The Weyl element `!![0, -1; 1, 0]` is invertible, with inverse `!![0, 1; -1, 0]`. -/
theorem isUnit_weylElement_fin_two (R : Type*) [Ring R] :
    IsUnit (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨⟨!![0, -1; 1, 0], !![0, 1; -1, 0], ?_, ?_⟩, rfl⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugation by the Weyl element `!![0, -1; 1, 0]` exchanges the two diagonal entries of a
`2 × 2` matrix and exchanges its two off-diagonal entries up to sign. -/
theorem weylElement_mul_mul_inv_fin_two {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    !![0, -1; 1, 0] * M * !![0, 1; -1, 0] = !![M 1 1, -M 1 0; -M 0 1, M 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Conjugation by the inverse `!![0, 1; -1, 0]` of the Weyl element is conjugation by the Weyl
element: it exchanges the two diagonal entries of a `2 × 2` matrix and exchanges its two
off-diagonal entries up to sign. -/
theorem weylElement_inv_mul_mul_fin_two {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    !![0, 1; -1, 0] * M * !![0, -1; 1, 0] = !![M 1 1, -M 1 0; -M 0 1, M 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Over a division ring, a `2 × 2` matrix with nonzero lower left entry is an upper triangular
matrix times the Weyl element `!![0, -1; 1, 0]` times a unipotent upper triangular matrix. -/
theorem eq_upper_mul_weylElement_mul_upper_fin_two {D : Type*} [DivisionRing D]
    (M : Matrix (Fin 2) (Fin 2) D) (hc : M 1 0 ≠ 0) :
    M = !![M 0 0 * (M 1 0)⁻¹ * M 1 1 - M 0 1, M 0 0; 0, M 1 0] * !![0, -1; 1, 0] *
      !![1, (M 1 0)⁻¹ * M 1 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_assoc, mul_inv_cancel_left₀ hc]

end TauCeti
