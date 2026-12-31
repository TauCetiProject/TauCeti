/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient

/-!
# Counterexamples to the quotient formula

The Crabtree–Haynsworth quotient formula `Matrix.schurCompl_schurCompl` assumes
that the nested leading blocks `K` and `E` both have unit determinant. In each example
below one of these two determinants is zero, and the iterated and the direct value of
`Matrix.schurCompl` differ.

Mathlib sets the inverse of a matrix to `0` when its determinant is not a unit. So
`schurCompl` returns the trailing block when the leading block is singular, and this value is
not the result of an elimination. In the first example this happens for both the iterated and
the direct value. In the second it happens only for the iterated value: `E` is invertible
there, and the direct value `-2` is the genuine Schur complement.

The first example works over any nontrivial commutative ring. The example with `K = 0`
assumes `7 ≠ 0`, since its two values `5` and `-2` coincide in characteristic seven.

## References

For the formula, see R. A. Brualdi and H. Schneider, *Determinantal identities*
(1983), (19).
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- For `K = (1)` and `E` the two-by-two matrix of ones, the iterated `schurCompl` is four and
the direct one is five over any nontrivial commutative ring. Both use the convention that the
inverse of a singular matrix is `0`, since `E` and `E / K = (0)` are singular. -/
theorem schurCompl_schurCompl_ne_of_det_toBlocks₁₁_eq_zero :
    let +zeta E : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 1 1 1 1
    let +zeta M := fromBlocks E (fromRows 1 2) (fromCols 1 3) (5 : Matrix Unit Unit R)
    let +zeta e := (Equiv.sumAssoc Unit Unit Unit).symm
    let +zeta S := schurCompl (M.submatrix e e)
    IsUnit E.toBlocks₁₁.det ∧ E.det = 0 ∧ schurCompl S = 4 ∧ schurCompl M = 5 ∧
      schurCompl S ≠ schurCompl M := by
  set E : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 1 1 1 1
  set M := fromBlocks E _ _ _
  set S := schurCompl (m := Unit) (M.submatrix _ _)
  have hE : E.det = 0 := by simp [E]
  have hM : schurCompl M = 5 := by
    simp [M, nonsing_inv_apply_not_isUnit E (by simp [hE])]
  have hS : schurCompl S = 4 := by
    dsimp only [S]
    rw [schurCompl_def, toBlocks₁₁_schurCompl_submatrix_sumAssoc_symm]
    norm_num [M, E, fromBlocks_fromBlocks_submatrix_sumAssoc_symm]
  refine ⟨by simp [E], hE, hS, hM, ?_⟩
  rw [hS, hM, ← sub_ne_zero]
  norm_num

omit [Nontrivial R] in
/-- For `K = (0)` and `E` the two-by-two exchange matrix, the iterated `schurCompl` is five and
the direct one is minus two, distinct whenever seven is nonzero. The iterated value uses the
convention that the inverse of a singular matrix is `0`, for `K` and for `E / K = (0)`. The direct
value uses the true inverse of `E`. -/
theorem schurCompl_schurCompl_ne_of_det_toBlocks₁₁_toBlocks₁₁_eq_zero [NeZero (7 : R)] :
    let +zeta E : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 0 1 1 0
    let +zeta M := fromBlocks E (fromRows 1 2) (fromCols 3 1) (5 : Matrix Unit Unit R)
    let +zeta e := (Equiv.sumAssoc Unit Unit Unit).symm
    let +zeta S := schurCompl (M.submatrix e e)
    E.toBlocks₁₁.det = 0 ∧ IsUnit E.det ∧ schurCompl S = 5 ∧ schurCompl M = -2 ∧
      schurCompl S ≠ schurCompl M := by
  set E : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := fromBlocks 0 1 1 0
  set M := fromBlocks E _ _ _
  set S := schurCompl (m := Unit) (M.submatrix _ _)
  have hE : E * E = 1 := by simp [E, fromBlocks_multiply]
  have hM : schurCompl M = -2 := by
    dsimp only [M]
    rw [schurCompl_fromBlocks, inv_eq_left_inv hE, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    norm_num
  have hS : schurCompl S = 5 := by
    simp [S, M, E, fromBlocks_fromBlocks_submatrix_sumAssoc_symm]
  refine ⟨by simp [E], isUnit_det_of_left_inverse hE, hS, hM, ?_⟩
  rw [hS, hM, ← sub_ne_zero]
  norm_num [← Matrix.ext_iff, ofNat_apply, NeZero.ne (7 : R)]

end TauCeti.SchurComplementExamples
