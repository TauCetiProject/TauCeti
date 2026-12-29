/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Idempotents.Radical

/-!
# Block coordinates for a coordinate parabolic's unipotent radical

Separating a coordinate subset from its complement puts the unipotent radical in the usual
block form: identity diagonal blocks and a single arbitrary upper-right block
(`Matrix.submatrix_sumCompl_radicalHom`). Conversely,
`Matrix.coe_reindexGL_sumCompl_upperBlockGL_apply` gives the entries of a block unipotent matrix in
the original coordinates.
-/

public section

open Multiplicative

namespace Matrix

/-- In coordinates ordered as `T ⊕ Tᶜ`, the radical element attached to `Z` is block upper
unitriangular, with upper-right block the restriction of `Z` to `T × Tᶜ`. -/
theorem submatrix_sumCompl_radicalHom {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (T : Set n) [DecidablePred (· ∈ T)] (Z : Matrix n n R) :
    let e := Equiv.Set.sumCompl T
    (↑((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z)) : Matrix n n R).submatrix
      e e = fromBlocks 1 (Z.submatrix Subtype.val Subtype.val) 0 1 := by
  intro e
  rw [IsIdempotentElem.coe_radicalHom, toAdd_ofAdd, mul_sub, Matrix.mul_one]
  ext (i | i) (j | j)
  · simp [e, diagonal_mul, mul_diagonal, i.property, j.property, Matrix.one_apply, Subtype.coe_inj]
  · have hij : (i : n) ≠ (j : n) := fun h ↦ j.property (h ▸ i.property)
    simp [e, diagonal_mul, mul_diagonal, i.property, Set.indicator_of_notMem j.property,
      Matrix.one_apply_ne hij]
  · have hij : (i : n) ≠ (j : n) := fun h ↦ i.property (h ▸ j.property)
    simp [e, diagonal_mul, mul_diagonal, Set.indicator_of_notMem i.property, j.property,
      Matrix.one_apply_ne hij]
  · simp [e, diagonal_mul, mul_diagonal, Set.indicator_of_notMem i.property,
      Matrix.one_apply, Subtype.coe_inj]

/-- The entries of the block unipotent matrix `fromBlocks 1 X 0 1`, relabelled along
`{i // p i} ⊕ {i // ¬ p i} ≃ n`: those of `X` in the rows with `p i` and the columns with `¬ p j`,
and those of the identity matrix elsewhere. -/
theorem coe_reindexGL_sumCompl_upperBlockGL_apply {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] (p : n → Prop) [DecidablePred p] (X : Matrix {i // p i} {i // ¬ p i} R)
    (i j : n) :
    ((Equiv.sumCompl p).reindexGL R (upperBlockGL X) : Matrix n n R) i j =
      if h : p i ∧ ¬ p j then X ⟨i, h.1⟩ ⟨j, h.2⟩ else (1 : Matrix n n R) i j := by
  rw [Equiv.coe_reindexGL, coe_upperBlockGL]
  by_cases hi : p i <;> by_cases hj : p j
  · simp [hi, hj, Matrix.one_apply]
  · simp [hi, hj]
  · have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [hi, hj, hij]
  · simp [hi, hj, Matrix.one_apply]

end Matrix
