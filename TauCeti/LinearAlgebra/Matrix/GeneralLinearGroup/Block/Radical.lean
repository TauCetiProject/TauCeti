/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Idempotents.Radical

/-!
# Block coordinates for a coordinate parabolic's unipotent radical

Separating a coordinate subset from its complement puts the unipotent radical in the usual
block form: identity diagonal blocks and a single arbitrary upper-right block.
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

end Matrix
