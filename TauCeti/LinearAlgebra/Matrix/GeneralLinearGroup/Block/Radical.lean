/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Idempotents.Radical
import Mathlib.LinearAlgebra.Matrix.Reindex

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
  let L := reindexRingEquiv R e.symm
  have hL (M : Matrix n n R) : L M = M.submatrix e e := by
    simp only [L, coe_reindexRingEquiv, reindex_apply, Equiv.symm_symm]
  have hId : (1 : Matrix (T ⊕ (Tᶜ : Set n)) (T ⊕ (Tᶜ : Set n)) R) =
      fromBlocks 1 0 0 1 := fromBlocks_one.symm
  have hp : L (diagonal (T.indicator 1)) = fromBlocks 1 0 0 0 := by
    rw [hL, submatrix_diagonal_equiv]
    have he : T.indicator (1 : n → R) ∘ e = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := by
      funext i
      cases i with
      | inl i => simp [e, i.property]
      | inr i =>
        simp only [Function.comp_apply, Sum.elim_inr, e, Equiv.Set.sumCompl_apply_inr,
          Set.indicator_of_notMem i.property]
    rw [he, ← fromBlocks_diagonal, diagonal_one, diagonal_zero]
  have hpc : L (1 - diagonal (T.indicator 1)) = fromBlocks 0 0 0 1 := by
    rw [map_sub, map_one, hp, hId, sub_eq_iff_eq_add, fromBlocks_add]
    simp
  have hZ : (Z.submatrix e e).toBlocks₁₂ = Z.submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [toBlocks₁₂, of_apply, submatrix_apply, e, Equiv.Set.sumCompl_apply_inl,
      Equiv.Set.sumCompl_apply_inr]
  rw [← hL, IsIdempotentElem.coe_radicalHom, toAdd_ofAdd, map_add, map_one, map_mul, map_mul,
    hp, hpc, hL Z, ← fromBlocks_toBlocks (Z.submatrix e e), hId]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, fromBlocks_add, hZ]

end Matrix
