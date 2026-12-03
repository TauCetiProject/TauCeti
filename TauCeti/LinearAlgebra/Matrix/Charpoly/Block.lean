/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The characteristic polynomial of a block-diagonal matrix

The characteristic polynomial of the block-diagonal matrix `Matrix.blockDiagonal' A`, whose blocks
`A i` may have different sizes, is the product of the characteristic polynomials of the blocks
(`Matrix.charpoly_blockDiagonal'`). This extends Mathlib's `Matrix.charpoly_fromBlocks_zero₁₂`
from two blocks to finitely many.

If a square matrix `M` is block triangular for the splitting of the indices along a predicate, its
characteristic polynomial is the product of those of the two diagonal blocks
(`Matrix.twoBlockTriangular_charpoly`). In particular, if the column `i` of `M` vanishes off the
diagonal, its characteristic polynomial is `(X - M i i)` times that of the square block on the
other indices (`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toBlock`), and a matrix over a commutative
ring with irreducible characteristic polynomial has a nonzero entry across every nontrivial
bipartition of its index set (`Matrix.exists_ne_zero_of_irreducible_charpoly`).

## Provenance

`Matrix.exists_ne_zero_of_irreducible_charpoly` adapts
`New.Variety.exists_ne_zero_of_irreducible_charpoly` from
`src/Lib/GaloisRep/Main/CuspidalTypes.lean` in `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from fields to arbitrary commutative rings.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
  [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- The characteristic polynomial of a block-diagonal matrix, whose blocks may have different
sizes, is the product of the characteristic polynomials of its blocks. -/
@[simp]
theorem charpoly_blockDiagonal' (A : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  have h : charmatrix (blockDiagonal' A) = blockDiagonal' fun i ↦ charmatrix (A i) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rcases eq_or_ne i j with rfl | h
    · simp [charmatrix_apply, blockDiagonal'_apply_eq, diagonal_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ h, h]
  simp only [charpoly, h, det_blockDiagonal']

section ColumnBlock

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `M` is block triangular for the splitting of the indices along a predicate `p`, its
characteristic polynomial is the product of those of the two diagonal blocks. This is the
characteristic polynomial analogue of Mathlib's `Matrix.twoBlockTriangular_det`. -/
theorem twoBlockTriangular_charpoly (M : Matrix n n R) (p : n → Prop) [DecidablePred p]
    (h : ∀ i, ¬p i → ∀ j, p j → M i j = 0) :
    M.charpoly = (M.toBlock p p).charpoly * (M.toBlock (¬p ·) (¬p ·)).charpoly := by
  -- The characteristic matrix is block triangular as well, as its diagonal lies in the blocks.
  have h_tri : ∀ i, ¬p i → ∀ j, p j → M.charmatrix i j = 0 := fun i hi j hj ↦ by
    have hij : i ≠ j := fun hij ↦ hi (hij ▸ hj)
    rw [charmatrix_apply_ne _ _ _ hij, h i hi j hj, C_0, neg_zero]
  rw [charpoly, twoBlockTriangular_det _ p h_tri]
  congr 1 <;> rw [charpoly] <;> congr 1 <;> ext <;>
    simp [charmatrix_apply, diagonal_apply, Subtype.ext_iff]

/-- If the column `i` of `M` vanishes off the diagonal, the characteristic polynomial of `M` is
`X - M i i` times that of the square block of `M` on the indices other than `i`. -/
theorem charpoly_eq_X_sub_C_mul_charpoly_toBlock {M : Matrix n n R} {i : n}
    (hM : ∀ j ≠ i, M j i = 0) :
    M.charpoly = (X - C (M i i)) * (M.toBlock (· ≠ i) (· ≠ i)).charpoly := by
  rw [twoBlockTriangular_charpoly M (· = i) fun r hr c hc ↦ hc ▸ hM r hr]
  congr 1
  -- The block on `i` alone is the square block of `id` at `i`.
  change (M.toSquareBlock id i).charpoly = _
  rw [charpoly, charmatrix_toSquareBlock, det_toSquareBlock_id, charmatrix_apply_eq]

/-- A matrix over a commutative ring with irreducible characteristic polynomial is not block
triangular: for every nontrivial bipartition `p` of its index set, some entry in a row satisfying
`p` and a column not satisfying `p` is nonzero. -/
theorem exists_ne_zero_of_irreducible_charpoly {A : Matrix n n R} (hA : Irreducible A.charpoly)
    {p : n → Prop} (h₁ : ∃ j : n, p j) (h₂ : ∃ i : n, ¬ p i) :
    ∃ j i : n, p j ∧ ¬ p i ∧ A j i ≠ 0 := by
  classical
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hA.not_isUnit (isUnit_of_subsingleton _)
  by_contra! h_zero
  have h_factor := twoBlockTriangular_charpoly A (¬ p ·) fun j hj i hi ↦
    h_zero j i (not_not.mp hj) hi
  have h_not_unit (q : n → Prop) [DecidablePred q] (hq : ∃ x : n, q x) :
      ¬ IsUnit (A.toBlock q q).charpoly := by
    rintro ⟨u, hu⟩
    have hmul : (A.toBlock q q).charpoly * (↑u⁻¹ : R[X]) = 1 := by
      rw [← hu, Units.mul_inv]
    have hne : (↑u⁻¹ : R[X]) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have hdeg := (Matrix.charpoly_monic (A.toBlock q q)).natDegree_mul' hne
    rw [hmul, natDegree_one, Matrix.charpoly_natDegree_eq_dim] at hdeg
    have hpos : 0 < Fintype.card {x : n // q x} :=
      Fintype.card_pos_iff.mpr ⟨⟨hq.choose, hq.choose_spec⟩⟩
    omega
  rcases hA.isUnit_or_isUnit h_factor with h_unit | h_unit
  · exact h_not_unit (¬ p ·) h₂ h_unit
  · exact h_not_unit (¬ ¬ p ·) (let ⟨j, hj⟩ := h₁; ⟨j, not_not.mpr hj⟩) h_unit

end ColumnBlock

end Matrix
