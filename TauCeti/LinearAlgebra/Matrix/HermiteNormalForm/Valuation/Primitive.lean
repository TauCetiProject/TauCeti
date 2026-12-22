/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Valuation.Pair
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Order.Preorder.Finite

/-!
# Primitive frames over a valuation pair

Let `R ⊆ A` be a valuation pair (`Subring.IsValuationPair R`), for instance the integral finite
adeles inside the finite adeles of a Dedekind domain
(`IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`). An `n × p` matrix `X` over
`A` with a left inverse over `A` becomes *primitive*, the image of a matrix over `R` with a left
inverse over `R`, after right multiplication by an element of `GL_p(A)`, and this element can be
chosen block upper triangular for any ranking of the columns by a preorder.

## Main results

* `Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`: for a ranking `wt` of the columns
  by a preorder, some `b ∈ GL_p(A)` block upper triangular for `wt` makes `X b` primitive.
* `Subring.exists_forall_mem_conjTranspose_mulVec_eq`: for a star-closed `R`, a vector `a` with
  `b* a` integral is `X* l` for an integral vector `l`.

## Method

Refine `wt` to a ranking `r : p → ℕ` that strictly increases along `wt`
(`TauCeti.exists_injective_nat_lt_of_apply_lt`). Triangular row reduction over the valuation pair
(`Subring.IsValuationPair.exists_blockTriangular_and_eq_zero_off_range`) gives `W ∈ GL_n(R)` with
`W X = E T`, where `E` is the standard frame on the image of an embedding `p ↪ n` and `T` is
block triangular for `r`. The left inverse of `X` makes `T` invertible, and `b = T⁻¹`,
`Y = W⁻¹ E` and `M = Eᵀ W` work. Inverting needs the linear order on `ℕ`
(`Matrix.blockTriangular_inv_of_blockTriangular`), and triangularity for `r` implies it for `wt`.

## Provenance

`New.IsValuationPair.exists_isPrimitiveMatrix_mul` in
`src/Lib/General/LinearAlgebra/HermiteForm.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), with the same statement and proof plan.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §3.3.2.
-/

public section

open Matrix

namespace Subring

variable {A : Type*} [CommRing A] {R : Subring A} {n p α : Type*} [Fintype n] [Fintype p]
  [DecidableEq p] [Preorder α]

/-- **Primitive frames up to block triangular changes of basis.** Let `R ⊆ A` be a valuation pair,
`X` an `n × p` matrix over `A` with a left inverse and `wt` a ranking of `p` by a preorder. Then
`X b` is primitive (the image of a matrix `Y` over `R` with a left inverse over `R`) for some
`b ∈ GL_p(A)` block upper triangular for `wt`. -/
theorem IsValuationPair.exists_blockTriangular_mul_eq_map (hR : R.IsValuationPair)
    (wt : p → α) {X : Matrix n p A} {L : Matrix p n A} (hL : L * X = 1) :
    ∃ b : GL p A, (b : Matrix p p A).BlockTriangular wt ∧ ∃ (Y : Matrix n p R) (M : Matrix p n R),
      M * Y = 1 ∧ X * (b : Matrix p p A) = Y.map Subtype.val := by
  classical
  cases subsingleton_or_nontrivial A
  · have : Subsingleton R := Subtype.val_injective.subsingleton
    exact ⟨1, blockTriangular_one, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨e⟩ : Nonempty (p ↪ n) := Function.Embedding.nonempty_of_card_le <| by
    simpa [hL, rank_one] using (rank_mul_le_right L X).trans (rank_le_card_height X)
  obtain ⟨r, -, hr⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt wt
  obtain ⟨W, hT, h0⟩ := hR.exists_blockTriangular_and_eq_zero_off_range X e r
  set W' := GeneralLinearGroup.map R.subtype W with hW'
  -- `W X = E T` with `E` the standard frame on the coordinates `e` and `T = (W X)|ₑ`.
  set T := ((W' : Matrix n n A) * X).submatrix e id
  set E : Matrix n p R := (1 : Matrix n n R).submatrix id e
  have hE : E.map Subtype.val = (1 : Matrix n n A).submatrix id e := by
    rw [← submatrix_map, Matrix.map_one _ rfl rfl]
  have hY : (W' : Matrix n n A) * X = (1 : Matrix n n A).submatrix id e * T := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      simp [T, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
    · rw [h0 i hi j, submatrix_one_mul_apply_eq_zero T hi j]
  -- The left inverse of `X` gives a left inverse of `T`, so `T` is a unit.
  have hTL : L * ((W'⁻¹ : GL n A) : Matrix n n A) * (1 : Matrix n n A).submatrix id e * T = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← hY, ← Matrix.mul_assoc (W'⁻¹ : GL n A).val, Units.inv_mul, Matrix.one_mul, hL]
  let Tu : GL p A := ⟨T, _, mul_eq_one_comm.mp hTL, hTL⟩
  have hTu : (Tu : Matrix p p A) = T := rfl
  -- `Tu⁻¹` is block triangular for the linear ranking `r`, hence for `wt`.
  have hTu' : ((Tu⁻¹ : GL p A) : Matrix p p A).BlockTriangular r :=
    TauCeti.mem_blockTriangularGroup_iff.mp <|
      inv_mem (TauCeti.mem_blockTriangularGroup_iff.mpr hT)
  -- The entries of `W⁻¹` over `A` are those of `W⁻¹` over `R` (`GeneralLinearGroup.map`).
  have hW : ((W'⁻¹ : GL n A) : Matrix n n A) = ((W⁻¹ : GL n R) : Matrix n n R).map Subtype.val := by
    ext i j
    rw [hW', ← Matrix.GeneralLinearGroup.map_inv]
    exact Matrix.GeneralLinearGroup.map_apply _ _ _ _
  refine ⟨Tu⁻¹, fun _ _ h ↦ hTu' (hr _ _ h), ((W⁻¹ : GL n R) : Matrix n n R) * E,
    Eᵀ * (W : Matrix n n R), ?_, ?_⟩
  · simp only [Matrix.mul_assoc, E, transpose_submatrix, transpose_one]
    rw [← Matrix.mul_assoc W.val, Units.mul_inv, Matrix.one_mul]
    exact submatrix_one_mul_submatrix_one e
  · have hX : X = ((W'⁻¹ : GL n A) : Matrix n n A) * ((1 : Matrix n n A).submatrix id e * T) := by
      rw [← hY, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    -- `Subtype.val` is the coercion of the ring homomorphism `R.subtype`.
    have hmap : (((W⁻¹ : GL n R) : Matrix n n R) * E).map Subtype.val =
        ((W⁻¹ : GL n R) : Matrix n n R).map Subtype.val * E.map Subtype.val :=
      Matrix.map_mul (f := R.subtype)
    rw [hX, hmap, hE, ← hW, ← hTu]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- **Coordinates along a primitive frame.** Let `R ⊆ A` be closed under `star`, and let
`X b = Y` for `b ∈ GL_p(A)` and a matrix `Y` over `R` with a left inverse `M` over `R`. If `b* a`
has entries in `R`, then `a = X* l` for a vector `l` with entries in `R`, namely `l = M* b* a`. -/
theorem exists_forall_mem_conjTranspose_mulVec_eq [StarRing A] (hR : ∀ x ∈ R, star x ∈ R)
    {X : Matrix n p A} {b : GL p A} {Y : Matrix n p R} {M : Matrix p n R} (hMY : M * Y = 1)
    (hXb : X * (b : Matrix p p A) = Y.map Subtype.val) {a : p → A}
    (ha : ∀ i, ((b : Matrix p p A)ᴴ *ᵥ a) i ∈ R) :
    ∃ l : n → A, (∀ i, l i ∈ R) ∧ Xᴴ *ᵥ l = a := by
  refine ⟨(M.map Subtype.val)ᴴ *ᵥ ((b : Matrix p p A)ᴴ *ᵥ a), fun k ↦ ?_, ?_⟩
  · simp only [mulVec, dotProduct, conjTranspose_apply, map_apply]
    exact sum_mem fun j _ ↦ mul_mem (hR _ (M j k).property) (ha j)
  -- `M X b = M Y = 1`, so `X* M*` inverts `b*`.
  have hmap : (M * Y).map Subtype.val = M.map Subtype.val * Y.map Subtype.val :=
    Matrix.map_mul (f := R.subtype)
  have hMX : M.map Subtype.val * X * (b : Matrix p p A) = 1 := by
    rw [Matrix.mul_assoc, hXb, ← hmap, hMY, Matrix.map_one _ rfl rfl]
  have h1 : (b : Matrix p p A)ᴴ * (Xᴴ * (M.map Subtype.val)ᴴ) = 1 := by
    simpa [Matrix.mul_assoc, conjTranspose_mul] using congrArg conjTranspose hMX
  rw [mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 h1, one_mulVec]

end Subring
