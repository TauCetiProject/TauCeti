/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RingTheory.Valuation.Pair
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair

/-!
# Primitive frames over a valuation pair

Let `R ⊆ A` be a valuation pair (`Subring.IsValuationPair R`), for instance the integral finite
adeles inside the finite adeles of a Dedekind domain
(`IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`). An `n × p` matrix `X` over
`A` with a left inverse over `A` becomes *primitive*, the image of a matrix over `R` with a left
inverse over `R`, after right multiplication by an element of `GL_p(A)`, and this element can be
chosen block upper triangular for any ranking of the columns.

## Main results

* `Subring.IsValuationPair.exists_mem_blockTriangularGroup_mul_eq_map`: for a ranking `wt` of the
  columns, some `b ∈ GL_p(A)` block upper triangular for `wt` makes `X b` primitive.

## Method

Triangular row reduction over the valuation pair
(`Subring.IsValuationPair.exists_blockTriangular_and_eq_zero_off_range`) gives `W ∈ GL_n(R)` with
`W X = E T`, where `E` is the standard frame on the image of an embedding `p ↪ n` and `T` is
block triangular. The left inverse of `X` makes `T` invertible, and `b = T⁻¹`, `Y = W⁻¹ E` and
`M = Eᵀ W` work.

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
  [DecidableEq p] [LinearOrder α]

/-- **Primitive frames up to block triangular changes of basis.** Let `R ⊆ A` be a valuation pair,
`X` an `n × p` matrix over `A` with a left inverse and `wt` a ranking of `p`. Then `X b` is
primitive (the image of a matrix `Y` over `R` with a left inverse over `R`) for some
`b ∈ GL_p(A)` block upper triangular for `wt`. -/
theorem IsValuationPair.exists_mem_blockTriangularGroup_mul_eq_map (hR : R.IsValuationPair)
    (wt : p → α) {X : Matrix n p A} {L : Matrix p n A} (hL : L * X = 1) :
    ∃ b ∈ TauCeti.blockTriangularGroup A wt, ∃ (Y : Matrix n p R) (M : Matrix p n R),
      M * Y = 1 ∧ X * (b : Matrix p p A) = Y.map Subtype.val := by
  classical
  cases subsingleton_or_nontrivial A
  · have : Subsingleton R := Subtype.val_injective.subsingleton
    exact ⟨1, one_mem _, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨e⟩ : Nonempty (p ↪ n) := Function.Embedding.nonempty_of_card_le <| by
    simpa [hL, rank_one] using (rank_mul_le_right L X).trans (rank_le_card_height X)
  obtain ⟨W, hT, h0⟩ := hR.exists_blockTriangular_and_eq_zero_off_range X e wt
  set W' := GeneralLinearGroup.map R.subtype W
  -- `W X = Eₚ T` with `Eₚ` the standard frame on the coordinates `e` and `T = (W X)|ₑ`.
  set T := ((W' : Matrix n n A) * X).submatrix e id
  set Ep : Matrix n p R := Matrix.of fun i k ↦ if i = e k then 1 else 0
  have hY : (W' : Matrix n n A) * X = Ep.map Subtype.val * T := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      have hk : (Ep.map Subtype.val * T) (e k) j = T k j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl ↦ by
          simp [Ep, e.injective.ne hl.symm]) (by simp)]
        simp [Ep]
      rw [hk]
      rfl
    · rw [h0 i hi j, Matrix.mul_apply, Finset.sum_eq_zero fun k _ ↦ ?_]
      have hik : i ≠ e k := fun h ↦ hi ⟨k, h.symm⟩
      simp [Ep, hik]
  have hTL : (L * ((W'⁻¹ : GL n A) : Matrix n n A) * Ep.map Subtype.val) * T = 1 := by
    rw [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc, Matrix.mul_assoc L, Units.inv_mul,
      Matrix.mul_one, hL]
  let Tu : GL p A := ⟨T, _, mul_eq_one_comm.mp hTL, hTL⟩
  refine ⟨Tu⁻¹, inv_mem (TauCeti.mem_blockTriangularGroup_iff.mpr hT),
    ((W⁻¹ : GL n R) : Matrix n n R) * Ep, Epᵀ * (W : Matrix n n R), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.val, Units.mul_inv, Matrix.one_mul]
    refine Matrix.ext fun i j ↦ ?_
    simp [Ep, Matrix.mul_apply, Matrix.one_apply, Function.swap, e.injective.eq_iff, eq_comm]
  · have hX : X = ((W'⁻¹ : GL n A) : Matrix n n A) * (Ep.map Subtype.val * T) := by
      rw [← hY, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hX, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [show T = (Tu : Matrix p p A) from rfl, Units.mul_inv, Matrix.mul_one]
    exact (Matrix.map_mul (f := R.subtype)).symm

end Subring
