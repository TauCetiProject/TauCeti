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
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Order.Preorder.Finite

/-!
# Primitive frames over a valuation pair

Let `R ⊆ A` be a valuation pair (`Subring.IsValuationPair R`), for instance the integral finite
adeles inside the finite adeles of a Dedekind domain
(`IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`). An `n × p` matrix `X` over
`A` with a left inverse over `A` becomes *primitive*, the image of a matrix over `R` with a left
inverse over `R`, after right multiplication by an element of `GL_p(A)`, and this element can be
chosen block upper triangular for any ranking of the columns by a preorder. As a consequence, the
vectors `v` with `X v` integral that vanish above the rank of an index `i` have as `i`-th
coordinates the multiples of one unit of `A`.

## Main results

* `Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`: for a ranking `wt` of the columns
  by a preorder, some `b ∈ GL_p(A)` block upper triangular for `wt` makes `X b` primitive.
* `Subring.IsValuationPair.exists_mul_fromBlocks_eq_map`: the case of two blocks of columns, with
  invertible diagonal blocks.
* `Subring.forall_mulVec_mem_iff_exists_eq_mulVec`: for `X b` primitive, the columns of `b` are an
  `R`-basis of the vectors `y` with `X y` over `R`.
* `Subring.exists_forall_mem_conjTranspose_mulVec_eq`: for a star-closed `R` and `X b` primitive,
  a vector `a` with `b* a` over `R` is `X* l` for a vector `l` over `R`.
* `Subring.IsValuationPair.exists_unit_forall_exists_mulVec_mem_iff`: the `i`-th coordinates of
  the vectors `v` with `X v` integral that vanish above the rank of `i` form `c R` for a unit `c`.

## Method

Refine `wt` to a ranking `r : p → ℕ` that strictly increases along `wt`
(`TauCeti.exists_injective_nat_lt_of_apply_lt`). Triangular row reduction over the valuation pair
(`Subring.IsValuationPair.exists_blockTriangular_and_eq_zero_off_range`) gives `W ∈ GL_n(R)` with
`W X = E T`, where `E` is the standard frame on the image of an embedding `p ↪ n` and `T` is
block triangular for `r`. The left inverse of `X` makes `T` invertible, and `b = T⁻¹`,
`Y = W⁻¹ E` and `M = Eᵀ W` work. Inverting needs the linear order on `ℕ`
(`Matrix.blockTriangular_inv_of_blockTriangular`), and triangularity for `r` implies it for `wt`.
For the leading coordinates of the `i`-th index, `wt` is first replaced by the ranking with three
values, the indices of rank larger than `wt i` on top, `i` alone in the middle and the others
below; then the `i`-th row of `b⁻¹` meets a vector vanishing above `wt i` only at `i`.

## Provenance

`New.IsValuationPair.exists_isPrimitiveMatrix_mul` in
`src/Lib/General/LinearAlgebra/HermiteForm.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), with the same statement and proof plan.

`Subring.IsValuationPair.exists_mul_fromBlocks_eq_map` and
`Subring.forall_mulVec_mem_iff_exists_eq_mulVec` are adapted from
`New.exists_isPrimitiveMatrix_mul_fromBlocks` and `New.exists_preimageLattice_eq_colLattice`,
respectively, in `src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).

`Subring.IsValuationPair.exists_unit_forall_exists_mulVec_mem_iff` is adapted from
`New.Floors.IntegralPlace.exists_unit_leadingCoord_iff_mem_integers` in
`src/New/Spanning/Frames/BesselVector.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There it is
stated for the ring of integers of a finite place and an index alone in its rank, and proved
through the column lattice of a Hermite form; here it holds for any valuation pair and any index,
and the triangular change of basis is used directly.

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

/-- **Primitive frames for two blocks of columns.** Let `R ⊆ A` be a valuation pair and `X` a
matrix over `A`, with columns indexed by `σ ⊕ τ` and a left inverse over `A`. Then `X b` is
primitive for a block upper triangular `b` with invertible diagonal blocks `a` and `e`. -/
theorem IsValuationPair.exists_mul_fromBlocks_eq_map {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (hR : R.IsValuationPair) {X : Matrix n (σ ⊕ τ) A}
    {L : Matrix (σ ⊕ τ) n A} (hL : L * X = 1) :
    ∃ (a : GL σ A) (e : GL τ A) (z : Matrix σ τ A) (Y : Matrix n (σ ⊕ τ) R)
      (M : Matrix (σ ⊕ τ) n R), M * Y = 1 ∧
        X * fromBlocks (a : Matrix σ σ A) z 0 (e : Matrix τ τ A) = Y.map Subtype.val := by
  obtain ⟨b, hb, Y, M, hMY, hXb⟩ :=
    hR.exists_blockTriangular_mul_eq_map (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) : σ ⊕ τ → ℕ) hL
  -- The lower left block of `b` vanishes, so its diagonal blocks are invertible.
  set B := (b : Matrix (σ ⊕ τ) (σ ⊕ τ) A)
  have h₂₁ : B.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ hb (by simp)
  have h_blocks : fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂ = B := by
    rw [← h₂₁, fromBlocks_toBlocks]
  have hB : IsUnit (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂) := by
    rw [h_blocks]
    exact b.isUnit
  obtain ⟨h₁, h₂⟩ := isUnit_fromBlocks_zero₂₁.mp hB
  refine ⟨h₁.unit, h₂.unit, B.toBlocks₁₂, Y, M, hMY, ?_⟩
  rw [IsUnit.unit_spec, IsUnit.unit_spec, h_blocks]
  exact hXb

/-- **The vectors that a primitive frame maps into `R`.** Let `X b` be the image `Y` of a matrix
over `R` with a left inverse `M` over `R`, for a square matrix `b` over `A`. Then `X y` has
entries in `R` exactly when `y = b z` for a vector `z` with entries in `R`: the columns of `b` are
an `R`-basis of `{y | X y ∈ R^n}`. -/
theorem forall_mulVec_mem_iff_exists_eq_mulVec {X : Matrix n p A} {b : Matrix p p A}
    {Y : Matrix n p R} {M : Matrix p n R} (hMY : M * Y = 1) (hXb : X * b = Y.map Subtype.val)
    (y : p → A) : (∀ i, (X *ᵥ y) i ∈ R) ↔ ∃ z : p → A, (∀ k, z k ∈ R) ∧ y = b *ᵥ z := by
  have hMX : M.map Subtype.val * X * b = 1 := by
    rw [Matrix.mul_assoc, hXb, ← map_val_mul, hMY, Matrix.map_one _ rfl rfl]
  constructor
  · -- `z = b⁻¹ y = M X y`.
    intro hy
    refine ⟨M.map Subtype.val *ᵥ (X *ᵥ y), mulVec_apply_mem (fun k j ↦ (M k j).property) hy, ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm.1 hMX, one_mulVec]
  · rintro ⟨z, hz, rfl⟩ i
    rw [mulVec_mulVec, hXb]
    exact mulVec_apply_mem (fun k j ↦ (Y k j).property) hz i

/-- **Coordinates along a primitive frame.** Let `R ⊆ A` be closed under `star`, and let
`X b = Y` for a square matrix `b` over `A` and a matrix `Y` over `R` with a left inverse `M` over
`R`. If `b* a` has entries in `R`, then `a = X* l` for a vector `l` with entries in `R`. -/
theorem exists_forall_mem_conjTranspose_mulVec_eq [StarRing A] (hR : ∀ x ∈ R, star x ∈ R)
    {X : Matrix n p A} {b : Matrix p p A} {Y : Matrix n p R} {M : Matrix p n R} (hMY : M * Y = 1)
    (hXb : X * b = Y.map Subtype.val) {a : p → A} (ha : ∀ i, (bᴴ *ᵥ a) i ∈ R) :
    ∃ l : n → A, (∀ i, l i ∈ R) ∧ Xᴴ *ᵥ l = a := by
  refine ⟨(M.map Subtype.val)ᴴ *ᵥ (bᴴ *ᵥ a), fun k ↦ ?_, ?_⟩
  · simp only [mulVec, dotProduct, conjTranspose_apply, map_apply]
    exact sum_mem fun j _ ↦ mul_mem (hR _ (M j k).property) (ha j)
  -- `M X b = M Y = 1`, so `X* M*` inverts `b*`.
  have hmap : (M * Y).map Subtype.val = M.map Subtype.val * Y.map Subtype.val :=
    Matrix.map_mul (f := R.subtype)
  have hMX : M.map Subtype.val * X * b = 1 := by
    rw [Matrix.mul_assoc, hXb, ← hmap, hMY, Matrix.map_one _ rfl rfl]
  have h1 : bᴴ * (Xᴴ * (M.map Subtype.val)ᴴ) = 1 := by
    simpa [Matrix.mul_assoc, conjTranspose_mul] using congrArg conjTranspose hMX
  rw [mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 h1, one_mulVec]

/-- **Leading coordinates of a lattice over a valuation pair.** Let `R ⊆ A` be a valuation pair,
`X` an `n × p` matrix over `A` with a left inverse, `wt` a ranking of `p` and `i ∈ p`. The vectors
`v` with `X v` integral that vanish at every index of rank larger than `wt i` have as their `i`-th
coordinates exactly the multiples `c R` of some unit `c` of `A`. -/
theorem IsValuationPair.exists_unit_forall_exists_mulVec_mem_iff
    (hR : R.IsValuationPair) {X : Matrix n p A} {L : Matrix p n A} (hL : L * X = 1)
    (wt : p → α) (i : p) :
    ∃ c : Aˣ, ∀ t : A,
      (∃ v : p → A, (∀ k, (X *ᵥ v) k ∈ R) ∧ (∀ l, wt i < wt l → v l = 0) ∧ v i = t) ↔
        ↑c⁻¹ * t ∈ R := by
  classical
  -- Rank `i` alone in the middle, the indices of larger rank above it and the others below.
  let r : p → ℕ := fun l ↦ if l = i then 1 else if wt i < wt l then 2 else 0
  have hr (l : p) : r i < r l ↔ wt i < wt l := by
    by_cases hl : l = i
    · simp [hl]
    · by_cases h : wt i < wt l <;> simp [r, hl, h]
  have hi (l : p) (hl : r l = r i) : l = i := by
    by_contra h
    by_cases h' : wt i < wt l <;> simp [r, h, h'] at hl
  obtain ⟨b, hb, Y, M, hMY, hXb⟩ := hR.exists_blockTriangular_mul_eq_map r hL
  have hb' : ((b⁻¹ : GL p A) : Matrix p p A).BlockTriangular r :=
    TauCeti.mem_blockTriangularGroup_iff.mp
      (inv_mem (TauCeti.mem_blockTriangularGroup_iff.mpr hb))
  -- Row `i` of a block triangular matrix meets a vector vanishing above `wt i` only at `i`.
  have h_row {B : Matrix p p A} (hB : B.BlockTriangular r) {v : p → A}
      (hv : ∀ l, wt i < wt l → v l = 0) : (B *ᵥ v) i = B i i * v i := by
    let : LE p := ⟨fun j k ↦ r k ≤ r j⟩
    exact Matrix.mulVec_apply_of_minimal (U := {l | r l ≤ r i}) (fun _ _ h ↦ hB (not_le.1 h))
      (fun l hl ↦ hv l ((hr l).1 (not_le.1 hl))) fun l hl hli ↦ hi l (le_antisymm hl hli)
  have h_unit : ((b⁻¹ : GL p A) : Matrix p p A) i i * (b : Matrix p p A) i i = 1 := by
    rw [← h_row hb' (v := fun l ↦ (b : Matrix p p A) l i) fun l hl ↦ hb ((hr l).2 hl)]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun (Units.inv_mul b) i) i
  let c : Aˣ := (Units.mkOfMulEqOne _ _ h_unit)⁻¹
  refine ⟨c, fun t ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · rintro ⟨v, hv_int, hv_zero, rfl⟩
    -- `X b = Y` is primitive, so `b⁻¹ v = M (X v)` is integral; its `i`-th entry is `c⁻¹ v i`.
    have hXv : X *ᵥ v = Y.map Subtype.val *ᵥ (((b⁻¹ : GL p A) : Matrix p p A) *ᵥ v) := by
      rw [← hXb, mulVec_mulVec, Matrix.coe_units_inv, Matrix.mul_inv_cancel_right_of_invertible]
    have hw : ((b⁻¹ : GL p A) : Matrix p p A) *ᵥ v = M.map Subtype.val *ᵥ (X *ᵥ v) := by
      rw [hXv]
      exact (Matrix.map_mulVec_map_mulVec_of_mul_eq_one R.subtype hMY _).symm
    have hw_i : (((b⁻¹ : GL p A) : Matrix p p A) *ᵥ v) i ∈ R := by
      rw [hw]
      exact Matrix.mulVec_apply_mem (fun j k ↦ (M j k).prop) hv_int i
    rwa [h_row hb' hv_zero] at hw_i
  · -- The vector `b (c⁻¹ t) e_i`; its `i`-th entry is `b i i (c⁻¹ t) = c (c⁻¹ t)`.
    refine ⟨(b : Matrix p p A) *ᵥ Pi.single i (↑c⁻¹ * t), fun k ↦ ?_, fun l hl ↦ ?_, ?_⟩
    · rw [mulVec_mulVec, hXb, mulVec_single]
      exact R.mul_mem (Y k i).prop ht
    · simp [mulVec_single, hb ((hr l).2 hl)]
    · rw [mulVec_single]
      exact c.mul_inv_cancel_left t

end Subring
