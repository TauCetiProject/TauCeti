/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Complementary
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Complementary blocks of invertible matrices

The first columns of an invertible matrix and the last rows of its inverse give
complementary column and row frames. These lemmas describe how the frames change
under left multiplication and under independent changes of basis in the two blocks.
The two first-block inverse identities follow `New.invFirstRows_mul_firstCols` in
[`grh-lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean#L94-L99).
The comparison of two completions follows `New.Exchange.exists_firstCols_eq_mul_of_invLastRows_eq`
in `grh-lean`, `grh/src/New/Determinant/Chain/SquareLaw.lean` at revision `72fead1`. The left
inverses of the frames read in a second splitting follow
`New.Exchange.hasLeftInv_toCols_of_hasLeftInv_toRows` in
`src/New/Determinant/Chain/SquareLaw.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6`, which descends from `grh-lean`.

## Main results

* `Matrix.GeneralLinearGroup.exists_mul_toCols₂_eq_one_of_exists_mul_toRows₁_eq_one`,
  `Matrix.GeneralLinearGroup.exists_mul_toCols₁_eq_one_of_exists_mul_toRows₂_eq_one`: read in a
  second splitting `N ⊕ n` of the index set, if one block of rows of the first columns of an
  invertible matrix has a left inverse, then the other block of columns of the last rows of its
  inverse has one.

* `Matrix.GeneralLinearGroup.existsUnique_toCols₁_eq_mul_of_toRows₂_inv_eq`: two invertible
  matrices whose inverses have the same last rows have first columns differing by a unique
  invertible change of basis.
* `Matrix.GeneralLinearGroup.toBlocks₂₁_inv_eq_zero_iff`: an invertible two-block matrix has zero
  lower-left block exactly when its inverse does.
* `Matrix.GeneralLinearGroup.toCols₁_toRows₂_inv_eq_neg_mul_iff`: the first columns `[u; v]` of
  `g` satisfy `v = X * u` exactly when the last rows `[w | z]` of `g⁻¹` satisfy `w = -(z * X)`,
  so the column frame lies on the graph of `X` exactly when the row frame lies on the
  complementary graph.

## Provenance

The two graph lemmas are adapted from Tau Ceti PR #49185 by sqrt-of-2.
-/

public section

open Matrix
open scoped MatrixGroups
open TauCeti (fromBlocksGL coe_fromBlocksGL)

namespace Matrix.GeneralLinearGroup

section Semiring

variable {R a b : Type*} [Semiring R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The first rows of the inverse are a left inverse of the original first columns. -/
@[simp↓] theorem toRows₁_coe_inv_mul_toCols₁ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₁ * k.val.toCols₁ = 1 := by
  have hr : k⁻¹.val.toRows₁ = k⁻¹.val.submatrix Sum.inl id := by
    ext i j
    simp only [toRows₁_apply, submatrix_apply, id_eq]
  have hc : k.val.toCols₁ = k.val.submatrix id Sum.inl := by
    ext i j
    simp only [toCols₁_apply, submatrix_apply, id_eq]
  rw [hr, hc]
  exact Matrix.submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul k)

/-- Left multiplication transforms the inverse's last rows by right multiplication by the
inverse of the left factor. -/
theorem toRows₂_coe_mul_inv_rev (g k : GL (b ⊕ a) R) :
    (↑(g * k)⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ = k⁻¹.val.toRows₂ * g⁻¹.val := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  rw [Matrix.toRows₂_mul]

/-- The last rows of the inverse, multiplied by the original matrix, are the last rows of the
identity. -/
theorem toRows₂_coe_inv_mul_self (g : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ * g.val = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  simpa only [inv_inv, inv_mul_cancel, inv_one, Units.val_one] using
    (toRows₂_coe_mul_inv_rev g⁻¹ g).symm

/-- The last rows of `k⁻¹` annihilate the first columns of `k`. -/
@[simp]
theorem toRows₂_inv_mul_toCols₁ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  rw [← toCols₁_mul, k.toRows₂_coe_inv_mul_self]
  -- Selecting the first columns of the last rows gives the lower-left block.
  exact toBlocks₂₁_one

/-- Two matrices have the same last rows of their inverses exactly when their relative
matrix has the last rows of the identity. -/
theorem toRows₂_coe_inv_eq_iff (g k : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂ ↔
      (g⁻¹ * k).val.toRows₂ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  have h := toRows₂_coe_mul_inv_rev k⁻¹ g
  simp only [_root_.mul_inv_rev, inv_inv] at h
  rw [h, ← toRows₂_coe_inv_mul_self k]
  exact ⟨fun h ↦ congrArg (· * k.val) h, fun h ↦ by
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using
      congrArg (· * k⁻¹.val) h⟩

end Semiring

section Ring

variable {R a b : Type*} [Ring R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A block-diagonal change of basis acts on the first columns by its first block. -/
@[simp↓] -- Apply before simp expands the underlying product of units.
theorem toCols₁_coe_mul_fromBlocksGL (g : GL (b ⊕ a) R) (h : GL b R) (k : GL a R) :
    (g * fromBlocksGL (h, k)).val.toCols₁ = g.val.toCols₁ * h.val := by
  rw [Units.val_mul, coe_fromBlocksGL, ← fromCols_toCols g.val, fromCols_mul_fromBlocks]
  simp

/-- A block-diagonal change of basis acts on the inverse's last rows by the inverse
of its second block. -/
@[simp↓] -- Apply before simp expands the underlying inverse product.
theorem toRows₂_coe_mul_fromBlocksGL_inv (g : GL (b ⊕ a) R) (h : GL b R) (k : GL a R) :
    (↑(g * fromBlocksGL (h, k))⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      k⁻¹.val * g⁻¹.val.toRows₂ := by
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    ← fromRows_toRows g⁻¹.val, fromBlocks_mul_fromRows]
  simp

variable {N n : Type*}

/-- Let `k` be invertible. If the first columns of `k` have a left inverse `s` whose columns
indexed by an injection `f` vanish, then the columns indexed by `f` of the last rows of `k⁻¹` have a
left inverse. -/
theorem exists_mul_submatrix_toRows₂_inv_eq_one (k : GL (b ⊕ a) R) {s : Matrix b (b ⊕ a) R}
    (hs : s * k.val.toCols₁ = 1) {ι : Type*} [DecidableEq ι] {f : ι → b ⊕ a}
    (hf : Function.Injective f) (h_zero : s.submatrix id f = 0) :
    ∃ L : Matrix ι a R, L * k⁻¹.val.toRows₂.submatrix id f = 1 := by
  -- The square matrix `M` with the rows of `s` and of the last rows of `k⁻¹` is `U * k⁻¹` with `U`
  -- block upper unitriangular, so `k * V`, with `V` the inverse of `U`, is a left inverse of `M`;
  -- in this identity read at the columns `f` the rows `s` contribute nothing.
  let M : Matrix (b ⊕ a) (b ⊕ a) R := fromRows s k⁻¹.val.toRows₂
  let X : Matrix b a R := s * k.val.toCols₂
  have h_mul : M * k.val = fromBlocks 1 X 0 1 := by
    rw [fromRows_mul, ← fromRows_fromCols_eq_fromBlocks, toRows₂_coe_inv_mul_self,
      ← fromCols_toCols k.val, mul_fromCols, hs]
    congr 1
    ext i (j | j) <;> simp [Matrix.one_apply, toRows₂]
  have h_inv : (k.val * fromBlocks 1 (-X) 0 1) * M = 1 := by
    have h_M : M = fromBlocks 1 X 0 1 * k⁻¹.val := by
      rw [← h_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one]
    rw [h_M, Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks 1 (-X) 0 1), fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    rw [add_neg_cancel, fromBlocks_one, Matrix.one_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  refine ⟨(k.val * fromBlocks 1 (-X) 0 1).submatrix f Sum.inr, Matrix.ext fun i j ↦ ?_⟩
  have h_entry (t : b) : s t (f j) = 0 := congrFun (congrFun h_zero t) j
  simpa [M, Matrix.mul_apply, Fintype.sum_sum_type, h_entry, Matrix.one_apply, hf.eq_iff] using
    congrFun (congrFun h_inv (f i)) (f j)

/-- Let `k` be invertible and `e : b ⊕ a ≃ N ⊕ n`. If the rows `N` of the first columns of `k`,
read in the splitting `N ⊕ n`, have a left inverse, so have the columns `n` of the last rows of
`k⁻¹`. -/
theorem exists_mul_toCols₂_eq_one_of_exists_mul_toRows₁_eq_one [Fintype N] [Finite n]
    [DecidableEq n] (k : GL (b ⊕ a) R) (e : b ⊕ a ≃ N ⊕ n)
    (h : ∃ L : Matrix b N R, L * (k.val.toCols₁.submatrix e.symm id).toRows₁ = 1) :
    ∃ L : Matrix n a R, L * (k⁻¹.val.toRows₂.submatrix id e.symm).toCols₂ = 1 := by
  have := Fintype.ofFinite n
  obtain ⟨L, hL⟩ := h
  -- Read in the splitting `b ⊕ a`, the matrix `fromCols L 0` is a left inverse of the first columns
  -- of `k`.
  have h_cols : k.val.toCols₁ = (k.val.toCols₁.submatrix e.symm id).submatrix e id := by
    rw [submatrix_submatrix, e.symm_comp_self, Function.id_comp, submatrix_id_id]
  have hs : (fromCols L (0 : Matrix b n R)).submatrix id e * k.val.toCols₁ =
      1 := by
    rw [h_cols, submatrix_mul_equiv, submatrix_id_id,
      ← fromRows_toRows (k.val.toCols₁.submatrix e.symm id), fromCols_mul_fromRows,
      Matrix.zero_mul, add_zero, hL]
  -- The columns `Sum.inr` of a matrix are its columns `toCols₂`.
  have h_zero : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr = 0 := by
    have h : (fromCols L (0 : Matrix b n R)).submatrix id Sum.inr =
        (fromCols L (0 : Matrix b n R)).toCols₂ :=
      Matrix.ext fun i j ↦ by rw [toCols₂_apply, submatrix_apply, id]
    rw [h, toCols₂_fromCols]
  obtain ⟨L', hL'⟩ := exists_mul_submatrix_toRows₂_inv_eq_one k hs
    (e.symm.injective.comp Sum.inr_injective) (by
      rw [submatrix_submatrix, Function.comp_id, ← Function.comp_assoc, e.self_comp_symm,
        Function.id_comp, h_zero])
  refine ⟨L', ?_⟩
  have h_last : (k⁻¹.val.toRows₂.submatrix id e.symm).toCols₂ =
      k⁻¹.val.toRows₂.submatrix id (e.symm ∘ Sum.inr) :=
    Matrix.ext fun i j ↦ by
      rw [toCols₂_apply, submatrix_apply, submatrix_apply, id, Function.comp_apply]
  rw [h_last]
  exact hL'

/-- Let `k` be invertible and `e : b ⊕ a ≃ N ⊕ n`. If the rows `n` of the first columns of `k`,
read in the splitting `N ⊕ n`, have a left inverse, so have the columns `N` of the last rows of
`k⁻¹`. -/
theorem exists_mul_toCols₁_eq_one_of_exists_mul_toRows₂_eq_one [Finite N] [Fintype n]
    [DecidableEq N] (k : GL (b ⊕ a) R) (e : b ⊕ a ≃ N ⊕ n)
    (h : ∃ L : Matrix b n R, L * (k.val.toCols₁.submatrix e.symm id).toRows₂ = 1) :
    ∃ L : Matrix N a R, L * (k⁻¹.val.toRows₂.submatrix id e.symm).toCols₁ = 1 := by
  have := Fintype.ofFinite N
  obtain ⟨L, hL⟩ := h
  -- Read in the splitting `b ⊕ a`, the matrix `fromCols 0 L` is a left inverse of the first columns
  -- of `k`.
  have h_cols : k.val.toCols₁ = (k.val.toCols₁.submatrix e.symm id).submatrix e id := by
    rw [submatrix_submatrix, e.symm_comp_self, Function.id_comp, submatrix_id_id]
  have hs : (fromCols (0 : Matrix b N R) L).submatrix id e * k.val.toCols₁ =
      1 := by
    rw [h_cols, submatrix_mul_equiv, submatrix_id_id,
      ← fromRows_toRows (k.val.toCols₁.submatrix e.symm id), fromCols_mul_fromRows,
      Matrix.zero_mul, zero_add, hL]
  -- The columns `Sum.inl` of a matrix are its columns `toCols₁`.
  have h_zero : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl = 0 := by
    have h : (fromCols (0 : Matrix b N R) L).submatrix id Sum.inl =
        (fromCols (0 : Matrix b N R) L).toCols₁ :=
      Matrix.ext fun i j ↦ by rw [toCols₁_apply, submatrix_apply, id]
    rw [h, toCols₁_fromCols]
  obtain ⟨L', hL'⟩ := exists_mul_submatrix_toRows₂_inv_eq_one k hs
    (e.symm.injective.comp Sum.inl_injective) (by
      rw [submatrix_submatrix, Function.comp_id, ← Function.comp_assoc, e.self_comp_symm,
        Function.id_comp, h_zero])
  refine ⟨L', ?_⟩
  have h_last : (k⁻¹.val.toRows₂.submatrix id e.symm).toCols₁ =
      k⁻¹.val.toRows₂.submatrix id (e.symm ∘ Sum.inl) :=
    Matrix.ext fun i j ↦ by
      rw [toCols₁_apply, submatrix_apply, submatrix_apply, id, Function.comp_apply]
  rw [h_last]
  exact hL'

end Ring

section StablyFinite

variable {R a b : Type*} [Semiring R] [IsStablyFiniteRing R]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The column frames and the complementary inverse row frames of two invertible matrices
are related by independent changes of basis exactly when the cross pairing vanishes. -/
theorem exists_toCols₁_eq_mul_and_toRows₂_inv_eq_mul_iff (g k : GL (b ⊕ a) R) :
    (∃ (u : GL b R) (v : GL a R),
      g.val.toCols₁ = k.val.toCols₁ * u.val ∧ g⁻¹.val.toRows₂ = v.val * k⁻¹.val.toRows₂) ↔
    g⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, v, -, hv⟩
    rw [hv, Matrix.mul_assoc, k.toRows₂_inv_mul_toCols₁, Matrix.mul_zero]
  let t := g⁻¹ * k
  have h₂₁ : t.val.toBlocks₂₁ = 0 := by
    rw [Units.val_mul]
    calc
      -- The lower-left block selects `Sum.inr` rows and `Sum.inl` columns.
      _ = g⁻¹.val.toRows₂ * k.val.toCols₁ :=
        (Matrix.submatrix_mul_equiv _ _ Sum.inr (Equiv.refl _) Sum.inl).symm
      _ = 0 := h
  have ht : t.val = fromBlocks t.val.toBlocks₁₁ t.val.toBlocks₁₂ 0 t.val.toBlocks₂₂ := by
    rw [← h₂₁, fromBlocks_toBlocks]
  -- The diagonal blocks have one-sided inverses from the corresponding blocks of `t⁻¹`.
  have hleft := congrArg toBlocks₁₁ (Units.inv_mul t)
  rw [toBlocks₁₁_mul, h₂₁, Matrix.mul_zero, add_zero, toBlocks₁₁_one] at hleft
  have hright := congrArg toBlocks₂₂ (Units.mul_inv t)
  rw [toBlocks₂₂_mul, h₂₁, Matrix.zero_mul, zero_add, toBlocks₂₂_one] at hright
  have hu := IsUnit.of_mul_eq_one_right _ hleft
  have hv := IsUnit.of_mul_eq_one _ hright
  have hcol : k.val.toCols₁ = g.val.toCols₁ * hu.unit.val := by
    rw [hu.unit_spec, ← mul_inv_cancel_left g k, Units.val_mul]
    nth_rw 1 [ht]
    rw [← fromCols_toCols g.val, fromCols_mul_fromBlocks]
    simp
  refine ⟨hu.unit⁻¹, hv.unit, ?_, ?_⟩
  · rw [hcol, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have htk : g⁻¹ = t * k⁻¹ := (mul_inv_cancel_right _ _).symm
    rw [hv.unit_spec, htk, Units.val_mul]
    nth_rw 1 [ht]
    rw [← fromRows_toRows k⁻¹.val, fromBlocks_mul_fromRows]
    simp

end StablyFinite

section CommRing

variable {R a b : Type*} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- If two invertible matrices have the same last rows in their inverses, their first
columns differ by a unique invertible change of basis, which accounts for the change in
determinant. -/
theorem existsUnique_toCols₁_eq_mul_of_toRows₂_inv_eq (g k : GL (b ⊕ a) R)
    (h : g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂) :
    ∃! u : GL b R, k.val.toCols₁ = g.val.toCols₁ * u.val ∧ k.val.det = g.val.det * u.val.det := by
  obtain ⟨u, -, hcol, -⟩ :=
    (k.exists_toCols₁_eq_mul_and_toRows₂_inv_eq_mul_iff g).mpr
      (by rw [← h, g.toRows₂_inv_mul_toCols₁])
  refine ⟨u, ⟨hcol, ?_⟩, fun v hv ↦ Units.ext ?_⟩
  · have hrow : k⁻¹.val.toRows₂ = (1 : Matrix a a R) * g⁻¹.val.toRows₂ := by
      simpa only [Matrix.one_mul] using h.symm
    simpa only [det_one, one_mul] using
      k.det_mul_det_eq_det_mul_det_of_toCols₁_eq_mul_of_toRows₂_inv_eq_mul g u.val 1 hcol hrow
  · exact Matrix.mul_right_injective_of_inv _ _ g.toRows₁_coe_inv_mul_toCols₁ (hv.1.symm.trans hcol)

/-- An invertible block matrix is block upper triangular exactly when its inverse is. -/
@[simp]
theorem toBlocks₂₁_inv_eq_zero_iff (g : GL (b ⊕ a) R) :
    ((g : Matrix (b ⊕ a) (b ⊕ a) R)⁻¹).toBlocks₂₁ = 0 ↔
      (g : Matrix (b ⊕ a) (b ⊕ a) R).toBlocks₂₁ = 0 :=
  ⟨fun h ↦ by simpa using toBlocks₂₁_inv_eq_zero h, toBlocks₂₁_inv_eq_zero⟩

/-- The first columns `[u; v]` of `g` satisfy `v = X * u` exactly when the last rows `[w | z]`
of `g⁻¹` satisfy `w = -(z * X)`. -/
theorem toCols₁_toRows₂_inv_eq_neg_mul_iff (g : GL (b ⊕ a) R) (X : Matrix a b R) :
    (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂.toCols₁ =
        -((↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂.toCols₂ * X) ↔
      (g : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁.toRows₂ =
        X * (g : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁.toRows₁ := by
  have h := toBlocks₂₁_inv_eq_zero_iff (lowerBlockGL (-X) * g)
  rw [← coe_units_inv, _root_.mul_inv_rev, lowerBlockGL_inv, neg_neg] at h
  simpa [toBlocks₂₁_mul, add_eq_zero_iff_eq_neg, neg_add_eq_sub, sub_eq_zero] using h

end CommRing

end Matrix.GeneralLinearGroup

/-- For a matrix with unit determinant, the first rows of its inverse are a left inverse
of its first columns. -/
@[simp↓] theorem Matrix.toRows₁_inv_mul_toCols₁ {R a b : Type*} [CommRing R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix (b ⊕ a) (b ⊕ a) R) (hM : IsUnit M.det) :
    M⁻¹.toRows₁ * M.toCols₁ = 1 := by
  obtain ⟨k, rfl⟩ := M.isUnit_iff_isUnit_det.mpr hM
  rw [← Matrix.coe_units_inv, GeneralLinearGroup.toRows₁_coe_inv_mul_toCols₁]
