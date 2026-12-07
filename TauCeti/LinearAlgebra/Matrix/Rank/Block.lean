/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Rank of block triangular matrices over a domain

Over a commutative domain, the column space of the block diagonal matrix `[[A, 0], [0, D]]`
corresponds to the product of the column spaces of `A` and `D`, so its rank is
`rank A + rank D`. If `L A = C`, a row operation takes the columns of `[[A, 0], [0, D]]` to the
columns of `[[A, 0], [C, D]]` and keeps the rank. For the ranks in `ℕ∞`, the block diagonal
formula needs no finite index type, and the triangular formula needs only a finite row index `m`
of `A` (for the product `L A`). For the ranks in `ℕ`, also the column index `q` of `D` is finite.
A permutation of the column blocks gives the off-diagonal formula
`rank [[0, B], [C, 0]] = rank B + rank C`.

## Main statements

* `Matrix.eRank_fromBlocks_zero₁₂_zero₂₁`: `eRank [[A, 0], [0, D]] = eRank A + eRank D`.
* `Matrix.rank_fromBlocks_zero₁₂_zero₂₁`: `rank [[A, 0], [0, D]] = rank A + rank D` for finite
  column index types.
* `Matrix.rank_fromBlocks_zero₁₁_zero₂₂`: `rank [[0, B], [C, 0]] = rank B + rank C` for finite
  column index types.
* `Matrix.eRank_fromBlocks_zero₁₂_of_mul_eq`: `eRank [[A, 0], [C, D]] = eRank A + eRank D`
  when `L A = C`.
* `Matrix.rank_fromBlocks_zero₁₂_of_mul_eq`: `rank [[A, 0], [C, D]] = rank A + rank D` when
  `L A = C`.
-/

public section

open Module Submodule Set

namespace Matrix

variable {m n p q R : Type*} [CommRing R]

/-- Over a commutative domain, the rank in `ℕ∞` of the block diagonal matrix `[[A, 0], [0, D]]` is
`eRank A + eRank D`, for index types of any size. -/
theorem eRank_fromBlocks_zero₁₂_zero₂₁ [IsDomain R] (A : Matrix m p R) (D : Matrix n q R) :
    (fromBlocks A 0 0 D).eRank = A.eRank + D.eRank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n R R
  -- In the coordinates `(m → R) × (n → R)`, a column of `[[A, 0], [0, D]]` is `(a, 0)` or `(0, d)`.
  have hcol : (span R (range (fromBlocks A 0 0 D).col)).map e.toLinearMap =
      (span R (range A.col)).map (LinearMap.inl R (m → R) (n → R)) ⊔
        (span R (range D.col)).map (LinearMap.inr R (m → R) (n → R)) := by
    rw [map_span, map_span, map_span, ← span_union, ← range_comp, ← range_comp, ← range_comp,
      ← Sum.elim_range]
    congr 2
    ext (j | j) i <;> simp [e]
  have h := rank_sup_add_rank_inf_eq ((span R (range A.col)).map (LinearMap.inl R (m → R) (n → R)))
    ((span R (range D.col)).map (LinearMap.inr R (m → R) (n → R)))
  rw [(LinearMap.disjoint_inl_inr.mono LinearMap.map_le_range LinearMap.map_le_range).eq_bot,
    rank_bot, add_zero, ← hcol, LinearEquiv.rank_map_eq] at h
  have hA := congrArg Cardinal.toENat
    (equivMapOfInjective (LinearMap.inl R (m → R) (n → R)) LinearMap.inl_injective
      (span R (range A.col))).lift_rank_eq
  have hD := congrArg Cardinal.toENat
    (equivMapOfInjective (LinearMap.inr R (m → R) (n → R)) LinearMap.inr_injective
      (span R (range D.col))).lift_rank_eq
  simp only [Cardinal.toENat_lift] at hA hD
  -- `eRank` is `toENat` of `cRank`, the rank of the span of the columns (definition of `cRank`).
  simp only [← toENat_cRank, cRank]
  rw [h, map_add, hA, hD]

/-- A matrix with a finite column index type has finite rank in `ℕ∞`. -/
private theorem eRank_ne_top_of_finite_width [StrongRankCondition R] [Finite q] (D : Matrix n q R) :
    D.eRank ≠ ⊤ :=
  ((eRank_le_card_width D).trans_lt ENat.card_lt_top_of_finite).ne

/-- Over a commutative domain, the rank of the block diagonal matrix `[[A, 0], [0, D]]` is
`rank A + rank D` when the column index types `p` and `q` are finite. -/
theorem rank_fromBlocks_zero₁₂_zero₂₁ [IsDomain R] [Finite p] [Finite q] (A : Matrix m p R)
    (D : Matrix n q R) : (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  rw [← eRank_toNat_eq_rank, eRank_fromBlocks_zero₁₂_zero₂₁,
    ENat.toNat_add (eRank_ne_top_of_finite_width A) (eRank_ne_top_of_finite_width D),
    eRank_toNat_eq_rank, eRank_toNat_eq_rank]

/-- Over a commutative domain, the rank of the off-diagonal block matrix `[[0, B], [C, 0]]` is
`rank B + rank C` when the column index types `n` and `q` are finite. -/
@[simp]
theorem rank_fromBlocks_zero₁₁_zero₂₂ [IsDomain R] [Finite n] [Finite q] (B : Matrix m q R)
    (C : Matrix p n R) : (fromBlocks 0 B C 0).rank = B.rank + C.rank := by
  rw [← rank_submatrix (fromBlocks 0 B C 0) (Equiv.refl _) (Equiv.sumComm q n)]
  simpa only [Equiv.coe_refl, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_right,
    submatrix_id_id] using rank_fromBlocks_zero₁₂_zero₂₁ B C

/-- Over a commutative domain, if `L A = C`, then the rank in `ℕ∞` of `[[A, 0], [C, D]]` is
`eRank A + eRank D`. Only the row index `m` of `A` is finite. -/
theorem eRank_fromBlocks_zero₁₂_of_mul_eq [IsDomain R] [Fintype m] (A : Matrix m p R)
    {C : Matrix n p R} (D : Matrix n q R) {L : Matrix n m R} (hL : L * A = C) :
    (fromBlocks A 0 C D).eRank = A.eRank + D.eRank := by
  -- The row operation `(u, v) ↦ (u, v + L u)`.
  let e := (LinearEquiv.sumArrowLequivProdArrow m n R R).trans
    (((LinearEquiv.refl R (m → R)).skewProd (LinearEquiv.refl R (n → R)) L.mulVecLin).trans
      (LinearEquiv.sumArrowLequivProdArrow m n R R).symm)
  have hcol : (fromBlocks A 0 C D).col = e ∘ (fromBlocks A 0 0 D).col := by
    subst hL
    ext (j | j) (i | i) <;> simp [e, mulVec, dotProduct, Matrix.mul_apply]
  rw [← eRank_fromBlocks_zero₁₂_zero₂₁]
  -- `eRank` is `toENat` of `cRank`, the rank of the span of the columns (definition of `cRank`).
  simp only [← toENat_cRank, cRank]
  rw [hcol, range_comp, ← LinearEquiv.coe_toLinearMap, ← map_span, LinearEquiv.rank_map_eq]

/-- Over a commutative domain, if `L A = C`, that is the rows of `C` are combinations of the rows
of `A` with the coefficients `L`, then `[[A, 0], [C, D]]` has rank `rank A + rank D`. The row
index `m` of `A` and the column index `q` of `D` are finite; `n` and `p` need not be finite. -/
theorem rank_fromBlocks_zero₁₂_of_mul_eq [IsDomain R] [Fintype m] [Finite q] (A : Matrix m p R)
    {C : Matrix n p R} (D : Matrix n q R) {L : Matrix n m R} (hL : L * A = C) :
    (fromBlocks A 0 C D).rank = A.rank + D.rank := by
  have hA : A.eRank ≠ ⊤ :=
    ((eRank_le_card_height A).trans_lt ENat.card_lt_top_of_finite).ne
  rw [← eRank_toNat_eq_rank, eRank_fromBlocks_zero₁₂_of_mul_eq A D hL,
    ENat.toNat_add hA (eRank_ne_top_of_finite_width D), eRank_toNat_eq_rank, eRank_toNat_eq_rank]

end Matrix
