/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Rank.ERank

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

More generally, over a field, a sum of finitely many matrices with pairwise disjoint sets of
nonzero rows and pairwise disjoint sets of nonzero columns is block diagonal up to permutations of
the rows and of the columns. When the matrices have finitely many columns, the rank of the sum is
the sum of their ranks.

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
* `Matrix.rank_sum_of_pairwise_disjoint`: over a field, the rank of a sum of finitely many
  matrices with finitely many columns, pairwise disjoint nonzero rows and pairwise disjoint nonzero
  columns is the sum of their ranks.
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
  have hdisj : Disjoint (LinearMap.inl R (m → R) (n → R)).range
      (LinearMap.inr R (m → R) (n → R)).range := by
    rw [LinearMap.range_inl, LinearMap.range_inr]
    exact Submodule.disjoint_fst_snd _ _ _
  rw [(hdisj.mono LinearMap.map_le_range LinearMap.map_le_range).eq_bot,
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
  rw [← eRank_toNat_eq_rank, eRank_fromBlocks_zero₁₂_of_mul_eq A D hL,
    ENat.toNat_add (eRank_ne_top_of_finite_height A) (eRank_ne_top_of_finite_width D),
    eRank_toNat_eq_rank, eRank_toNat_eq_rank]

open Function in
/-- **Rank of a sum of matrices with disjoint supports.** Over a field, if the members of a finite
family of matrices with finitely many columns have pairwise disjoint sets of nonzero rows and
pairwise disjoint sets of nonzero columns, the rank of their sum is the sum of their ranks: up to
permutations of the rows and of the columns, the sum is block diagonal with the members as blocks. -/
theorem rank_sum_of_pairwise_disjoint {K ι : Type*} [Field K] [Finite n] [Fintype ι]
    {M : ι → Matrix m n K} (hrow : Pairwise (Disjoint on fun i => Function.support (M i).row))
    (hcol : Pairwise (Disjoint on fun i => Function.support (M i).col)) :
    (∑ i, M i).rank = ∑ i, (M i).rank := by
  classical
  have := Fintype.ofFinite n
  simp only [← finrank_range_mulVecLin]
  -- A vector in the range of `M i` vanishes off the nonzero rows of `M i`.
  have hzero {i : ι} {a : m} (ha : a ∉ Function.support (M i).row) {w : m → K}
      (hw : w ∈ LinearMap.range (M i).mulVecLin) : w a = 0 := by
    obtain ⟨v, rfl⟩ := hw
    rw [Function.notMem_support] at ha
    simp [mulVec, dotProduct, show M i a = 0 from ha]
  -- The range of the sum is the supremum of the ranges: `M i *ᵥ v` is the image under the sum of
  -- `v` cut down to the nonzero columns of `M i`.
  have hrange : LinearMap.range (∑ i, M i).mulVecLin = ⨆ i, LinearMap.range (M i).mulVecLin := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply, sum_mulVec]
      exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun b => if b ∈ Function.support (M i).col then v b else 0, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, sum_mulVec, Finset.sum_eq_single i]
      · ext a
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ Function.support (M i).col
        · simp [hb]
        · rw [Function.notMem_support] at hb
          simp [show M i a b = 0 from congrFun hb a]
      · intro j _ hji
        ext a
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b ∈ Function.support (M i).col
        · have hb' : b ∉ Function.support (M j).col := fun h => (hcol hji).le_bot ⟨h, hb⟩
          rw [Function.notMem_support] at hb'
          simp [show M j a b = 0 from congrFun hb' a]
        · simp [hb]
      · simp
  rw [hrange, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep]
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s w hw hsum i hi
  ext a
  by_cases ha : a ∈ Function.support (M i).row
  · have h := congrFun hsum a
    rwa [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi fun j hj hji =>
      hzero (fun h => (hrow hji).le_bot ⟨h, ha⟩) (hw j hj)] at h
  · exact hzero ha (hw i hi)

end Matrix
