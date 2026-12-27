/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Localization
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

A sum of finitely many matrices with pairwise disjoint sets of nonzero rows and pairwise disjoint
sets of nonzero columns is block diagonal up to permutations of the rows and of the columns. Its
rank in `ℕ∞` is the sum of their ranks, for index types of any size; for the ranks in `ℕ`, the
matrices have finite rank in `ℕ∞`. In particular the rank of a block diagonal matrix
`Matrix.blockDiagonal' M` with finitely many blocks is the sum of the ranks of its blocks.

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
* `Matrix.eRank_add_of_disjoint`: `eRank (A + B) = eRank A + eRank B` when `A` and `B` have
  disjoint nonzero rows and disjoint nonzero columns.
* `Matrix.eRank_sum_of_pairwise_disjoint`: the rank in `ℕ∞` of a sum of finitely many matrices with
  pairwise disjoint nonzero rows and pairwise disjoint nonzero columns is the sum of their ranks.
* `Matrix.rank_sum_of_pairwise_disjoint`: the same for the ranks in `ℕ`, for matrices of finite rank
  in `ℕ∞`.
* `Matrix.eRank_blockDiagonal'`: the rank in `ℕ∞` of a block diagonal matrix with finitely many
  blocks is the sum of the ranks of the blocks; `Matrix.eRank_blockDiagonal` is the case of blocks
  of the same size.
* `Matrix.rank_blockDiagonal'`, `Matrix.rank_blockDiagonal`: the same for the ranks in `ℕ`, for
  blocks of finite rank in `ℕ∞`.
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

section DisjointSupport

open Function

variable [IsDomain R]

/-- Over a commutative domain, if `A` and `B` have disjoint sets of nonzero rows and disjoint sets
of nonzero columns, the rank in `ℕ∞` of `A + B` is `eRank A + eRank B`, for index types of any
size. -/
theorem eRank_add_of_disjoint {A B : Matrix m n R}
    (hrow : Disjoint (Function.support A.row) (Function.support B.row))
    (hcol : Disjoint (Function.support A.col) (Function.support B.col)) :
    (A + B).eRank = A.eRank + B.eRank := by
  classical
  have hr {C : Matrix m n R} {i : m} (hi : i ∉ Function.support C.row) (j : n) : C i j = 0 := by
    rw [← C.row_apply, notMem_support.1 hi, Pi.zero_apply]
  have hc {C : Matrix m n R} {j : n} (hj : j ∉ Function.support C.col) (i : m) : C i j = 0 := by
    rw [← C.col_apply, notMem_support.1 hj, Pi.zero_apply]
  -- List the nonzero rows and columns of `A` first: `A` is `[[A', 0], [0, 0]]` and `B` is
  -- `[[0, 0], [0, B']]`.
  let r := Equiv.Set.sumCompl (Function.support A.row)
  let c := Equiv.Set.sumCompl (Function.support A.col)
  have hA : A.submatrix r c = fromBlocks (A.submatrix (↑) (↑)) 0 0 0 := by
    ext (i | i) (j | j)
    · simp [r, c]
    · simpa [r, c] using hc j.property i
    · simpa [r, c] using hr i.property j
    · simpa [r, c] using hr i.property j
  have hB : B.submatrix r c = fromBlocks 0 0 0 (B.submatrix (↑) (↑)) := by
    ext (i | i) (j | j)
    · simpa [r, c] using hr (hrow.notMem_of_mem_left i.property) j
    · simpa [r, c] using hr (hrow.notMem_of_mem_left i.property) j
    · simpa [r, c] using hc (hcol.notMem_of_mem_left j.property) i
    · simp [r, c]
  rw [← eRank_submatrix (A + B) r c, ← eRank_submatrix A r c, ← eRank_submatrix B r c,
    submatrix_add, Pi.add_apply, Pi.add_apply, hA, hB, fromBlocks_add]
  simp only [add_zero, zero_add, eRank_fromBlocks_zero₁₂_zero₂₁, eRank_zero]

variable {ι : Type*} [Fintype ι] {M : ι → Matrix m n R}

/-- **Rank of a sum of matrices with disjoint supports.** Over a commutative domain, if the members
of a finite family of matrices have pairwise disjoint sets of nonzero rows and pairwise disjoint
sets of nonzero columns, the rank in `ℕ∞` of their sum is the sum of their ranks: up to permutations
of the rows and of the columns, the sum is block diagonal with the members as blocks. The row and
column index types can have any size. -/
theorem eRank_sum_of_pairwise_disjoint
    (hrow : Pairwise (Disjoint on fun i => Function.support (M i).row))
    (hcol : Pairwise (Disjoint on fun i => Function.support (M i).col)) :
    (∑ i, M i).eRank = ∑ i, (M i).eRank := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    -- A nonzero row or column of `M i` vanishes in every other member, so also in their sum.
    refine eRank_add_of_disjoint (Set.disjoint_left.2 fun a ha h => h ?_)
      (Set.disjoint_left.2 fun b hb h => h ?_)
    · rw [row_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj => notMem_support.1 <|
        (hrow (ne_of_mem_of_not_mem hj hi).symm).notMem_of_mem_left ha
    · rw [col_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj => notMem_support.1 <|
        (hcol (ne_of_mem_of_not_mem hj hi).symm).notMem_of_mem_left hb

/-- Over a commutative domain, if the members of a finite family of matrices of finite rank in `ℕ∞`
have pairwise disjoint sets of nonzero rows and pairwise disjoint sets of nonzero columns, the rank
in `ℕ` of their sum is the sum of their ranks. The finiteness holds when there are finitely many
columns (`Matrix.eRank_ne_top_of_finite_width`) or finitely many rows
(`Matrix.eRank_ne_top_of_finite_height`). -/
theorem rank_sum_of_pairwise_disjoint (hM : ∀ i, (M i).eRank ≠ ⊤)
    (hrow : Pairwise (Disjoint on fun i => Function.support (M i).row))
    (hcol : Pairwise (Disjoint on fun i => Function.support (M i).col)) :
    (∑ i, M i).rank = ∑ i, (M i).rank := by
  simp only [← eRank_toNat_eq_rank]
  rw [eRank_sum_of_pairwise_disjoint hrow hcol, ENat.toNat_sum fun i _ => hM i]

end DisjointSupport

section BlockDiagonal

variable {o : Type*} [DecidableEq o]

/-- The rows `Σ k, α k` of a block diagonal matrix, with the rows of the block `k` listed first. -/
private def sumNeEquivSigma (α : o → Type*) (k : o) :
    α k ⊕ {x : Σ l, α l // x.1 ≠ k} ≃ Σ l, α l :=
  ((Equiv.sigmaSubtype k).symm.sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun x : Σ l, α l ↦ x.1 = k)

variable [IsDomain R] [Fintype o]

/-- **Rank of a block diagonal matrix.** Over a commutative domain, the rank in `ℕ∞` of the block
diagonal matrix with finitely many blocks `M k`, of possibly different sizes, is the sum of their
ranks. The blocks can have any size. -/
@[simp]
theorem eRank_blockDiagonal' {m' n' : o → Type*} (M : ∀ k, Matrix (m' k) (n' k) R) :
    (blockDiagonal' M).eRank = ∑ k, (M k).eRank := by
  -- `blockDiagonal' M` is the sum of the matrices with the single block `M k` at the place `k`,
  -- which have pairwise disjoint nonzero rows and columns.
  have hsum : blockDiagonal' M = ∑ k, blockDiagonal' (Pi.single k (M k)) := by
    simpa [Finset.univ_sum_single] using
      (map_sum (blockDiagonal'AddMonoidHom m' n' R) (fun k ↦ Pi.single k (M k)) Finset.univ)
  set S : o → Matrix (Σ k, m' k) (Σ k, n' k) R := fun k ↦ blockDiagonal' (Pi.single k (M k))
  -- Outside the block `k`, the entries of `S k` are zero.
  have hS (k : o) {x : Σ l, m' l} {y : Σ l, n' l} (h : x.1 ≠ k ∨ y.1 ≠ k) : S k x y = 0 := by
    obtain ⟨l, i⟩ := x
    obtain ⟨l', j⟩ := y
    rcases eq_or_ne l l' with rfl | hl
    · have hl : l ≠ k := by simpa using h
      simp [S, hl]
    · exact blockDiagonal'_apply_ne _ _ _ hl
  have hrow (k : o) {x : Σ l, m' l} (hx : x ∈ Function.support (S k).row) : x.1 = k := by
    by_contra h
    exact hx (funext fun y ↦ hS k (.inl h))
  have hcol (k : o) {y : Σ l, n' l} (hy : y ∈ Function.support (S k).col) : y.1 = k := by
    by_contra h
    exact hy (funext fun x ↦ hS k (.inr h))
  -- Listing the block `k` first, the matrix with the single block `M k` is `[[M k, 0], [0, 0]]`.
  have hsingle (k : o) : (S k).eRank = (M k).eRank := by
    let em := sumNeEquivSigma m' k
    let en := sumNeEquivSigma n' k
    have h : (S k).submatrix em en = fromBlocks (M k) 0 0 0 := by
      ext (i | i) (j | j)
      · simp [S, em, en, sumNeEquivSigma, Equiv.sigmaSubtype]
      · simpa [em, en, sumNeEquivSigma] using hS k (.inr j.property)
      · simpa [em, en, sumNeEquivSigma] using hS k (.inl i.property)
      · simpa [em, en, sumNeEquivSigma] using hS k (.inl i.property)
    rw [← eRank_submatrix _ em en, h, eRank_fromBlocks_zero₁₂_zero₂₁, eRank_zero, add_zero]
  rw [hsum, eRank_sum_of_pairwise_disjoint (M := S)
    (fun k k' hk ↦ Set.disjoint_left.2 fun x hx hx' ↦ hk ((hrow k hx).symm.trans (hrow k' hx')))
    (fun k k' hk ↦ Set.disjoint_left.2 fun y hy hy' ↦ hk ((hcol k hy).symm.trans (hcol k' hy')))]
  exact Finset.sum_congr rfl fun k _ ↦ hsingle k

/-- **Rank of a block diagonal matrix.** Over a commutative domain, the rank of the block diagonal
matrix with finitely many blocks `M k` of finite rank in `ℕ∞`, of possibly different sizes, is the
sum of their ranks. The finiteness holds when each block has finitely many columns
(`Matrix.eRank_ne_top_of_finite_width`) or finitely many rows
(`Matrix.eRank_ne_top_of_finite_height`). -/
theorem rank_blockDiagonal' {m' n' : o → Type*} {M : ∀ k, Matrix (m' k) (n' k) R}
    (hM : ∀ k, (M k).eRank ≠ ⊤) : (blockDiagonal' M).rank = ∑ k, (M k).rank := by
  simp only [← eRank_toNat_eq_rank]
  rw [eRank_blockDiagonal', ENat.toNat_sum fun k _ ↦ hM k]

/-- `Matrix.eRank_blockDiagonal'` for blocks of the same size. -/
@[simp]
theorem eRank_blockDiagonal (M : o → Matrix m n R) :
    (blockDiagonal M).eRank = ∑ k, (M k).eRank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← eRank_blockDiagonal']
  -- The two equivalences are `Prod.toSigma ∘ Prod.swap` by definition.
  exact eRank_submatrix _ ((Equiv.prodComm m o).trans (Equiv.sigmaEquivProd o m).symm)
    ((Equiv.prodComm n o).trans (Equiv.sigmaEquivProd o n).symm)

/-- `Matrix.rank_blockDiagonal'` for blocks of the same size. -/
theorem rank_blockDiagonal {M : o → Matrix m n R} (hM : ∀ k, (M k).eRank ≠ ⊤) :
    (blockDiagonal M).rank = ∑ k, (M k).rank := by
  simp only [← eRank_toNat_eq_rank]
  rw [eRank_blockDiagonal, ENat.toNat_sum fun k _ ↦ hM k]

end BlockDiagonal

end Matrix
