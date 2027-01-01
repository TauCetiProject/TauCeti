/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Embedding
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent

/-!
# Extension of a matrix by an identity block

`Matrix.extendByOne` embeds a square matrix along an injection and acts as the identity
on the remaining coordinates. We describe its entries, quadratic form and rank bound.
-/

public section

namespace Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {f : W ↪ V}

section CommRing

variable {R : Type*} [CommRing R] {M : Matrix W W R}

/-- The matrix with `M a b` at `(f a, f b)`, with `1` at the diagonal entries outside the range of
`f`, and with `0` elsewhere. -/
noncomputable def extendByOne (f : W ↪ V) (M : Matrix W W R) : Matrix V V R :=
  TauCeti.glEmbedding R f M + diagonal ((Set.range f)ᶜ.indicator 1)

/-- Restricting both indices to the image recovers the original entries. -/
@[simp] theorem extendByOne_apply_apply (a b : W) : extendByOne f M (f a) (f b) = M a b := by
  simp [extendByOne, diagonal_apply]

/-- The principal submatrix on the image is the original matrix. -/
@[simp] theorem submatrix_extendByOne : (extendByOne f M).submatrix f f = M := by
  ext
  simp

/-- Rows outside the image are identity rows. -/
theorem extendByOne_apply_of_notMem_range_left {x : V} (hx : x ∉ Set.range f) (y : V) :
    extendByOne f M x y = (1 : Matrix V V R) x y := by
  simp [extendByOne, TauCeti.glEmbedding_apply_apply_of_notMem_range_left f M hx,
    diagonal_apply, Matrix.one_apply, hx]

/-- Columns outside the image are identity columns. -/
theorem extendByOne_apply_of_notMem_range_right (x : V) {y : V} (hy : y ∉ Set.range f) :
    extendByOne f M x y = (1 : Matrix V V R) x y := by
  by_cases h : x = y
  · subst x
    exact extendByOne_apply_of_notMem_range_left hy _
  simp [extendByOne, TauCeti.glEmbedding_apply_apply_of_notMem_range_right f M x hy, h]

/-- Extension by an identity block preserves symmetry. -/
theorem IsSymm.extendByOne (hM : M.IsSymm) : (Matrix.extendByOne f M).IsSymm := by
  refine IsSymm.add ?_ (isSymm_diagonal _)
  simpa [TauCeti.glEmbedding_apply] using hM.mul_mul_transpose ((1 : Matrix V V R).submatrix id f)

/-- The quadratic form splits into the restricted form and the complementary diagonal form. -/
theorem dotProduct_extendByOne_mulVec (v : V → R) : v ⬝ᵥ extendByOne f M *ᵥ v =
    (v ∘ f) ⬝ᵥ M *ᵥ (v ∘ f) + v ⬝ᵥ diagonal ((Set.range f)ᶜ.indicator 1) *ᵥ v := by
  rw [extendByOne, add_mulVec, dotProduct_add, TauCeti.glEmbedding_apply]
  congr 1
  simpa only [transpose_submatrix, transpose_one, submatrix_id_mulVec, one_mulVec] using
    dotProduct_transpose_mul_mul_mulVec ((1 : Matrix V V R).submatrix f id) M
      ((1 : Matrix V V R).submatrix f id) v v

end CommRing

/-- The rank increases by at most the number of new coordinates. -/
theorem rank_extendByOne_le {K : Type*} [Field K] {M : Matrix W W K} :
    (extendByOne f M).rank + Fintype.card W ≤ M.rank + Fintype.card V := by
  classical
  have h1 : (TauCeti.glEmbedding K f M).rank ≤ M.rank := by
    rw [TauCeti.glEmbedding_apply]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h2 := rank_diagonal_indicator_one (K := K) (Set.range f)ᶜ
  rw [Fintype.card_compl_set, Set.card_range_of_injective f.injective] at h2
  have h3 := rank_add_le (TauCeti.glEmbedding K f M) (diagonal ((Set.range f)ᶜ.indicator 1))
  have h4 := Fintype.card_le_of_embedding f
  rw [extendByOne]
  omega

end Matrix
