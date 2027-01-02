/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Data.Finset.Preimage
import TauCeti.Data.Fin.Parity

/-!
# Products, powers and idempotents of block matrices

`Matrix.fromBlocks_offDiagonal_submatrix_sumMap` factors the restriction of
`fromBlocks 0 M (-Mᵀ) 0` along `Sum.map f g ∘ e₁` and `Sum.map f g ∘ e₂` as the `(e₁, e₂)`
submatrix of `fromBlocks 0 (M.submatrix f g) (-(M.submatrix f g)ᵀ) 0`.

The difference of the two products of block matrices can be computed block by block.
`Matrix.fromBlocks_mul_sub_mul` records this calculation over any type with
`[AddCommMonoid R] [Sub R] [Mul R]`.

The block-diagonal matrix `Matrix.fromBlocks e 0 0 f` is the direct sum of the square matrices `e`
and `f`, bundled as the ring homomorphism `Matrix.fromBlocksRingHom`. It is idempotent when `e`
and `f` are, which is how direct sums of idempotent matrices,
and hence the addition of algebraic `K₀`, are formed. The direct sum of two matrix representations
`ρ₁ : R →ₐ[A] Matrix n₁ n₁ B` and `ρ₂ : R →ₐ[A] Matrix n₂ n₂ B` over an `A`-algebra `B` is the
block-diagonal representation `AlgHom.fromBlocks ρ₁ ρ₂`. Regrouped along `Equiv.sumSumSumComm`,
the direct sum of two `2 × 2` block matrices is the `2 × 2` block matrix of the direct sums of
their blocks. Indexing the rows and columns by `Fin (m + n)` through `finSumFinEquiv`, relabelling
both by the block exchange `finAddFlip` moves each block of `(A B; C D)` to the opposite corner.

Idempotent matrices `e` and `f`, possibly of different sizes, are Murray–von Neumann equivalent when
`e = a * b` and `f = b * a` for rectangular matrices `a` and `b`. After normalizing `a` and `b` so
that `e * a = a` and `b * e = b`, the block matrix `!![1 - e, a; b, 1 - f]` is an involution
conjugating `e ⊕ 0` to `0 ⊕ f`. This is how equivalent idempotents, such as those presenting
isomorphic projective modules, become conjugate after stabilization.

Heights `h` on `X` and `h'` on `X'` combine to the height `TauCeti.sumHeight h h'` on `X ⊕ X'`,
with `h'` shifted above every value of `h`. When the nonzero entries of square matrices `D` and
`D'` raise `h` and `h'`, those of the block upper-triangular matrix `fromBlocks D G 0 D'` raise
`sumHeight h h'`, so its paths of nonzero entries have bounded length.

The four blocks of a product `B * C` of rectangular block matrices are computed directly in terms
of the blocks of `B` and `C` via `Matrix.toBlocks₁₁_mul`, `Matrix.toBlocks₁₂_mul`,
`Matrix.toBlocks₂₁_mul`, and `Matrix.toBlocks₂₂_mul`, over any type with
`[AddCommMonoid α] [Mul α]`. The same holds for the two blocks of a matrix-vector product
`M *ᵥ v` (`Matrix.mulVec_comp_inl` and `Matrix.mulVec_comp_inr`). When the right factor has
vanishing lower-left block, the upper-left block of the product is the product of the upper-left
blocks (`Matrix.toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero`). The blocks of the identity matrix are
the identity and zero (`Matrix.toBlocks₁₁_one` and its companions), and taking a block commutes with
entrywise maps (`Matrix.toBlocks₁₁_map` and its companions). If `A U = B` and `L A = C`, then
`fromBlocks A B C D` factors as `(L_block * X) * U_block` with `L_block = fromBlocks 1 0 L 1`,
`X = fromBlocks A 0 0 (D - C U)`, and `U_block = fromBlocks 1 U 0 1`
(`Matrix.fromBlocks_eq_mul_fromBlocks_zero_mul`). If only `A U = B`, then `fromBlocks A B C D` is
`fromBlocks A 0 C (D - C U) * fromBlocks 1 U 0 1` (`Matrix.fromBlocks_eq_fromBlocks_zero₁₂_mul`).
If moreover `A` is symmetric and `C = Bᵀ` over a commutative ring that need not be associative, the
factorization takes the left-associated form `(P * X) * Pᵀ`, which over an associative commutative
ring is an ordinary congruence (`Matrix.fromBlocks_eq_mul_mul_transpose`). A sum over all block
matrices is the iterated sum over their four blocks (`Matrix.sum_fromBlocks`).

For an upper two-block matrix, the diagonal blocks of its powers are the powers of the diagonal
blocks. Its off-diagonal block is the finite convolution of the powers of the two diagonal
blocks with the original off-diagonal block. This holds over semirings, including zeroth powers
and empty blocks.

In a block matrix `fromBlocks 0 B C 0` with zero diagonal blocks, a step of nonzero weight switches
between the two blocks of indices, so a walk whose steps all have nonzero weight alternates between
them.

## Main definitions

* `Matrix.blockDiagonal'AlgHom`: `Matrix.blockDiagonal'` bundled as an `R`-algebra homomorphism.
* `Matrix.blockDiagonal'LinearMap`: `Matrix.blockDiagonal'` bundled as an `R`-linear map.
* `Matrix.fromBlocksOne`: the `(q + M) × (q + n)` block-diagonal matrix `diag(1_q, y)` (adapted from
  `New.blockArray` in `src/Lib/GLn/SchurModule/LeadingRows.lean` of `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC,
  revision `72fead1`).

## Main results

* `Matrix.fromBlocksOne_def`: defining equation of `Matrix.fromBlocksOne` via `Matrix.reindex`.
* `Matrix.reindex_finSumFinEquiv_symm_eq_fromBlocks_fin_one`: a `2 × 2` matrix, read on
  `Fin 1 ⊕ Fin 1`, is the block matrix of its four entries.
* `Matrix.submatrix_blockDiagonal'_sigmaMap`: restricting a block-diagonal matrix along a common
  injective map of block labels restricts each block separately.
* `Matrix.submatrix_blockDiagonal'_sigmaPreimageEmbedding`: restricting to a finite set of
  indices grouped by block restricts each block to its own indices.
* `Matrix.blockDiagonal'AlgHom_apply`: evaluation of `Matrix.blockDiagonal'AlgHom`.
* `Matrix.blockDiagonal'_pi_single_single`: a matrix unit in one block is a matrix unit of the
  block-diagonal matrix.
* `Matrix.diagonal_mem_span_range_blockDiagonal'`: if a family of block tuples spans, every
  diagonal matrix lies in the span of the corresponding block-diagonal matrices (adapted from
  `New.diagonal_mem_span_range_blockDiagonal` in `src/Lib/GaloisRep/Main/CuspidalTypes.lean` of
  `grh-lean`, https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC,
  revision `72fead1`).
* `Matrix.sum_smul_fromBlocks_zero₁₂_zero₂₁`: a block-diagonal matrix acts separately on the two
  parts of a family of vectors.
* `Matrix.mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂`: a product over a sum-type inner index
  is the sum of the products of the two blocks of columns with the two blocks of rows.
* `Matrix.toBlocks₁₁_mul`, `Matrix.toBlocks₁₂_mul`, `Matrix.toBlocks₂₁_mul`,
  `Matrix.toBlocks₂₂_mul`: the four blocks of a product of block matrices.
* `Matrix.mulVec_comp_inl`, `Matrix.mulVec_comp_inr`: the two blocks of a matrix-vector product.
* `Matrix.sumElim_dotProduct_fromBlocks_zero₁₂_zero₂₁_mulVec`: the pairing of concatenated vectors
  through `fromBlocks A 0 0 D` is the sum of the pairings through `A` and `D`.
* `Matrix.fromBlocks_zero₁₂_zero₂₁_mulVec_eq_zero_iff`: the solutions of
  `fromBlocks A 0 0 D *ᵥ v = 0` are the concatenated solutions for `A` and `D`.
* `Matrix.dotProduct_blockDiagonal'_mulVec`: the pairing through a block-diagonal matrix is the sum
  of the pairings through its blocks.
* `Matrix.star_dotProduct_blockDiagonal'_mulVec`: the quadratic form of a block-diagonal
  matrix is the sum of the quadratic forms of its blocks.
* `Matrix.blockDiagonal_mulVec_apply`: a block-diagonal matrix with uniform block sizes acts
  on vectors one block at a time.
* `Matrix.blockDiagonal'_mulVec_apply`, `Matrix.blockDiagonal'_mulVec_eq_zero_iff`: a
  block-diagonal matrix acts on each block separately.
* `Matrix.toBlocks₁₁_mulVec_comp_inl`, `Matrix.vecMul_toBlocks₁₁_comp_inl`: on vectors vanishing
  on the second summand, a matrix acts on the first summand through its upper-left block.
* `Matrix.mul_fromBlocks_one_zero_mul_mulVec`: the action of `A diag(1, 0) B` on a vector.
* `Matrix.toBlocks₁₁_add`, `Matrix.toBlocks₁₁_sub`, `Matrix.toBlocks₁₁_smul` and their analogues
  for the other three blocks: taking a block is linear.
* `Matrix.toBlocks₁₁_one`, `Matrix.toBlocks₁₁_map` and their companions: the blocks of the
  identity matrix and of an entrywise image.
* `Matrix.sum_fromBlocks`: a sum over all block matrices is the iterated sum over the four blocks.
* `Matrix.fromBlocks_zero₂₁_pow`: the power formula for an upper two-block matrix, and
  `Matrix.fromBlocks_zero₂₁_pow_add_eq_zero`: nilpotent diagonal blocks make it nilpotent.
* `Matrix.isLeft_eq_iff_even_of_fromBlocks_zero₁₁_zero₂₂_ne_zero`: a walk whose steps all have
  nonzero weight in `fromBlocks 0 B C 0` is in the block of its starting point exactly at even
  times.
* `Matrix.fromBlocksNonUnitalStarAlgHom`: the block-diagonal embedding
  `(x, y) ↦ fromBlocks x 0 0 y` as a non-unital `⋆`-algebra homomorphism, which is injective
  (`Matrix.fromBlocksNonUnitalStarAlgHom_injective`).
* `Matrix.fromBlocks₁₁NonUnitalStarAlgHom`: the corner embedding `y ↦ fromBlocks y 0 0 0` as a
  non-unital `⋆`-algebra homomorphism.
* `AlgHom.fromBlocks ρ₁ ρ₂`: the block-diagonal representation `x ↦ diag(ρ₁ x, ρ₂ x)` of two
  matrix representations, as an algebra homomorphism.
* `Matrix.conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks`: congruence by a
  block-diagonal matrix is blockwise congruence.
* `Matrix.reindex_sumSumSumComm_fromBlocks`: a regrouped direct sum of block matrices is the block
  matrix of the direct sums of their blocks.
* `Matrix.reindex_fromBlocks_submatrix_finAddFlip_finAddFlip`: relabelling the rows and columns
  of `(A B; C D)`, indexed by `Fin (m + n)`, by the block exchange `finAddFlip` gives `(D C; B A)`.
* `Matrix.diagonal_comp_sumElim`: the diagonal matrix of concatenated entries is block diagonal.
* `Matrix.fromBlocks_mul_sub_mul`: the four blocks of a difference of products.
* `Matrix.fromBlocks_eq_fromBlocks_zero₁₂_mul`, `Matrix.fromBlocks_eq_mul_fromBlocks_zero_mul`
  and `Matrix.fromBlocks_eq_mul_mul_transpose`: elimination through a generalized Schur
  complement.
* `Matrix.toCols₁_eq_fromRows_iff`, `Matrix.toCols₂_eq_fromRows_iff`: a block of columns is given
  by its two blocks.
* `Matrix.toCols₁_one`, `Matrix.toCols₂_one`: the blocks of columns of the identity matrix.
* `Matrix.toCols₁_mul_fromBlocks`, `Matrix.toCols₂_mul_fromBlocks`: the blocks of columns of a
  product with a block matrix on the right.
* `Matrix.toRows₁_fromBlocks_mul`, `Matrix.toRows₂_fromBlocks_mul`: the blocks of rows of a
  product with a block matrix on the left.
* `Matrix.toRows₁_conjTranspose`, `Matrix.toRows₂_conjTranspose`: the blocks of rows of a conjugate
  transpose are the conjugate transposes of the blocks of columns.
* `Matrix.toCols₁_toRows₂`, `Matrix.toRows₂_toCols₁` and their six companions: a block of rows
  followed by a block of columns, in either order, is one of the four blocks.
* `Matrix.toBlocks₁₁_transpose`, `Matrix.toBlocks₁₂_transpose`, `Matrix.toBlocks₂₁_transpose`,
  `Matrix.toBlocks₂₂_transpose`: the blocks of a transpose are the transposed blocks, with the
  off-diagonal blocks swapped.
* `Matrix.transpose_toBlocks₁₁_of_transpose_eq_neg`: the leading block of a skew-symmetric block
  matrix is skew-symmetric.
* `Matrix.sub_conjTranspose_eq_fromBlocks`: the blocks of `M - Mᴴ`, for a square block matrix `M`.
* `IsIdempotentElem.fromBlocks_zero₁₂_zero₂₁` and `IsStarProjection.fromBlocks_zero₁₂_zero₂₁`:
  the direct sum of idempotent matrices is idempotent, and that of star projections is a star
  projection. Conversely, by `Matrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff` and
  `Matrix.isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff`, so are the diagonal blocks of such a
  direct sum.
* `IsStarProjection.fromBlocks_one_zero`: the block matrix `diag(1, 0)` is a star projection.
* `Matrix.fromBlocks_one_sub_mul_self_of_mul_eq` and
  `IsIdempotentElem.fromBlocks_one_sub_mul_fromBlocks_mul_fromBlocks_one_sub`: involutivity of
  `!![1 - e, a; b, 1 - f]` and the left-associated sandwich identity sending `e ⊕ 0` to
  `0 ⊕ (b * a)`, which together conjugate Murray–von Neumann equivalent idempotents after
  stabilization.
* `TauCeti.sumHeight_lt_of_fromBlocks`: a block upper-triangular matrix raises the height
  `TauCeti.sumHeight h h'` along its nonzero entries; `TauCeti.univ_sup_sumHeight_le` bounds
  that height.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, Chapter III, §4.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, Chapter 1.
* The alternation of walks in `fromBlocks 0 B C 0` follows the parity lemma of the closed Tau Ceti
  pull request [#45943](https://github.com/TauCetiProject/TauCeti/pull/45943).
-/

namespace Matrix

/-- Taking the indicated block of a sum gives the sum of the blocks. -/
public theorem toBlock_add {m n R : Type*} [Add R] (M N : Matrix m n R)
    (p : m → Prop) (q : n → Prop) :
    (M + N).toBlock p q = M.toBlock p q + N.toBlock p q := (rfl)

/-- Taking the indicated block of a difference gives the difference of the blocks. -/
public theorem toBlock_sub {m n R : Type*} [Sub R] (M N : Matrix m n R)
    (p : m → Prop) (q : n → Prop) :
    (M - N).toBlock p q = M.toBlock p q - N.toBlock p q := (rfl)

/-- Restricting the off-diagonal block matrix `fromBlocks 0 M (-Mᵀ) 0` along `Sum.map f g ∘ e₁`
and `Sum.map f g ∘ e₂` first restricts the blocks along `Sum.map f g` to form
`fromBlocks 0 (M.submatrix f g) (-(M.submatrix f g)ᵀ) 0`, and then takes its submatrix along `e₁`
and `e₂`. -/
public theorem fromBlocks_offDiagonal_submatrix_sumMap {α β ι κ ι₁ κ₁ S : Type*} [Zero S] [Neg S]
    (M : Matrix ι κ S) (f : ι₁ → ι) (g : κ₁ → κ) (e₁ : α → ι₁ ⊕ κ₁) (e₂ : β → ι₁ ⊕ κ₁) :
    (fromBlocks 0 M (-Mᵀ) 0).submatrix (Sum.map f g ∘ e₁) (Sum.map f g ∘ e₂) =
      (fromBlocks 0 (M.submatrix f g) (-(M.submatrix f g)ᵀ) 0).submatrix e₁ e₂ := by
  rw [← submatrix_submatrix, fromBlocks_submatrix_sumMap]
  simp only [submatrix_zero, submatrix_neg, Pi.zero_apply, Pi.neg_apply, transpose_submatrix]

section OrthogonalSum

variable {m n p q R : Type*}

/-- **Congruence by a block-diagonal matrix is blockwise congruence**:
`diag(x, y)ᴴ * diag(A, D) * diag(x, y) = diag(xᴴ * A * x, yᴴ * D * y)`, for rectangular blocks `x`
and `y`. -/
public theorem conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (x : Matrix m p R) (y : Matrix n q R)
    (A : Matrix m m R) (D : Matrix n n R) :
    (fromBlocks x 0 0 y)ᴴ * fromBlocks A 0 0 D * fromBlocks x 0 0 y =
      fromBlocks (xᴴ * A * x) 0 0 (yᴴ * D * y) := by
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

/-- **The Gram matrix of an orthogonal sum of diagonal forms**: the diagonal matrix of a function of
concatenated entries is the block-diagonal matrix of the diagonal matrices of the two parts. -/
public theorem diagonal_comp_sumElim [DecidableEq m] [DecidableEq n] [Zero R] {α : Type*}
    (f : α → R) (d₁ : m → α) (d₂ : n → α) :
    (diagonal fun i ↦ f (Sum.elim d₁ d₂ i)) =
      fromBlocks (diagonal fun i ↦ f (d₁ i)) 0 0 (diagonal fun i ↦ f (d₂ i)) := by
  rw [fromBlocks_diagonal]
  congr 1
  ext (i | i) <;> simp

end OrthogonalSum

/-- **Regrouping a direct sum of block matrices.** Reindexed along `Equiv.sumSumSumComm`, which
regroups `(m₁ ⊕ m₂) ⊕ (p₁ ⊕ p₂)` as `(m₁ ⊕ p₁) ⊕ (m₂ ⊕ p₂)`, the block-diagonal matrix
`diag([[a₁, b₁], [c₁, d₁]], [[a₂, b₂], [c₂, d₂]])` is the block matrix
`[[diag(a₁, a₂), diag(b₁, b₂)], [diag(c₁, c₂), diag(d₁, d₂)]]`. -/
public theorem reindex_sumSumSumComm_fromBlocks {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [Zero R]
    (a₁ : Matrix m₁ n₁ R) (b₁ : Matrix m₁ n₂ R) (c₁ : Matrix m₂ n₁ R) (d₁ : Matrix m₂ n₂ R)
    (a₂ : Matrix p₁ q₁ R) (b₂ : Matrix p₁ q₂ R) (c₂ : Matrix p₂ q₁ R) (d₂ : Matrix p₂ q₂ R) :
    reindex (Equiv.sumSumSumComm m₁ m₂ p₁ p₂) (Equiv.sumSumSumComm n₁ n₂ q₁ q₂)
        (fromBlocks (fromBlocks a₁ b₁ c₁ d₁) 0 0 (fromBlocks a₂ b₂ c₂ d₂)) =
      fromBlocks (fromBlocks a₁ 0 0 a₂) (fromBlocks b₁ 0 0 b₂) (fromBlocks c₁ 0 0 c₂)
        (fromBlocks d₁ 0 0 d₂) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

/-- With fixed off-diagonal blocks, the assembled matrix determines both diagonal blocks. -/
public theorem fromBlocks₁₁₂₂_injective {m n p q α : Type*}
    (B : Matrix m q α) (C : Matrix n p α) :
    Function.Injective (fun a : Matrix m p α × Matrix n q α ↦ fromBlocks a.1 B C a.2) := by
  rintro ⟨A₁, D₁⟩ ⟨A₂, D₂⟩ h
  simpa only [fromBlocks_inj, and_true, true_and, Prod.mk.injEq] using h


/-- A nonnegative bound on absolute products of corresponding entries of a block diagonal
matrix is equivalent to the same bounds within the two blocks. Each column selects a row
through an arbitrary function. -/
public theorem forall_abs_mul_le_fromBlocks_zero₁₂_zero₂₁_iff {m n p q α : Type*}
    [NonUnitalNonAssocRing α] [Lattice α]
    (A : Matrix m p α) (D : Matrix n q α) (row₁ : p → m) (row₂ : q → n)
    (bound : α) (hbound : 0 ≤ bound) :
    (∀ i j, i ≠ j →
      |fromBlocks A 0 0 D (Sum.map row₁ row₂ i) j *
        fromBlocks A 0 0 D (Sum.map row₁ row₂ j) i| ≤ bound) ↔
      (∀ i j, i ≠ j → |A (row₁ i) j * A (row₁ j) i| ≤ bound) ∧
        (∀ i j, i ≠ j → |D (row₂ i) j * D (row₂ j) i| ≤ bound) := by
  have hzero : |(0 : α)| = 0 := by simp [abs]
  simp [Sum.forall, hzero, hbound]

/-- A block-diagonal matrix acts on a sum-indexed family by taking linear combinations separately
in each block. -/
public theorem sum_smul_fromBlocks_zero₁₂_zero₂₁ {m n p q R E : Type*}
    [Fintype p] [Fintype q] [Zero R] [AddCommMonoid E] [SMulWithZero R E]
    (A : Matrix m p R) (D : Matrix n q R) (x : p → E) (y : q → E) (i : m ⊕ n) :
    (∑ j, fromBlocks A 0 0 D i j • Sum.elim x y j) =
      Sum.elim (fun a ↦ ∑ j, A a j • x j) (fun d ↦ ∑ j, D d j • y j) i := by
  cases i <;> simp [Fintype.sum_sum_type]

section RowsColsMul

variable {R a b m n : Type*} [AddCommMonoid R] [Mul R] [Fintype m]

/-- The first rows of a product are the product of the first rows with the right factor. -/
public theorem toRows₁_mul (A : Matrix (a ⊕ b) m R) (B : Matrix m n R) :
    (A * B).toRows₁ = A.toRows₁ * B := by
  ext i j
  simp only [toRows₁, of_apply, Matrix.mul_apply]

/-- The last rows of a product are the product of the last rows with the right factor. -/
public theorem toRows₂_mul (A : Matrix (a ⊕ b) m R) (B : Matrix m n R) :
    (A * B).toRows₂ = A.toRows₂ * B := by
  ext i j
  simp only [toRows₂, of_apply, Matrix.mul_apply]

/-- The first columns of a product are the left factor times the first columns. -/
public theorem toCols₁_mul (A : Matrix n m R) (B : Matrix m (a ⊕ b) R) :
    (A * B).toCols₁ = A * B.toCols₁ := by
  ext i j
  simp only [toCols₁, of_apply, Matrix.mul_apply]

/-- The last columns of a product are the left factor times the last columns. -/
public theorem toCols₂_mul (A : Matrix n m R) (B : Matrix m (a ⊕ b) R) :
    (A * B).toCols₂ = A * B.toCols₂ := by
  ext i j
  simp only [toCols₂, of_apply, Matrix.mul_apply]

end RowsColsMul

section RowsCols

variable {α l m n p : Type*} (M : Matrix (m ⊕ n) (l ⊕ p) α)

/-! A block of rows followed by a block of columns, in either order, is a block. -/

@[simp]
public theorem toCols₁_toRows₁ : M.toRows₁.toCols₁ = M.toBlocks₁₁ := rfl

@[simp]
public theorem toCols₂_toRows₁ : M.toRows₁.toCols₂ = M.toBlocks₁₂ := rfl

@[simp]
public theorem toCols₁_toRows₂ : M.toRows₂.toCols₁ = M.toBlocks₂₁ := rfl

@[simp]
public theorem toCols₂_toRows₂ : M.toRows₂.toCols₂ = M.toBlocks₂₂ := rfl

@[simp]
public theorem toRows₁_toCols₁ : M.toCols₁.toRows₁ = M.toBlocks₁₁ := rfl

@[simp]
public theorem toRows₂_toCols₁ : M.toCols₁.toRows₂ = M.toBlocks₂₁ := rfl

@[simp]
public theorem toRows₁_toCols₂ : M.toCols₂.toRows₁ = M.toBlocks₁₂ := rfl

@[simp]
public theorem toRows₂_toCols₂ : M.toCols₂.toRows₂ = M.toBlocks₂₂ := rfl

end RowsCols

section ToBlocksMul

variable {n o l m p q α : Type*} [Fintype l] [Fintype m] [AddCommMonoid α] [Mul α]

/-- A product whose inner index is a sum type is the first columns of the left factor times the
first rows of the right factor, plus the last columns times the last rows. -/
public theorem mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂ (X : Matrix n (l ⊕ m) α)
    (Y : Matrix (l ⊕ m) p α) :
    X * Y = X.toCols₁ * Y.toRows₁ + X.toCols₂ * Y.toRows₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, toCols₁_apply,
    toCols₂_apply, toRows₁_apply, toRows₂_apply]

/-- The upper-left block of a product of block matrices. -/
public theorem toBlocks₁₁_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₁₁ = B.toBlocks₁₁ * C.toBlocks₁₁ + B.toBlocks₁₂ * C.toBlocks₂₁ := by
  rw [← toCols₁_toRows₁ (B * C), toRows₁_mul, toCols₁_mul,
    mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₁, toCols₂_toRows₁, toRows₁_toCols₁, toRows₂_toCols₁]

/-- The upper-right block of a product of block matrices. -/
public theorem toBlocks₁₂_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₁₂ = B.toBlocks₁₁ * C.toBlocks₁₂ + B.toBlocks₁₂ * C.toBlocks₂₂ := by
  rw [← toCols₂_toRows₁ (B * C), toRows₁_mul, toCols₂_mul,
    mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₁, toCols₂_toRows₁, toRows₁_toCols₂, toRows₂_toCols₂]

/-- The lower-left block of a product of block matrices. -/
public theorem toBlocks₂₁_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₂₁ = B.toBlocks₂₁ * C.toBlocks₁₁ + B.toBlocks₂₂ * C.toBlocks₂₁ := by
  rw [← toCols₁_toRows₂ (B * C), toRows₂_mul, toCols₁_mul,
    mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₂, toCols₂_toRows₂, toRows₁_toCols₁, toRows₂_toCols₁]

/-- The lower-right block of a product of block matrices. -/
public theorem toBlocks₂₂_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₂₂ = B.toBlocks₂₁ * C.toBlocks₁₂ + B.toBlocks₂₂ * C.toBlocks₂₂ := by
  rw [← toCols₂_toRows₂ (B * C), toRows₂_mul, toCols₂_mul,
    mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₂, toCols₂_toRows₂, toRows₁_toCols₂, toRows₂_toCols₂]

/-- The upper-left block of a product whose right factor has vanishing lower-left block is the
product of the upper-left blocks. -/
public theorem toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero {β : Type*} [NonUnitalNonAssocSemiring β]
    {B : Matrix (n ⊕ o) (l ⊕ m) β} {C : Matrix (l ⊕ m) (p ⊕ q) β} (hC : C.toBlocks₂₁ = 0) :
    (B * C).toBlocks₁₁ = B.toBlocks₁₁ * C.toBlocks₁₁ := by
  rw [toBlocks₁₁_mul, hC, Matrix.mul_zero, add_zero]

end ToBlocksMul

section ToBlocksMulVec

variable {m n l o α : Type*} [NonUnitalNonAssocSemiring α]

/-- The `Sum.inl` block of a matrix-vector product on sum index types. -/
public theorem mulVec_comp_inl [Fintype l] [Fintype o] (M : Matrix (m ⊕ n) (l ⊕ o) α)
    (v : l ⊕ o → α) :
    (M *ᵥ v) ∘ Sum.inl = M.toBlocks₁₁ *ᵥ (v ∘ Sum.inl) + M.toBlocks₁₂ *ᵥ (v ∘ Sum.inr) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks, fromBlocks_mulVec, Sum.elim_comp_inl]

/-- The `Sum.inr` block of a matrix-vector product on sum index types. -/
public theorem mulVec_comp_inr [Fintype l] [Fintype o] (M : Matrix (m ⊕ n) (l ⊕ o) α)
    (v : l ⊕ o → α) :
    (M *ᵥ v) ∘ Sum.inr = M.toBlocks₂₁ *ᵥ (v ∘ Sum.inl) + M.toBlocks₂₂ *ᵥ (v ∘ Sum.inr) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks, fromBlocks_mulVec, Sum.elim_comp_inr]

/-- For `v` vanishing on the second summand, `M *ᵥ v` restricted to the first summand is the
upper-left block of `M` applied to the restriction of `v`. -/
public theorem toBlocks₁₁_mulVec_comp_inl [Fintype l] [Fintype o] (M : Matrix (m ⊕ n) (l ⊕ o) α)
    {v : l ⊕ o → α} (hv : v ∘ Sum.inr = 0) :
    M.toBlocks₁₁ *ᵥ (v ∘ Sum.inl) = (M *ᵥ v) ∘ Sum.inl := by
  rw [mulVec_comp_inl, hv, mulVec_zero, add_zero]

/-- For `w` vanishing on the second summand, `w ᵥ* M` restricted to the first summand is the
restriction of `w` times the upper-left block of `M`. -/
public theorem vecMul_toBlocks₁₁_comp_inl [Fintype m] [Fintype n] (M : Matrix (m ⊕ n) (l ⊕ o) α)
    {w : m ⊕ n → α} (hw : w ∘ Sum.inr = 0) :
    (w ∘ Sum.inl) ᵥ* M.toBlocks₁₁ = (w ᵥ* M) ∘ Sum.inl := by
  have hw' (j : n) : w (Sum.inr j) = 0 := congrFun hw j
  funext j
  simp [vecMul, dotProduct, Fintype.sum_sum_type, hw', toBlocks₁₁]

/-- The pairing of two concatenated vectors through a block-diagonal matrix is the sum of the
pairings of their parts through the two diagonal blocks. -/
public theorem sumElim_dotProduct_fromBlocks_zero₁₂_zero₂₁_mulVec [Fintype m] [Fintype n]
    [Fintype l] [Fintype o] (A : Matrix m l α) (D : Matrix n o α) (u : m → α) (v : n → α)
    (x : l → α) (y : o → α) :
    Sum.elim u v ⬝ᵥ fromBlocks A 0 0 D *ᵥ Sum.elim x y = u ⬝ᵥ A *ᵥ x + v ⬝ᵥ D *ᵥ y := by
  simp [fromBlocks_mulVec]

/-- `fromBlocks A 0 0 D *ᵥ v` vanishes exactly when `A` kills the first part of `v` and `D` kills
the second. -/
public theorem fromBlocks_zero₁₂_zero₂₁_mulVec_eq_zero_iff [Fintype l] [Fintype o]
    (A : Matrix m l α) (D : Matrix n o α) (v : l ⊕ o → α) :
    fromBlocks A 0 0 D *ᵥ v = 0 ↔ A *ᵥ (v ∘ Sum.inl) = 0 ∧ D *ᵥ (v ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp

/-- The product `A diag(1, 0) B` applied to `w` keeps the first block of `B w`, discards the second
and applies `A`. For `B = A⁻¹` this is the projection onto the image of the first block of columns
of `A`. -/
public theorem mul_fromBlocks_one_zero_mul_mulVec {R k l m n : Type*} [Semiring R] [Fintype l]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix k (n ⊕ m) R) (B : Matrix (n ⊕ m) l R)
    (w : l → R) :
    (A * fromBlocks 1 0 0 0 * B) *ᵥ w = A *ᵥ Sum.elim ((B *ᵥ w) ∘ Sum.inl) 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, fromBlocks_mulVec]
  simp

end ToBlocksMulVec

/-- Taking a submatrix of `blockDiagonal' M` along `Sigma.map` in both coordinates, with the same
injective map on block labels, gives the block-diagonal matrix of the corresponding submatrices. -/
public theorem submatrix_blockDiagonal'_sigmaMap {o p α : Type*} {m n : o → Type*}
    {m' n' : p → Type*} [DecidableEq o] [DecidableEq p] [Zero α]
    (M : ∀ k, Matrix (m k) (n k) α) {f : p → o} (hf : Function.Injective f)
    (g : ∀ k, m' k → m (f k)) (h : ∀ k, n' k → n (f k)) :
    (blockDiagonal' M).submatrix (Sigma.map f g) (Sigma.map f h) =
      blockDiagonal' fun k ↦ (M (f k)).submatrix (g k) (h k) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [submatrix_apply, Sigma.map_mk]
  obtain rfl | hkl := eq_or_ne k l
  · simp
  · rw [blockDiagonal'_apply_ne _ _ _ (hf.ne hkl), blockDiagonal'_apply_ne _ _ _ hkl]

/-- Restricting to a finite set of indices grouped by block restricts each block separately. -/
public theorem submatrix_blockDiagonal'_sigmaPreimageEmbedding {o α : Type*} {m : o → Type*}
    [DecidableEq o] [Zero α] (M : ∀ k, Matrix (m k) (m k) α) (s : Finset (Σ k, m k)) :
    (blockDiagonal' M).submatrix s.sigmaPreimageEmbedding s.sigmaPreimageEmbedding =
      blockDiagonal' fun k : s.image Sigma.fst ↦ (M k.val).submatrix
        (Subtype.val : s.preimage (Sigma.mk k.val) sigma_mk_injective.injOn → m k.val)
        Subtype.val := by
  have he : ⇑s.sigmaPreimageEmbedding =
      Sigma.map Subtype.val (fun _ ↦ Subtype.val) := by
    funext x
    exact s.sigmaPreimageEmbedding_apply x
  rw [he]
  exact submatrix_blockDiagonal'_sigmaMap M Subtype.val_injective (fun _ ↦ Subtype.val)
    (fun _ ↦ Subtype.val)

/-- A block-diagonal matrix acts blockwise on vectors. -/
@[simp]
public theorem blockDiagonal_mulVec_apply {R m n o : Type*} [DecidableEq o]
    [NonUnitalNonAssocSemiring R] [Fintype n] [Fintype o]
    (M : o → Matrix m n R) (v : n × o → R) (i : m) (k : o) :
    (blockDiagonal M *ᵥ v) (i, k) = (M k *ᵥ fun j ↦ v (j, k)) i := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

section BlockDiagonal'MulVec

variable {o α : Type*} {m n : o → Type*} [Fintype o] [DecidableEq o] [∀ k, Fintype (m k)]
  [∀ k, Fintype (n k)] [NonUnitalNonAssocSemiring α]

/-- The pairing `u ⬝ᵥ (blockDiagonal' M *ᵥ v)` is the sum over the blocks `k` of the pairings of the
restrictions of `u` and `v` to block `k` through `M k`. -/
public theorem dotProduct_blockDiagonal'_mulVec (M : ∀ k, Matrix (m k) (n k) α)
    (u : (Σ k, m k) → α) (v : (Σ k, n k) → α) :
    u ⬝ᵥ (blockDiagonal' M *ᵥ v) = ∑ k, (fun i ↦ u ⟨k, i⟩) ⬝ᵥ (M k *ᵥ fun j ↦ v ⟨k, j⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma, blockDiagonal'_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  simp

/-- The quadratic form of a block diagonal is the sum of the quadratic forms on the
restrictions of the vector to the individual blocks. -/
public theorem star_dotProduct_blockDiagonal'_mulVec [Star α] (M : ∀ k, Matrix (m k) (m k) α)
    (x : (Σ k, m k) → α) :
    star x ⬝ᵥ (blockDiagonal' M *ᵥ x) =
      ∑ k, star (fun i ↦ x ⟨k, i⟩) ⬝ᵥ (M k *ᵥ fun i ↦ x ⟨k, i⟩) := by
  have hstar (k : o) : (fun i ↦ (star x) ⟨k, i⟩) = star fun i ↦ x ⟨k, i⟩ :=
    funext fun i ↦ by simp only [Pi.star_apply]
  simp only [dotProduct_blockDiagonal'_mulVec, hstar]

omit [∀ k, Fintype (m k)] in
/-- The entry `⟨k, i⟩` of `blockDiagonal' M *ᵥ v` is the entry `i` of `M k` applied to the
restriction of `v` to block `k`. -/
@[simp]
public theorem blockDiagonal'_mulVec_apply (M : ∀ k, Matrix (m k) (n k) α) (v : (Σ k, n k) → α)
    (k : o) (i : m k) : (blockDiagonal' M *ᵥ v) ⟨k, i⟩ = (M k *ᵥ fun j ↦ v ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply']
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  simp

omit [∀ k, Fintype (m k)] in
/-- `blockDiagonal' M *ᵥ v` vanishes exactly when each block `M k` kills the restriction of `v` to
block `k`. -/
public theorem blockDiagonal'_mulVec_eq_zero_iff (M : ∀ k, Matrix (m k) (n k) α)
    (v : (Σ k, n k) → α) :
    blockDiagonal' M *ᵥ v = 0 ↔ ∀ k, (M k *ᵥ fun j ↦ v ⟨k, j⟩) = 0 := by
  simp only [funext_iff, Sigma.forall, blockDiagonal'_mulVec_apply, Pi.zero_apply]

end BlockDiagonal'MulVec

section ToBlocksLinear

variable {n o l m R α : Type*}

/-- The upper-left block of a sum is the sum of the upper-left blocks. -/
@[simp]
public theorem toBlocks₁₁_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ := rfl

/-- The upper-right block of a sum is the sum of the upper-right blocks. -/
@[simp]
public theorem toBlocks₁₂_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ := rfl

/-- The lower-left block of a sum is the sum of the lower-left blocks. -/
@[simp]
public theorem toBlocks₂₁_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₂₁ = A.toBlocks₂₁ + B.toBlocks₂₁ := rfl

/-- The lower-right block of a sum is the sum of the lower-right blocks. -/
@[simp]
public theorem toBlocks₂₂_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₂₂ = A.toBlocks₂₂ + B.toBlocks₂₂ := rfl

/-- The upper-left block of a difference is the difference of the upper-left blocks. -/
@[simp]
public theorem toBlocks₁₁_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₁₁ = A.toBlocks₁₁ - B.toBlocks₁₁ := rfl

/-- The upper-right block of a difference is the difference of the upper-right blocks. -/
@[simp]
public theorem toBlocks₁₂_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₁₂ = A.toBlocks₁₂ - B.toBlocks₁₂ := rfl

/-- The lower-left block of a difference is the difference of the lower-left blocks. -/
@[simp]
public theorem toBlocks₂₁_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₂₁ = A.toBlocks₂₁ - B.toBlocks₂₁ := rfl

/-- The lower-right block of a difference is the difference of the lower-right blocks. -/
@[simp]
public theorem toBlocks₂₂_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₂₂ = A.toBlocks₂₂ - B.toBlocks₂₂ := rfl

/-- The upper-left block of a scalar multiple is the scalar multiple of the upper-left block. -/
@[simp]
public theorem toBlocks₁₁_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₁₁ = r • A.toBlocks₁₁ := rfl

/-- The upper-right block of a scalar multiple is the scalar multiple of the upper-right block. -/
@[simp]
public theorem toBlocks₁₂_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₁₂ = r • A.toBlocks₁₂ := rfl

/-- The lower-left block of a scalar multiple is the scalar multiple of the lower-left block. -/
@[simp]
public theorem toBlocks₂₁_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₂₁ = r • A.toBlocks₂₁ := rfl

/-- The lower-right block of a scalar multiple is the scalar multiple of the lower-right block. -/
@[simp]
public theorem toBlocks₂₂_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₂₂ = r • A.toBlocks₂₂ := rfl

end ToBlocksLinear

section ToBlocksOne

variable {n m α : Type*} [DecidableEq n] [DecidableEq m] [Zero α] [One α]

/-- The upper-left block of the identity matrix is the identity. -/
@[simp]
public theorem toBlocks₁₁_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toBlocks₁₁ = 1 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]

/-- The upper-right block of the identity matrix is zero. -/
@[simp]
public theorem toBlocks₁₂_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toBlocks₁₂ = 0 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]

/-- The lower-left block of the identity matrix is zero. -/
@[simp]
public theorem toBlocks₂₁_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toBlocks₂₁ = 0 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]

/-- The lower-right block of the identity matrix is the identity. -/
@[simp]
public theorem toBlocks₂₂_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toBlocks₂₂ = 1 := by
  rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]

end ToBlocksOne

section ToBlocksMap

variable {n o l m α β : Type*} (M : Matrix (n ⊕ o) (l ⊕ m) α) (f : α → β)

/-- The upper-left block of an entrywise image is the entrywise image of the upper-left block. -/
@[simp]
public theorem toBlocks₁₁_map : (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f :=
  (rfl)

/-- The upper-right block of an entrywise image is the entrywise image of the upper-right block. -/
@[simp]
public theorem toBlocks₁₂_map : (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f :=
  (rfl)

/-- The lower-left block of an entrywise image is the entrywise image of the lower-left block. -/
@[simp]
public theorem toBlocks₂₁_map : (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f :=
  (rfl)

/-- The lower-right block of an entrywise image is the entrywise image of the lower-right block. -/
@[simp]
public theorem toBlocks₂₂_map : (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f :=
  (rfl)

end ToBlocksMap

section SumFromBlocks

variable {n o l m α β : Type*} [Fintype n] [Fintype o] [Fintype l] [Fintype m] [DecidableEq n]
  [DecidableEq o] [DecidableEq l] [DecidableEq m] [Fintype α] [AddCommMonoid β]

/-- A sum over all block matrices is the iterated sum over their four blocks. -/
public theorem sum_fromBlocks (g : Matrix (n ⊕ o) (l ⊕ m) α → β) :
    ∑ x, g x = ∑ A, ∑ B, ∑ C, ∑ D, g (fromBlocks A B C D) := by
  let e : (Matrix n l α × Matrix n m α) × (Matrix o l α × Matrix o m α) ≃
      Matrix (n ⊕ o) (l ⊕ m) α :=
    { toFun t := fromBlocks t.1.1 t.1.2 t.2.1 t.2.2
      invFun x := ((x.toBlocks₁₁, x.toBlocks₁₂), (x.toBlocks₂₁, x.toBlocks₂₂))
      left_inv t := by simp
      right_inv := fromBlocks_toBlocks }
  rw [← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]

end SumFromBlocks

/-- The power of an upper two-block matrix, with its off-diagonal block given by the finite
convolution of the two diagonal-block powers. -/
public theorem fromBlocks_zero₂₁_pow {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix m n R)
    (D : Matrix n n R) (k : ℕ) :
    fromBlocks A B 0 D ^ k = fromBlocks (A ^ k)
      (∑ i ∈ Finset.range k, A ^ i * B * D ^ (k - 1 - i)) 0 (D ^ k) := by
  induction k with
  | zero =>
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ]
    congr 1
    rw [Matrix.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hidx : k - 1 - i + 1 = k - i := by
      have := Finset.mem_range.mp hi
      omega
    rw [Matrix.mul_assoc, ← pow_succ, hidx]

/-- An upper two-block matrix with nilpotent diagonal blocks is nilpotent: if `A ^ k = 0` and
`D ^ l = 0`, its power of exponent `k + l` vanishes, whatever its off-diagonal block. -/
public theorem fromBlocks_zero₂₁_pow_add_eq_zero {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {D : Matrix n n R}
    {k l : ℕ} (hA : A ^ k = 0) (hD : D ^ l = 0) (B : Matrix m n R) :
    fromBlocks A B 0 D ^ (k + l) = 0 := by
  rw [pow_add, fromBlocks_zero₂₁_pow, fromBlocks_zero₂₁_pow, hA, hD, fromBlocks_multiply]
  simp

/-- **Walks of nonzero weight in a block matrix with zero diagonal blocks alternate.** If every
step of `w` has nonzero weight in `fromBlocks 0 B C 0`, then each step switches between the blocks
`m` and `n`, so `w t` is in the block of `w 0` exactly when `t` is even. -/
public theorem isLeft_eq_iff_even_of_fromBlocks_zero₁₁_zero₂₂_ne_zero {m n α : Type*} [Zero α]
    {B : Matrix m n α} {C : Matrix n m α} {k : ℕ} {w : Fin (k + 1) → m ⊕ n}
    (hw : ∀ t : Fin k, fromBlocks 0 B C 0 (w t.castSucc) (w t.succ) ≠ 0) (t : Fin (k + 1)) :
    (w t).isLeft = (w 0).isLeft ↔ Even (t : ℕ) := by
  refine Fin.apply_eq_apply_zero_iff_even (b := fun t ↦ (w t).isLeft) (fun t ↦ ?_) t
  -- Reverting the weight hypothesis lets the case split on both endpoints rewrite it too.
  have ht := hw t
  revert ht
  rcases w t.castSucc with a | a <;> rcases w t.succ with b | b <;> simp

/-- `Matrix.blockDiagonal'` bundled as an `R`-algebra homomorphism on a finite dependent family of
square matrix algebras over an `R`-algebra `α`. -/
public def blockDiagonal'AlgHom {o : Type*} (m' : o → Type*) (R α : Type*) [DecidableEq o]
    [Fintype o] [∀ i, DecidableEq (m' i)] [∀ i, Fintype (m' i)] [CommSemiring R] [Semiring α]
    [Algebra R α] :
    (∀ i, Matrix (m' i) (m' i) α) →ₐ[R] Matrix (Σ i, m' i) (Σ i, m' i) α :=
  { blockDiagonal'RingHom m' α with
    toFun := blockDiagonal'
    commutes' _ := by simp [Algebra.algebraMap_eq_smul_one] }

/-- Applying `Matrix.blockDiagonal'AlgHom` yields `Matrix.blockDiagonal'`. -/
@[simp]
public theorem blockDiagonal'AlgHom_apply {o : Type*} {m' : o → Type*} {R α : Type*}
    [DecidableEq o] [Fintype o] [∀ i, DecidableEq (m' i)] [∀ i, Fintype (m' i)]
    [CommSemiring R] [Semiring α] [Algebra R α] (M : ∀ i, Matrix (m' i) (m' i) α) :
    blockDiagonal'AlgHom m' R α M = blockDiagonal' M :=
  (rfl)

/-- `Matrix.blockDiagonal'` bundled as an `R`-linear map. No finiteness is needed. -/
public def blockDiagonal'LinearMap {o : Type*} (m' n' : o → Type*) (R α : Type*) [DecidableEq o]
    [Semiring R] [AddCommMonoid α] [Module R α] :
    (∀ i, Matrix (m' i) (n' i) α) →ₗ[R] Matrix (Σ i, m' i) (Σ i, n' i) α :=
  { blockDiagonal'AddMonoidHom m' n' α with
    map_smul' := blockDiagonal'_smul }

/-- Applying `Matrix.blockDiagonal'LinearMap` yields `Matrix.blockDiagonal'`. -/
@[simp]
public theorem blockDiagonal'LinearMap_apply {o : Type*} {m' n' : o → Type*} {R α : Type*}
    [DecidableEq o] [Semiring R] [AddCommMonoid α] [Module R α] (M : ∀ i, Matrix (m' i) (n' i) α) :
    blockDiagonal'LinearMap m' n' R α M = blockDiagonal' M :=
  (rfl)

/-- A matrix unit placed in the block `i` is a matrix unit of the block-diagonal matrix. -/
@[simp]
public theorem blockDiagonal'_pi_single_single {o : Type*} [DecidableEq o] {m' n' : o → Type*}
    [∀ i, DecidableEq (m' i)] [∀ i, DecidableEq (n' i)] {α : Type*} [Zero α] (i : o) (a : m' i)
    (b : n' i) (c : α) :
    blockDiagonal' (Pi.single i (single a b c)) = single ⟨i, a⟩ ⟨i, b⟩ c := by
  ext ⟨j, x⟩ ⟨k, y⟩
  rcases eq_or_ne j i with rfl | hj
  · rcases eq_or_ne j k with rfl | hk
    · simp [single_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ hk, hk]
  · simp [blockDiagonal'_apply, hj, Ne.symm hj]

/-- **Diagonal matrices in the span of a block-diagonal family.** If a family
`s : M → Π i, M_{d i}(α)` spans `Π i, M_{d i}(α)` over `R`, then every diagonal matrix lies in the
span of the block-diagonal matrices `blockDiagonal' (s g)`: `blockDiagonal'` is `R`-linear, and it
sends the family of diagonal blocks of `diagonal v` to `diagonal v`. -/
public theorem diagonal_mem_span_range_blockDiagonal' {R α M o : Type*} [Semiring R]
    [AddCommMonoid α] [Module R α] [DecidableEq o] {d : o → Type*} [∀ i, DecidableEq (d i)]
    {s : M → Π i, Matrix (d i) (d i) α} (hs : Submodule.span R (Set.range s) = ⊤)
    (v : (Σ i, d i) → α) :
    diagonal v ∈ Submodule.span R (Set.range fun g ↦ blockDiagonal' (s g)) := by
  have h := Submodule.apply_mem_span_image_of_mem_span (blockDiagonal'LinearMap d d R α)
    (hs ▸ Submodule.mem_top (x := fun i ↦ diagonal fun x ↦ v ⟨i, x⟩))
  rw [← Set.range_comp] at h
  simpa [Function.comp_def] using h

/-- The block-diagonal ring homomorphism `(A, B) ↦ Matrix.fromBlocks A 0 0 B`. -/
public def fromBlocksRingHom (m n R : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [NonAssocSemiring R] :
    Matrix m m R × Matrix n n R →+* Matrix (m ⊕ n) (m ⊕ n) R where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp
  map_mul' p q := by simp [fromBlocks_multiply]
  map_zero' := by simp
  map_add' p q := by simp [fromBlocks_add]

/-- Applying `Matrix.fromBlocksRingHom` forms the block-diagonal matrix. -/
@[simp]
public theorem fromBlocksRingHom_apply {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (p : Matrix m m R × Matrix n n R) :
    fromBlocksRingHom m n R p = fromBlocks p.1 0 0 p.2 :=
  (rfl)

/-- The block-diagonal embedding `(x, y) ↦ fromBlocks x 0 0 y` of `Matrix l l α × Matrix m m α` into
`Matrix (l ⊕ m) (l ⊕ m) α`, as a non-unital `⋆`-algebra homomorphism. -/
public def fromBlocksNonUnitalStarAlgHom (R α l m : Type*) [Fintype l] [Fintype m]
    [Monoid R] [NonUnitalNonAssocSemiring α] [DistribMulAction R α] [StarAddMonoid α] :
    Matrix l l α × Matrix m m α →⋆ₙₐ[R] Matrix (l ⊕ m) (l ⊕ m) α where
  toFun p := fromBlocks p.1 0 0 p.2
  map_smul' c p := by simp [fromBlocks_smul]
  map_zero' := by simp
  map_add' p q := by simp [fromBlocks_add]
  map_mul' p q := by simp [fromBlocks_multiply]
  map_star' p := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose]

/-- Applying `Matrix.fromBlocksNonUnitalStarAlgHom` forms the block-diagonal matrix. -/
@[simp]
public theorem fromBlocksNonUnitalStarAlgHom_apply {R α l m : Type*} [Fintype l] [Fintype m]
    [Monoid R] [NonUnitalNonAssocSemiring α] [DistribMulAction R α] [StarAddMonoid α]
    (p : Matrix l l α × Matrix m m α) :
    fromBlocksNonUnitalStarAlgHom R α l m p = fromBlocks p.1 0 0 p.2 :=
  (rfl)

/-- The block-diagonal embedding is injective. -/
public theorem fromBlocksNonUnitalStarAlgHom_injective (R α l m : Type*) [Fintype l] [Fintype m]
    [Monoid R] [NonUnitalNonAssocSemiring α] [DistribMulAction R α] [StarAddMonoid α] :
    Function.Injective (fromBlocksNonUnitalStarAlgHom R α l m) := fun p q h ↦
  fromBlocks₁₁₂₂_injective 0 0 (by simpa only [fromBlocksNonUnitalStarAlgHom_apply] using h)

/-- The corner embedding `y ↦ fromBlocks y 0 0 0` of `Matrix l l α` into
`Matrix (l ⊕ m) (l ⊕ m) α`, as a non-unital `⋆`-algebra homomorphism. -/
public def fromBlocks₁₁NonUnitalStarAlgHom (R α l m : Type*) [Fintype l] [Fintype m]
    [Monoid R] [NonUnitalNonAssocSemiring α] [DistribMulAction R α] [StarAddMonoid α] :
    Matrix l l α →⋆ₙₐ[R] Matrix (l ⊕ m) (l ⊕ m) α :=
  (fromBlocksNonUnitalStarAlgHom R α l m).comp (NonUnitalStarAlgHom.inl R _ _)

/-- The corner embedding places a matrix in the top-left block. -/
@[simp]
public theorem fromBlocks₁₁NonUnitalStarAlgHom_apply {R α l m : Type*} [Fintype l] [Fintype m]
    [Monoid R] [NonUnitalNonAssocSemiring α] [DistribMulAction R α] [StarAddMonoid α]
    (y : Matrix l l α) : fromBlocks₁₁NonUnitalStarAlgHom R α l m y = fromBlocks y 0 0 0 := by
  simp [fromBlocks₁₁NonUnitalStarAlgHom]

end Matrix

namespace AlgHom

variable {A : Type*} [CommSemiring A] {R B : Type*} [Semiring R] [Algebra A R]
  [Semiring B] [Algebra A B]
  {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

/-- The **block-diagonal representation** `x ↦ diag(ρ₁ x, ρ₂ x)` of two matrix representations,
the direct sum of `ρ₁` and `ρ₂`. -/
public def fromBlocks (ρ₁ : R →ₐ[A] Matrix n₁ n₁ B) (ρ₂ : R →ₐ[A] Matrix n₂ n₂ B) :
    R →ₐ[A] Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) B where
  __ := (Matrix.fromBlocksRingHom n₁ n₂ B).comp (ρ₁.toRingHom.prod ρ₂.toRingHom)
  commutes' a := by
    simp [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

/-- Applying `AlgHom.fromBlocks` yields the block-diagonal matrix of the two values. -/
@[simp]
public theorem fromBlocks_apply (ρ₁ : R →ₐ[A] Matrix n₁ n₁ B) (ρ₂ : R →ₐ[A] Matrix n₂ n₂ B)
    (x : R) : ρ₁.fromBlocks ρ₂ x = Matrix.fromBlocks (ρ₁ x) 0 0 (ρ₂ x) :=
  (rfl)

end AlgHom

/-- The difference of the two products of block matrices, computed in each block. -/
public theorem Matrix.fromBlocks_mul_sub_mul {m n R : Type*} [Fintype m] [Fintype n]
    [AddCommMonoid R] [Sub R] [Mul R] (A E : Matrix m m R) (B F : Matrix m n R)
    (C G : Matrix n m R) (D H : Matrix n n R) :
    Matrix.fromBlocks A B C D * Matrix.fromBlocks E F G H -
        Matrix.fromBlocks E F G H * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (A * E + B * G - (E * A + F * C))
        (A * F + B * H - (E * B + F * D))
        (C * E + D * G - (G * A + H * C))
        (C * F + D * H - (G * B + H * D)) := by
  rw [Matrix.ext_iff_blocks]
  simp [Matrix.toBlocks₁₁_mul, Matrix.toBlocks₁₂_mul, Matrix.toBlocks₂₁_mul, Matrix.toBlocks₂₂_mul]

/-- A block-diagonal matrix `Matrix.fromBlocks e 0 0 f` is idempotent if and only if both diagonal
blocks are idempotent. -/
@[simp]
public theorem Matrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff {m n α : Type*} [Fintype m]
    [Fintype n] [NonUnitalNonAssocSemiring α] {e : Matrix m m α} {f : Matrix n n α} :
    IsIdempotentElem (Matrix.fromBlocks e 0 0 f) ↔ IsIdempotentElem e ∧ IsIdempotentElem f := by
  simp only [IsIdempotentElem, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.fromBlocks_inj, true_and]

/-- The block-diagonal matrix `Matrix.fromBlocks e 0 0 f` with idempotent diagonal blocks is
idempotent. -/
public theorem IsIdempotentElem.fromBlocks_zero₁₂_zero₂₁ {m n α : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring α] {e : Matrix m m α} {f : Matrix n n α}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    IsIdempotentElem (Matrix.fromBlocks e 0 0 f) :=
  Matrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff.2 ⟨he, hf⟩

/-- A block-diagonal matrix `Matrix.fromBlocks p 0 0 q` is a star projection if and only if both
diagonal blocks are star projections. -/
@[simp]
public theorem Matrix.isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff {m n α : Type*} [Fintype m]
    [Fintype n] [NonUnitalNonAssocSemiring α] [StarAddMonoid α] {p : Matrix m m α}
    {q : Matrix n n α} :
    IsStarProjection (Matrix.fromBlocks p 0 0 q) ↔ IsStarProjection p ∧ IsStarProjection q := by
  simp only [isStarProjection_iff, Matrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff,
    ← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_fromBlocks_iff,
    Matrix.conjTranspose_zero, true_and]
  exact and_and_and_comm

/-- The block-diagonal matrix `Matrix.fromBlocks p 0 0 q` with star projections as diagonal blocks
is a star projection. -/
public theorem IsStarProjection.fromBlocks_zero₁₂_zero₂₁ {m n α : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring α] [StarAddMonoid α] {p : Matrix m m α} {q : Matrix n n α}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (Matrix.fromBlocks p 0 0 q) :=
  Matrix.isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff.2 ⟨hp, hq⟩

/-- The block matrix `diag(1, 0) = Matrix.fromBlocks 1 0 0 0` is a star projection. -/
public theorem IsStarProjection.fromBlocks_one_zero {m n α : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [NonAssocSemiring α] [StarRing α] :
    IsStarProjection (Matrix.fromBlocks (1 : Matrix m m α) 0 0 (0 : Matrix n n α)) :=
  (IsStarProjection.one _).fromBlocks_zero₁₂_zero₂₁ (.zero _)

section MurrayVonNeumann

/-- If `a * b = e`, `b * a = f`, `e * a = a` and `b * e = b`, then the block matrix
`!![1 - e, a; b, 1 - f]` is an involution. -/
public theorem Matrix.fromBlocks_one_sub_mul_self_of_mul_eq {m n α : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring α] {e : Matrix m m α} {f : Matrix n n α}
    {a : Matrix m n α} {b : Matrix n m α} (hab : a * b = e) (hba : b * a = f)
    (hea : e * a = a) (hbe : b * e = b) :
    Matrix.fromBlocks (1 - e) a b (1 - f) * Matrix.fromBlocks (1 - e) a b (1 - f) = 1 := by
  have haf : a * f = a := by rw [← hba, ← Matrix.mul_assoc, hab, hea]
  have hfb : f * b = b := by rw [← hba, Matrix.mul_assoc, hab, hbe]
  have hee : e * e = e := by nth_rw 1 [← hab]; rw [Matrix.mul_assoc, hbe, hab]
  have hff : f * f = f := by nth_rw 1 [← hba]; rw [Matrix.mul_assoc, haf, hba]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hab, hba, hea, hbe,
    haf, hfb, hee, hff, sub_self, sub_zero, add_zero, sub_add_cancel,
    add_sub_cancel]

/-- If `e` is idempotent and `b * e = b`, then the left-associated sandwich product
`(W * (e ⊕ 0)) * W` with `W = !![1 - e, a; b, g]` gives `0 ⊕ (b * a)` for any `a` and lower-right
block `g`. Over an associative ring, when `a * b = e`, `b * a = f`, `e * a = a`, and `g = 1 - f`,
`W` is an involution by `Matrix.fromBlocks_one_sub_mul_self_of_mul_eq`, so this sandwich product
conjugates `e ⊕ 0` to `0 ⊕ f`. -/
public theorem IsIdempotentElem.fromBlocks_one_sub_mul_fromBlocks_mul_fromBlocks_one_sub
    {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [NonAssocRing α] {e : Matrix m m α}
    {a : Matrix m n α} {b : Matrix n m α} {g : Matrix n n α}
    (he : IsIdempotentElem e) (hbe : b * e = b) :
    Matrix.fromBlocks (1 - e) a b g * Matrix.fromBlocks e 0 0 0 *
        Matrix.fromBlocks (1 - e) a b g =
      Matrix.fromBlocks 0 0 0 (b * a) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, he.eq, hbe, sub_self, add_zero]

end MurrayVonNeumann

namespace TauCeti

section SumHeight

open Finset

variable {X X' A : Type*}

/-- The height on `X ⊕ X'` of two heights on `X` and `X'`, that of `X'` shifted above that of
`X`. -/
public def sumHeight [Fintype X] (h : X → ℕ) (h' : X' → ℕ) : X ⊕ X' → ℕ :=
  Sum.elim h fun y => univ.sup h + 1 + h' y

/-- On `X`, `sumHeight h h'` is `h`. -/
@[simp]
public theorem sumHeight_inl [Fintype X] (h : X → ℕ) (h' : X' → ℕ) (x : X) :
    sumHeight h h' (.inl x) = h x :=
  (rfl)

/-- On `X'`, `sumHeight h h'` is `h'` shifted above the largest value of `h`. -/
@[simp]
public theorem sumHeight_inr [Fintype X] (h : X → ℕ) (h' : X' → ℕ) (y : X') :
    sumHeight h h' (.inr y) = univ.sup h + 1 + h' y :=
  (rfl)

/-- The largest value of `sumHeight h h'` is at most the sum of the largest heights plus one. -/
public theorem univ_sup_sumHeight_le [Fintype X] [Fintype X'] (h : X → ℕ) (h' : X' → ℕ) :
    univ.sup (sumHeight h h') ≤ univ.sup h + univ.sup h' + 1 :=
  Finset.sup_le fun a _ => by
    rcases a with x | y
    · have := le_sup (f := h) (mem_univ x)
      rw [sumHeight_inl]
      omega
    · have := le_sup (f := h') (mem_univ y)
      rw [sumHeight_inr]
      omega

/-- A block upper-triangular matrix `fromBlocks D G 0 D'` increases `sumHeight h h'` along its
nonzero entries when `D` and `D'` increase `h` and `h'`. -/
public theorem sumHeight_lt_of_fromBlocks [Fintype X] [Zero A] {D : Matrix X X A}
    {D' : Matrix X' X' A} (h : X → ℕ) (hD : ∀ x y, D x y ≠ 0 → h x < h y) (h' : X' → ℕ)
    (hD' : ∀ x y, D' x y ≠ 0 → h' x < h' y) (G : Matrix X X' A) {a b : X ⊕ X'}
    (hab : Matrix.fromBlocks D G 0 D' a b ≠ 0) :
    sumHeight h h' a < sumHeight h h' b := by
  rcases a with x | x <;> rcases b with y | y <;>
    simp only [sumHeight_inl, sumHeight_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] at hab ⊢
  · exact hD x y hab
  · have := le_sup (f := h) (mem_univ x); omega
  · simp at hab
  · have := hD' x y hab; omega

end SumHeight

end TauCeti

namespace Matrix

variable {α l m n p : Type*}

/-- The first block of columns of `M` is `fromRows B C` exactly when the left blocks of `M` are
`B` (upper) and `C` (lower). -/
public theorem toCols₁_eq_fromRows_iff {M : Matrix (m ⊕ n) (l ⊕ p) α} {B : Matrix m l α}
    {C : Matrix n l α} : M.toCols₁ = fromRows B C ↔ M.toBlocks₁₁ = B ∧ M.toBlocks₂₁ = C := by
  have hM : M.toCols₁ = fromRows M.toBlocks₁₁ M.toBlocks₂₁ := by ext (i | i) j <;> rfl
  rw [hM, fromRows_ext_iff]

/-- The last block of columns of `M` is `fromRows B C` exactly when the right blocks of `M` are
`B` (upper) and `C` (lower). -/
public theorem toCols₂_eq_fromRows_iff {M : Matrix (m ⊕ n) (l ⊕ p) α} {B : Matrix m p α}
    {C : Matrix n p α} : M.toCols₂ = fromRows B C ↔ M.toBlocks₁₂ = B ∧ M.toBlocks₂₂ = C := by
  have hM : M.toCols₂ = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by ext (i | i) j <;> rfl
  rw [hM, fromRows_ext_iff]

section ColsOne

variable {n m α : Type*} [DecidableEq n] [DecidableEq m] [Zero α] [One α]

/-- The first columns of the identity matrix are the identity above zero. -/
@[simp]
public theorem toCols₁_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toCols₁ = fromRows 1 0 :=
  toCols₁_eq_fromRows_iff.2 ⟨toBlocks₁₁_one, toBlocks₂₁_one⟩

/-- The last columns of the identity matrix are zero above the identity. -/
@[simp]
public theorem toCols₂_one : (1 : Matrix (n ⊕ m) (n ⊕ m) α).toCols₂ = fromRows 0 1 :=
  toCols₂_eq_fromRows_iff.2 ⟨toBlocks₁₂_one, toBlocks₂₂_one⟩

end ColsOne

section ColsMulFromBlocks

variable {o R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R] [Mul R]

/-- The first columns of `X * fromBlocks A B C D` are `X₁ * A + X₂ * C`, where `X₁` and `X₂` are the
first and last columns of `X`. -/
public theorem toCols₁_mul_fromBlocks (X : Matrix o (m ⊕ n) R) (A : Matrix m l R)
    (B : Matrix m p R) (C : Matrix n l R) (D : Matrix n p R) :
    (X * fromBlocks A B C D).toCols₁ = X.toCols₁ * A + X.toCols₂ * C := by
  rw [toCols₁_mul, mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toRows₁_toCols₁, toRows₂_toCols₁, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]

/-- The last columns of `X * fromBlocks A B C D` are `X₁ * B + X₂ * D`, where `X₁` and `X₂` are the
first and last columns of `X`. -/
public theorem toCols₂_mul_fromBlocks (X : Matrix o (m ⊕ n) R) (A : Matrix m l R)
    (B : Matrix m p R) (C : Matrix n l R) (D : Matrix n p R) :
    (X * fromBlocks A B C D).toCols₂ = X.toCols₁ * B + X.toCols₂ * D := by
  rw [toCols₂_mul, mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toRows₁_toCols₂, toRows₂_toCols₂, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]

/-- The first rows of `fromBlocks A B C D * X` are `A * X₁ + B * X₂`, where `X₁` and `X₂` are the
first and last rows of `X`. -/
public theorem toRows₁_fromBlocks_mul (A : Matrix l m R) (B : Matrix l n R) (C : Matrix p m R)
    (D : Matrix p n R) (X : Matrix (m ⊕ n) o R) :
    (fromBlocks A B C D * X).toRows₁ = A * X.toRows₁ + B * X.toRows₂ := by
  rw [toRows₁_mul, mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₁, toCols₂_toRows₁, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]

/-- The last rows of `fromBlocks A B C D * X` are `C * X₁ + D * X₂`, where `X₁` and `X₂` are the
first and last rows of `X`. -/
public theorem toRows₂_fromBlocks_mul (A : Matrix l m R) (B : Matrix l n R) (C : Matrix p m R)
    (D : Matrix p n R) (X : Matrix (m ⊕ n) o R) :
    (fromBlocks A B C D * X).toRows₂ = C * X.toRows₁ + D * X.toRows₂ := by
  rw [toRows₂_mul, mul_eq_toCols₁_mul_toRows₁_add_toCols₂_mul_toRows₂,
    toCols₁_toRows₂, toCols₂_toRows₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]

end ColsMulFromBlocks

section ConjTranspose

variable {o : Type*} [Star α] (M : Matrix o (m ⊕ n) α)

/-- The first rows of a conjugate transpose are the conjugate transpose of the first columns. -/
@[simp]
public theorem toRows₁_conjTranspose : Mᴴ.toRows₁ = M.toCols₁ᴴ := rfl

/-- The last rows of a conjugate transpose are the conjugate transpose of the last columns. -/
@[simp]
public theorem toRows₂_conjTranspose : Mᴴ.toRows₂ = M.toCols₂ᴴ := rfl

end ConjTranspose

section ToBlocksTranspose

variable (M : Matrix (m ⊕ n) (l ⊕ p) α)

/-! The blocks of a transpose are the transposes of the blocks, with the off-diagonal blocks
swapped. -/

@[simp]
public theorem toBlocks₁₁_transpose : Mᵀ.toBlocks₁₁ = M.toBlocks₁₁ᵀ := rfl

@[simp]
public theorem toBlocks₁₂_transpose : Mᵀ.toBlocks₁₂ = M.toBlocks₂₁ᵀ := rfl

@[simp]
public theorem toBlocks₂₁_transpose : Mᵀ.toBlocks₂₁ = M.toBlocks₁₂ᵀ := rfl

@[simp]
public theorem toBlocks₂₂_transpose : Mᵀ.toBlocks₂₂ = M.toBlocks₂₂ᵀ := rfl

end ToBlocksTranspose

/-- The leading block of a skew-symmetric block matrix is skew-symmetric. -/
public theorem transpose_toBlocks₁₁_of_transpose_eq_neg {ι κ R : Type*} [Neg R]
    {x : Matrix (ι ⊕ κ) (ι ⊕ κ) R} (hx : xᵀ = -x) : x.toBlocks₁₁ᵀ = -x.toBlocks₁₁ := by
  rw [← toBlocks₁₁_transpose, hx]
  ext i j
  simp [toBlocks₁₁]

/-- The skew-hermitian matrix `M - Mᴴ` of a block matrix `M` has `M₁₁ - M₁₁ᴴ` and `M₂₂ - M₂₂ᴴ` on
the diagonal, and `M₁₂ - M₂₁ᴴ` and the negative of its conjugate transpose off the diagonal. -/
public theorem sub_conjTranspose_eq_fromBlocks {m n α : Type*} [AddGroup α] [StarAddMonoid α]
    (M : Matrix (m ⊕ n) (m ⊕ n) α) :
    M - Mᴴ = fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₁ᴴ) (-(M.toBlocks₂₁ᴴ - M.toBlocks₁₂))
      (M.toBlocks₂₁ᴴ - M.toBlocks₁₂)ᴴ (M.toBlocks₂₂ - M.toBlocks₂₂ᴴ) := by
  ext (i | i) (k | k) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

section FromBlocksOne

variable {R : Type*} [Zero R] [One R] {q M n : ℕ}

/-- The `(q + M) × (q + n)` block-diagonal matrix `diag(1_q, y)`. -/
public def fromBlocksOne (q : ℕ) (y : Matrix (Fin M) (Fin n) R) :
    Matrix (Fin (q + M)) (Fin (q + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 y)

/-- Defining equation of `Matrix.fromBlocksOne` as a reindexed `Matrix.fromBlocks`. -/
public theorem fromBlocksOne_def (q : ℕ) (y : Matrix (Fin M) (Fin n) R) :
    fromBlocksOne q y =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) R) 0 0 y) :=
  (rfl)

@[simp]
public theorem fromBlocksOne_castAdd_castAdd (y : Matrix (Fin M) (Fin n) R) (a b : Fin q) :
    fromBlocksOne q y (Fin.castAdd M a) (Fin.castAdd n b) = (1 : Matrix (Fin q) (Fin q) R) a b := by
  simp [fromBlocksOne, ← finSumFinEquiv_apply_left]

@[simp]
public theorem fromBlocksOne_castAdd_natAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin q) (b : Fin n) :
    fromBlocksOne q y (Fin.castAdd M a) (Fin.natAdd q b) = 0 := by
  simp [fromBlocksOne, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[simp]
public theorem fromBlocksOne_natAdd_castAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin M) (b : Fin q) :
    fromBlocksOne q y (Fin.natAdd q a) (Fin.castAdd n b) = 0 := by
  simp [fromBlocksOne, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[simp]
public theorem fromBlocksOne_natAdd_natAdd (y : Matrix (Fin M) (Fin n) R) (a : Fin M) (b : Fin n) :
    fromBlocksOne q y (Fin.natAdd q a) (Fin.natAdd q b) = y a b := by
  simp [fromBlocksOne, ← finSumFinEquiv_apply_right]

/-- In the first `q` columns, `fromBlocksOne q y` equals the identity block padded with zeros. -/
public theorem fromBlocksOne_apply_castAdd (y : Matrix (Fin M) (Fin n) R)
    (i : Fin (q + M)) (b : Fin q) :
    fromBlocksOne q y i (Fin.castAdd n b) = if i = Fin.castAdd M b then 1 else 0 := by
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp [Matrix.one_apply, Fin.castAdd_inj]
  · have hne : Fin.natAdd q a ≠ Fin.castAdd M b := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [hne]

end FromBlocksOne

/-- A matrix on `Fin (1 + 1)`, read on `Fin 1 ⊕ Fin 1` through `finSumFinEquiv`, is the block
matrix of its four entries. -/
public theorem reindex_finSumFinEquiv_symm_eq_fromBlocks_fin_one {α : Type*} [Semiring α]
    (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) α) :
    reindex finSumFinEquiv.symm finSumFinEquiv.symm M =
      fromBlocks (scalar (Fin 1) (M 0 0)) (scalar (Fin 1) (M 0 1)) (scalar (Fin 1) (M 1 0))
        (scalar (Fin 1) (M 1 1)) := by
  ext (i | i) (j | j) <;>
    simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right] <;>
    simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]

section SchurFactorization

section OneSided

variable {m n p q R : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  [NonAssocRing R]

/-- **Right elimination through a generalized Schur complement.** If `A U = B`, then
`[[A, B], [C, D]]` is `[[A, 0], [C, D - C U]]` times `[[1, U], [0, 1]]`. Only the column indices
`p` and `q` are finite. -/
public theorem fromBlocks_eq_fromBlocks_zero₁₂_mul (A : Matrix m p R) {B : Matrix m q R}
    (C : Matrix n p R) (D : Matrix n q R) {U : Matrix p q R} (hU : A * U = B) :
    fromBlocks A B C D = fromBlocks A 0 C (D - C * U) * fromBlocks 1 U 0 1 := by
  subst hU
  simp [fromBlocks_multiply]

end OneSided

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-- **Factorization through a generalized Schur complement.** If `A U = B` and `L A = C`, then
`[[A, B], [C, D]]` factors in left-associated order as `(L_block * X) * U_block`, where
`L_block = [[1, 0], [L, 1]]`, `X = [[A, 0], [0, D - C U]]`, and `U_block = [[1, U], [0, 1]]`.
Over a commutative ring, for square invertible `A`, setting `L = C * ⅟A` and `U = ⅟A * B` and
reassociating the Schur complement `D - C * (⅟A * B) = D - C * ⅟A * B` recovers Mathlib's
`Matrix.fromBlocks_eq_of_invertible₁₁`. -/
public theorem fromBlocks_eq_mul_fromBlocks_zero_mul [NonAssocRing R]
    (A : Matrix m p R) {B : Matrix m q R} {C : Matrix n p R} (D : Matrix n q R)
    {L : Matrix n m R} {U : Matrix p q R} (hU : A * U = B) (hL : L * A = C) :
    fromBlocks A B C D =
      fromBlocks 1 0 L 1 * fromBlocks A 0 0 (D - C * U) * fromBlocks 1 U 0 1 := by
  rw [fromBlocks_eq_fromBlocks_zero₁₂_mul A C D hU]
  subst hL
  simp [fromBlocks_multiply]

/-- If `A` is symmetric and `A U = B`, then `[[A, B], [Bᵀ, D]]` factors in left-associated order
as `(P * X) * Pᵀ` with `P = [[1, 0], [Uᵀ, 1]]` and `X = [[A, 0], [0, D - Bᵀ U]]`. Over an
associative commutative ring, `Bᵀ * U` is symmetric (hence `X` is symmetric when `D` is), so this
is an ordinary congruence. -/
public theorem fromBlocks_eq_mul_mul_transpose [NonAssocCommRing R]
    (A : Matrix m m R) {B : Matrix m n R} (D : Matrix n n R) {U : Matrix m n R}
    (hA : Aᵀ = A) (hU : A * U = B) :
    fromBlocks A B Bᵀ D =
      fromBlocks 1 0 Uᵀ 1 * fromBlocks A 0 0 (D - Bᵀ * U) * (fromBlocks 1 0 Uᵀ 1)ᵀ := by
  have hL : Uᵀ * A = Bᵀ := by rw [← hU, Matrix.transpose_mul, hA]
  rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_one, transpose_transpose,
    ← fromBlocks_eq_mul_fromBlocks_zero_mul A D hU hL]

end SchurFactorization

end Matrix

namespace Matrix

/-- **The block exchange moves each block to the opposite corner.** Relabelling the rows and the
columns of `(A B; C D)`, indexed by `Fin (m + n)` and `Fin (p + q)`, by the block exchanges gives
`(D C; B A)`, with no transpose of the blocks. This is the `Fin (m + n)` form of Mathlib's
`Matrix.fromBlocks_submatrix_sum_swap_sum_swap`. -/
public theorem reindex_fromBlocks_submatrix_finAddFlip_finAddFlip {R : Type*} {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin m) (Fin q) R) (C : Matrix (Fin n) (Fin p) R)
    (D : Matrix (Fin n) (Fin q) R) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)).submatrix finAddFlip finAddFlip =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks D C B A) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

section BlockDiagonal

variable {κ R m l : Type*} [Fintype κ] [DecidableEq κ] {r s t : κ → Type*}
  [∀ i, Fintype (r i)] [NonUnitalNonAssocSemiring R]

/-- Right multiplication by a block diagonal matrix acts on each block column. -/
public theorem submatrix_mul_blockDiagonal' (X : Matrix m (Σ i, r i) R)
    (D : ∀ i, Matrix (r i) (t i) R) (f : l → m) (j : κ) :
    (X * blockDiagonal' D).submatrix f (Sigma.mk j) =
      X.submatrix f (Sigma.mk j) * D j := by
  ext a b
  rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [blockDiagonal'_apply_ne D _ _ hk])]
  simp only [Matrix.mul_apply, submatrix_apply, blockDiagonal'_apply_eq]

/-- Left multiplication by a block diagonal matrix acts on each block row. -/
public theorem submatrix_blockDiagonal'_mul (D : ∀ i, Matrix (s i) (r i) R)
    (X : Matrix (Σ i, r i) m R) (i : κ) (g : l → m) :
    (blockDiagonal' D * X).submatrix (Sigma.mk i) g =
      D i * X.submatrix (Sigma.mk i) g := by
  ext a b
  rw [submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [blockDiagonal'_apply_ne D _ _ (Ne.symm hk)])]
  simp only [Matrix.mul_apply, submatrix_apply, blockDiagonal'_apply_eq]

end BlockDiagonal

end Matrix
