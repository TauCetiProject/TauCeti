/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Congruences of block matrices

Multiplying a block diagonal matrix by a stack of row blocks multiplies each row block
separately. The form of the block diagonal matrix on two stacks, and in particular the congruence
by one stack, then sums the forms of the individual blocks.
The results cover both a pair assembled with `Matrix.fromRows` and an indexed family
assembled with `Matrix.rowStack`.

Congruence by a block diagonal matrix `diag(x, 1)` acts on the first block of a block diagonal
Gram matrix only: if the columns `F` have the Gram matrix `diag(J, B₀)` and `xᴴ J x = S`, then
the columns `F diag(x, 1)` have the Gram matrix `diag(S, B₀)`
(`Matrix.conjTranspose_mul_fromBlocks_mul_mul_fromBlocks`).

For a hermitian form, the columns `(P | Y)` have the Gram matrix `diag(A, D)` exactly when `P` and
`Y` have the Gram matrices `A` and `D` and are orthogonal
(`Matrix.IsHermitian.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff`).

The congruence `M J Mᵀ` of the canonical skew-symmetric matrix `J` by a block matrix `M` has the
blocks of `Matrix.fromBlocks_mul_J_mul_transpose`.
-/

public section

namespace Matrix

/-- The form of a two-block diagonal matrix on two stacked pairs is the sum of the forms of the
blocks: `(V; W)ᴴ diag(A, B) (V'; W') = Vᴴ A V' + Wᴴ B W'`. For `V' = V` and `W' = W`, congruence by
a stacked pair adds the two congruences. -/
theorem conjTranspose_fromRows_mul_fromBlocks_mul_fromRows {R m n j j' : Type*}
    [NonUnitalNonAssocSemiring R] [Star R] [Fintype m] [Fintype n]
    (V : Matrix m j R) (W : Matrix n j R) (A : Matrix m m R) (B : Matrix n n R)
    (V' : Matrix m j' R) (W' : Matrix n j' R) :
    (fromRows V W)ᴴ * fromBlocks A 0 0 B * fromRows V' W' = Vᴴ * A * V' + Wᴴ * B * W' := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Columns `F` with the Gram matrix `diag(J, B₀)` for `B`, multiplied on the right by `diag(x, 1)`
for a matrix `x` with `xᴴ J x = S`, have the Gram matrix `diag(S, B₀)`. -/
theorem conjTranspose_mul_fromBlocks_mul_mul_fromBlocks {R m q n : Type*} [CommSemiring R]
    [StarRing R] [Fintype m] [Fintype q] [Fintype n] [DecidableEq n] {B : Matrix m m R}
    {F : Matrix m (q ⊕ n) R} {J S x : Matrix q q R} {B₀ : Matrix n n R}
    (hF : Fᴴ * B * F = fromBlocks J 0 0 B₀) (hx : xᴴ * J * x = S) :
    (F * fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      fromBlocks S 0 0 B₀ := by
  have h : (F * fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      (fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * (Fᴴ * B * F) * fromBlocks x 0 0 1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hF, fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, hx]

/-- Two families of columns `P` and `Y` together have the block diagonal Gram matrix `A ⊕ D` for a
Hermitian form `G` exactly when they have the Gram matrices `A` and `D` and are orthogonal. -/
theorem IsHermitian.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff
    {m k n R : Type*} [Fintype m] [Semiring R] [StarRing R] {G : Matrix m m R}
    (hG : G.IsHermitian) {P : Matrix m k R} {Y : Matrix m n R} {A : Matrix k k R}
    {D : Matrix n n R} :
    (fromCols P Y)ᴴ * G * fromCols P Y = Matrix.fromBlocks A 0 0 D ↔
      Pᴴ * G * P = A ∧ Yᴴ * G * Y = D ∧ (Pᴴ * G) * Y = 0 := by
  rw [hG.conjTranspose_fromCols_mul_mul_fromCols, fromBlocks_inj, conjTranspose_eq_zero]
  tauto

/-- **The canonical skew-symmetric matrix under congruence by a block matrix.** In terms of the
blocks of `M = [[A, B], [C, D]]`, the matrix `M J Mᵀ` is
`[[B Aᵀ - A Bᵀ, B Cᵀ - A Dᵀ], [D Aᵀ - C Bᵀ, D Cᵀ - C Dᵀ]]`. -/
theorem fromBlocks_mul_J_mul_transpose {l m n R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (A B : Matrix m l R) (C D : Matrix n l R) :
    fromBlocks A B C D * J l R * (fromBlocks A B C D)ᵀ =
      fromBlocks (B * Aᵀ - A * Bᵀ) (B * Cᵀ - A * Dᵀ) (D * Aᵀ - C * Bᵀ) (D * Cᵀ - C * Dᵀ) := by
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [sub_eq_add_neg]

variable {R m n k ι : Type*}

/-- Stack a family of matrices with common row and column types into a matrix with rows
indexed by pairs of a row and a family index. -/
def rowStack (K : ι → Matrix m n R) : Matrix (m × ι) n R :=
  of fun p j ↦ K p.2 p.1 j

/-- An entry of a row stack is the corresponding entry of the selected row block. -/
@[simp]
theorem rowStack_apply (K : ι → Matrix m n R) (p : m × ι) (j : n) :
    rowStack K p j = K p.2 p.1 j :=
  (rfl)

/-- Right multiplication of a row stack multiplies every row block by the same matrix. -/
@[simp]
theorem rowStack_mul [AddCommMonoid R] [Mul R] [Fintype n]
    (K : ι → Matrix m n R) (B : Matrix n k R) :
    rowStack K * B = rowStack (fun j ↦ K j * B) := by
  ext i j
  simp only [Matrix.mul_apply, rowStack_apply]

/-- Left multiplication by a block diagonal matrix acts on each row block separately. -/
@[simp]
theorem blockDiagonal_mul_rowStack [NonUnitalNonAssocSemiring R]
    [Fintype k] [Fintype ι] [DecidableEq ι] (A : ι → Matrix m k R) (K : ι → Matrix k n R) :
    blockDiagonal A * rowStack K = rowStack (fun j ↦ A j * K j) := by
  ext ⟨i, a⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, rowStack_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The product of the conjugate transpose of one row stack with another sums the
products of the corresponding blocks. -/
theorem conjTranspose_rowStack_mul_rowStack [AddCommMonoid R] [Mul R] [Star R]
    [Fintype m] [Fintype ι] (K : ι → Matrix m n R) (L : ι → Matrix m k R) :
    (rowStack K)ᴴ * rowStack L = ∑ j, (K j)ᴴ * L j := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    rowStack_apply]
  rw [Finset.sum_comm]

/-- Congruence of a block diagonal matrix by a row stack sums the blockwise congruences. -/
theorem conjTranspose_rowStack_mul_blockDiagonal_mul_rowStack [NonUnitalSemiring R] [Star R]
    [Fintype m] [Fintype ι] [DecidableEq ι] (K : ι → Matrix m n R) (A : ι → Matrix m m R) :
    (rowStack K)ᴴ * blockDiagonal A * rowStack K = ∑ j, (K j)ᴴ * A j * K j := by
  simp only [Matrix.mul_assoc, blockDiagonal_mul_rowStack, conjTranspose_rowStack_mul_rowStack]

end Matrix
