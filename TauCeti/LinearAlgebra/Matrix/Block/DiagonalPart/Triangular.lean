/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart

/-!
# The block diagonal part of a block triangular matrix

For a ranking `b` of the indices, `Matrix.blockDiagonalPart` replaces the entries of a matrix
outside the diagonal blocks by zero. On block triangular matrices this is multiplicative and unital,
and for a finer ranking `b'` it can be done in two steps, first for `b` and then for `b'`. These are
the facts behind the projection of a parabolic subgroup of the general linear group onto its Levi
subgroup.

## Main results

* `Matrix.blockDiagonalPart_one`: the identity matrix is its own block diagonal part.
* `Matrix.blockDiagonalPart_blockDiagonalPart`: the block diagonal part in two steps.
* `Matrix.BlockTriangular.blockDiagonalPart_mul`: on block triangular matrices, taking the block
  diagonal part is multiplicative.
-/

public section

namespace Matrix

variable {m S α : Type*}

/-- The identity matrix is its own block diagonal part. -/
@[simp]
theorem blockDiagonalPart_one [Zero S] [One S] [DecidableEq m] [DecidableEq α] (b : m → α) :
    (1 : Matrix m m S).blockDiagonalPart b = 1 :=
  blockDiagonalPart_eq_self fun _ _ h ↦ one_apply_ne (ne_of_apply_ne b h)

/-- If indices of equal rank for `b'` have equal rank for `b`, taking the block diagonal part for
`b` does not change the block diagonal part for `b'`. -/
theorem blockDiagonalPart_blockDiagonalPart [Zero S] {β : Type*} [DecidableEq α] [DecidableEq β]
    {b : m → α} {b' : m → β} (h : ∀ i j, b' i = b' j → b i = b j) (M : Matrix m m S) :
    (M.blockDiagonalPart b).blockDiagonalPart b' = M.blockDiagonalPart b' := by
  ext i j
  by_cases hij : b' i = b' j
  · simp [hij, h i j hij]
  · simp [hij]

/-- On block triangular matrices, taking the block diagonal part is multiplicative. -/
theorem BlockTriangular.blockDiagonalPart_mul [Fintype m] [NonUnitalNonAssocSemiring S]
    [LinearOrder α] {b : m → α} {A B : Matrix m m S} (hA : A.BlockTriangular b)
    (hB : B.BlockTriangular b) :
    (A * B).blockDiagonalPart b = A.blockDiagonalPart b * B.blockDiagonalPart b := by
  ext i j
  rw [blockDiagonalPart_apply, Matrix.mul_apply, Matrix.mul_apply]
  split_ifs with hij
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (b i) (b k) with h | h | h
    · simp [hB (hij ▸ h), h.ne]
    · simp [h, h ▸ hij]
    · simp [hA h, h.ne']
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases h : b i = b k
    · simp [← h, hij]
    · simp [h]

end Matrix
