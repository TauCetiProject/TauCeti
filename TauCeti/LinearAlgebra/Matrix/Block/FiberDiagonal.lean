/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block diagonal matrices on the fibres of a labelling

Let the rows of a matrix be labelled by `b : m → α` and its columns by `c : n → α`. A family of
matrices `M a`, with rows in the fibre of `b` over `a` and columns in the fibre of `c` over `a`,
gives a block diagonal matrix with rows `m` and columns `n`: it is `Matrix.blockDiagonal' M`
reindexed along `Equiv.sigmaFiberEquiv`. These matrices are multiplied block by block. The type of
labels may be infinite, unlike in `Matrix.blockDiagonal'_mul`.

Which matrices have this form is `Matrix.reindex_blockDiagonal'_toBlock_eq_iff`.

## Main results

* `Matrix.reindex_blockDiagonal'_apply_ne`: the entries between different labels vanish.
* `Matrix.reindex_blockDiagonal'_mul`: the product is formed block by block.
-/

public section

namespace Matrix

variable {m n p α S : Type*} [DecidableEq α] {b : m → α} {c : n → α} {d : p → α}

/-- The block diagonal matrix with the blocks `M a` on the fibres of `b` and `c` vanishes between
different labels. -/
theorem reindex_blockDiagonal'_apply_ne [Zero S]
    (M : ∀ a, Matrix {i // b i = a} {j // c j = a} S) {i : m} {j : n} (hij : b i ≠ c j) :
    reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv c) (blockDiagonal' M) i j = 0 := by
  rw [reindex_apply, submatrix_apply, blockDiagonal'_apply_ne]
  simpa only [Equiv.sigmaFiberEquiv_symm_apply_fst] using hij

/-- Block diagonal matrices on the fibres of labellings are multiplied block by block. Unlike in
`Matrix.blockDiagonal'_mul`, there may be infinitely many labels. -/
theorem reindex_blockDiagonal'_mul [Fintype n] [NonUnitalNonAssocSemiring S]
    (M : ∀ a, Matrix {i // b i = a} {j // c j = a} S)
    (N : ∀ a, Matrix {j // c j = a} {k // d k = a} S) :
    reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv c) (blockDiagonal' M) *
        reindex (Equiv.sigmaFiberEquiv c) (Equiv.sigmaFiberEquiv d) (blockDiagonal' N) =
      reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv d)
        (blockDiagonal' fun a ↦ M a * N a) := by
  ext i k
  obtain ⟨⟨a, i⟩, rfl⟩ := (Equiv.sigmaFiberEquiv b).surjective i
  obtain ⟨⟨a', k⟩, rfl⟩ := (Equiv.sigmaFiberEquiv d).surjective k
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have hc (j : {j // c j = a}) : (Equiv.sigmaFiberEquiv c).symm j = ⟨a, j⟩ :=
    (Equiv.symm_apply_eq _).2 (Equiv.sigmaFiberEquiv_apply c ⟨a, j⟩).symm
  -- Only the columns of `M` with the label `a` of the row `i` contribute to the sum.
  rw [← Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (fun j : {j // c j = a} ↦ M a i j * blockDiagonal' N ⟨a, j⟩ ⟨a', k⟩) _ (fun j hj ↦ ?_)
    fun j ↦ by rw [hc, blockDiagonal'_apply_eq]]
  · obtain rfl | ha := eq_or_ne a a'
    · simp only [blockDiagonal'_apply_eq, Matrix.mul_apply]
    · simp only [blockDiagonal'_apply_ne _ _ _ ha, mul_zero, Finset.sum_const_zero]
  · rw [blockDiagonal'_apply_ne, zero_mul]
    rw [Equiv.sigmaFiberEquiv_symm_apply_fst]
    exact fun h ↦ hj ⟨⟨j, h.symm⟩, rfl⟩

end Matrix
