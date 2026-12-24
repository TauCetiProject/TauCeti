/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Rectangular matrices that are block diagonal for a labelling of rows and columns

Let the rows of a matrix `M` be labelled by `b : m → α` and its columns by `c : n → α`. Then `M` is
block diagonal, that is, `Matrix.blockDiagonal'` of its blocks `{i | b i = a} × {j | c j = a}`
reindexed along `Equiv.sigmaFiberEquiv`, exactly when `M i j = 0` whenever `b i ≠ c j`.

For a square matrix with rows and columns labelled by the same function, one direction of the
criterion is `Matrix.reindex_blockDiagonal'_toSquareBlock`.

## Main results

* `Matrix.reindex_blockDiagonal'_toBlock_eq_iff`: the criterion.
-/

public section

namespace Matrix

variable {m n α R : Type*}

/-- **A matrix is block diagonal exactly when its entries vanish between different labels.** Here
the rows are labelled by `b` and the columns by `c`, and the diagonal blocks are the submatrices
with rows in a fibre of `b` and columns in the fibre of `c` over the same label. -/
theorem reindex_blockDiagonal'_toBlock_eq_iff [DecidableEq α] [Zero R] {b : m → α} {c : n → α}
    {M : Matrix m n R} :
    reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv c)
        (blockDiagonal' fun a ↦ M.toBlock (fun i ↦ b i = a) fun j ↦ c j = a) = M ↔
      ∀ i j, b i ≠ c j → M i j = 0 := by
  rw [← Equiv.eq_symm_apply, ← Matrix.ext_iff]
  constructor
  · intro h i j hij
    simpa [blockDiagonal'_apply_ne _ _ _ hij] using (h ⟨b i, i, rfl⟩ ⟨c j, j, rfl⟩).symm
  · rintro h ⟨a, i, hi⟩ ⟨a', j, hj⟩
    obtain rfl | ha := eq_or_ne a a'
    · simp [blockDiagonal'_apply_eq]
    · simp [blockDiagonal'_apply_ne _ _ _ ha, h i j (hi.trans_ne (hj ▸ ha))]

end Matrix
