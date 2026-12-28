/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block

/-!
# The diagonal of a block matrix

The diagonal of a `2 × 2` block matrix with square diagonal blocks consists of the diagonals of
those two blocks. The corresponding statement for traces is `Matrix.trace_fromBlocks`.

## Main results

* `Matrix.diag_fromBlocks`: the diagonal of `Matrix.fromBlocks A B C D`.
-/

public section

namespace Matrix

/-- The diagonal of a block matrix is assembled from the diagonals of its two diagonal blocks. -/
@[simp]
theorem diag_fromBlocks {m n α : Type*} (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D : Matrix n n α) : (fromBlocks A B C D).diag = Sum.elim A.diag D.diag := by
  ext (i | i) <;> simp

end Matrix
