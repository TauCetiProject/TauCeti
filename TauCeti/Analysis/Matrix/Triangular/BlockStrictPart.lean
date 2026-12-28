/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular.BlockStrictPart

/-!
# Norms of strict triangular parts inside blocks

The strict upper part of a matrix within the blocks of a labelling
(`Matrix.blockStrictUpperPart`) is entrywise dominated by the matrix. So it is also dominated in
every norm that is monotone in the norms of the entries, such as the Frobenius norm
(`Matrix.frobenius_norm_le_of_norm_le`).

## Main results

* `Matrix.norm_blockStrictUpperPart_apply_le`: the entrywise bound.
-/

public section

namespace Matrix

/-- The entries of the blockwise strict upper part are bounded in norm by those of the matrix. -/
theorem norm_blockStrictUpperPart_apply_le {ι α β R : Type*} [SeminormedAddGroup R] [LT α]
    [DecidableLT α] [DecidableEq β] (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (i j : ι) :
    ‖Z.blockStrictUpperPart ε o i j‖ ≤ ‖Z i j‖ := by
  rw [blockStrictUpperPart_apply]
  split_ifs <;> simp

end Matrix
