/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Data.Matrix.Block
import TauCeti.RingTheory.Nilpotent.Pi

/-!
# Finite exponential and logarithm of block-diagonal matrices

The finite exponential of a block-diagonal nilpotent matrix and the finite logarithm of a
block-diagonal unipotent matrix are computed blockwise.

## Main results

* `IsNilpotent.exp_fromBlocks_diagonal`: `exp (fromBlocks A 0 0 B) = fromBlocks (exp A) 0 0 (exp B)`
  for nilpotent `A` and `B`.
* `IsNilpotent.log_fromBlocks_diagonal`: `log (fromBlocks A 0 0 B) = fromBlocks (log A) 0 0 (log B)`
  for unipotent `A` and `B`.
-/

public section

namespace IsNilpotent

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Ring R] [Module ℚ R]

/-- The finite exponential of a block-diagonal nilpotent matrix is computed blockwise. -/
theorem exp_fromBlocks_diagonal {A : Matrix ι ι R} {B : Matrix κ κ R}
    (hA : IsNilpotent A) (hB : IsNilpotent B) :
    exp (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (exp A) 0 0 (exp B) := by
  rw [← Matrix.fromBlocksRingHom_apply (A, B),
    ← map_exp (Prod.isNilpotent_iff.2 ⟨hA, hB⟩),
    exp_prodMk hA hB, Matrix.fromBlocksRingHom_apply]

/-- The finite logarithm of a block-diagonal unipotent matrix is computed blockwise. -/
theorem log_fromBlocks_diagonal {A : Matrix ι ι R} {B : Matrix κ κ R}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) :
    log (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (log A) 0 0 (log B) := by
  rw [← Matrix.fromBlocksRingHom_apply (A, B),
    ← map_log (Prod.isNilpotent_iff.2 ⟨hA, hB⟩),
    log_prodMk hA hB, Matrix.fromBlocksRingHom_apply]

end IsNilpotent
