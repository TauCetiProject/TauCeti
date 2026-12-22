/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.LongestElement
public import TauCeti.GroupTheory.Perm.Parabolic.BlockExchange
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Exchange

/-!
# Checks: the Siegel block exchange

The block exchange `finAddFlip` of `Fin (n + n)` in small ranks:

* for `n = 0` it is the unique permutation of the empty set;
* for `n = 1` it exchanges the two coordinates, and conjugating a `2 × 2` matrix by it exchanges
  the two diagonal entries and the two off-diagonal entries;
* for `n = 2` it sends `(0, 1, 2, 3)` to `(2, 3, 0, 1)`, while the full reversal sends it to
  `(3, 2, 1, 0)`; it is the longest `(2, 2)`-shuffle, of length `4`, while the full reversal has
  length `6` and is not a shuffle.
-/

public section

open Equiv Matrix

namespace TauCeti.Examples.BlockExchange

/-- For `n = 0`, the block exchange is the unique permutation of the empty set. -/
example : (finAddFlip : Perm (Fin (0 + 0))) = 1 := by
  decide

/-- For `n = 1`, the block exchange swaps the two coordinates. -/
example : (finAddFlip : Perm (Fin (1 + 1))) = swap 0 1 := by
  decide

/-- For `n = 1`, conjugating by the block exchange exchanges the two diagonal entries and the two
off-diagonal entries. -/
example {R : Type*} (a b c d : R) :
    (!![a, b; c, d] : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R).submatrix
        (finAddFlip : Fin (1 + 1) ≃ Fin (1 + 1)) (finAddFlip : Fin (1 + 1) ≃ Fin (1 + 1)) =
      !![d, c; b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- For `n = 2`, the block exchange sends `(0, 1, 2, 3)` to `(2, 3, 0, 1)`. -/
example : (fun i : Fin 4 ↦ (finAddFlip : Perm (Fin (2 + 2))) i) = ![2, 3, 0, 1] := by
  decide

/-- For `n = 2`, the full reversal sends `(0, 1, 2, 3)` to `(3, 2, 1, 0)`. -/
example : (fun i : Fin 4 ↦ (Fin.revPerm : Perm (Fin (2 + 2))) i) = ![3, 2, 1, 0] := by
  decide

/-- For `n = 2`, the block exchange has length `4`. -/
example : (permCoxeterSystem (2 + 2)).length (finAddFlip : Perm (Fin (2 + 2))) = 4 := by
  simpa [finCongr_refl] using permCoxeterSystem_length_finAddFlip_trans_finCongr (k := 2) (l := 2)

/-- For `n = 2`, the full reversal has length `6`. -/
example : (permCoxeterSystem (2 + 2)).length (Fin.revPerm : Perm (Fin (2 + 2))) = 6 := by
  rw [permCoxeterSystem_length_revPerm]
  rfl

/-- For `n = 2`, the full reversal, the longest element of `S₄`, is not a `(2, 2)`-shuffle. -/
example : ¬ (permCoxeterSystem (2 + 2)).IsMinimalCosetRep (blockParabolicSet 2 2)
    (Fin.revPerm : Perm (Fin (2 + 2))) := by
  rw [isMinimalCosetRep_blockParabolicSet_iff]
  decide

end TauCeti.Examples.BlockExchange
