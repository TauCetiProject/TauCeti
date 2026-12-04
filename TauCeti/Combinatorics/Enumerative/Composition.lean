/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Order of the blocks of a composition

The block index of a position in a composition is monotone. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.
-/

public section

namespace Composition

variable {n : ℕ}

/-- Positions in a composition encounter its blocks in increasing order. -/
theorem index_mono (c : Composition n) : Monotone c.index := by
  intro a b hab
  by_contra h
  have hba : (c.index b : ℕ) + 1 ≤ c.index a := by
    exact Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge h))
  have hsum : c.sizeUpTo ((c.index b : ℕ) + 1) ≤ c.sizeUpTo (c.index a) :=
    List.monotone_sum_take _ hba
  have hlt := c.lt_sizeUpTo_index_succ b
  simp only [Fin.val_succ] at hlt
  have := c.sizeUpTo_index_le a
  have := Fin.le_def.mp hab
  omega

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

end Composition
