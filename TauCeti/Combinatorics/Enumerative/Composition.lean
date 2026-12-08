/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Order of the blocks of a composition

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.

A block and the number of blocks of a composition of `n` together exceed `n` by at most one
(`Composition.add_length_le_of_mem_blocks`).
-/

public section

namespace Composition

variable {n : ℕ}

/-- A block `k` of a composition of `n` and the number of blocks satisfy `k + c.length ≤ n + 1`,
since each of the other blocks is at least `1`. In particular a composition with at least two
blocks has all its blocks smaller than `n`. -/
theorem add_length_le_of_mem_blocks (c : Composition n) {k : ℕ} (hk : k ∈ c.blocks) :
    k + c.length ≤ n + 1 := by
  have hsum := List.sum_erase hk
  have hlen : (c.blocks.erase k).length ≤ (c.blocks.erase k).sum :=
    List.length_le_sum_of_one_le _ fun i hi ↦ c.one_le_blocks (List.mem_of_mem_erase hi)
  rw [List.length_erase_of_mem hk, c.blocks_length] at hlen
  rw [c.blocks_sum] at hsum
  lia

/-- Positions in a composition encounter its blocks in increasing order. -/
theorem index_mono (c : Composition n) : Monotone c.index := by
  intro a b hab
  exact Nat.find_mono (fun i hi ↦ ⟨lt_of_le_of_lt (Fin.le_def.mp hab) hi.1, hi.2⟩)

/-- A position lies in one of the first `k` blocks exactly when it precedes the total size of
those blocks. -/
theorem index_lt_iff (c : Composition n) (x : Fin n) (k : ℕ) :
    (c.index x : ℕ) < k ↔ (x : ℕ) < c.sizeUpTo k := by
  constructor
  · intro h
    exact (c.lt_sizeUpTo_index_succ x).trans_le (c.monotone_sizeUpTo h)
  · intro h
    by_contra hk
    exact ((c.monotone_sizeUpTo (not_lt.mp hk)).trans (c.sizeUpTo_index_le x)).not_gt h

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

end Composition
