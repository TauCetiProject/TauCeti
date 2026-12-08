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

A composition also splits after any number `i` of its blocks, into the composition
`Composition.take c i` of the first `i` blocks and the composition `Composition.drop c i` of
the remaining ones. These are the two halves in the deconcatenation coproduct of the
quasisymmetric functions.
-/

public section

namespace Composition

variable {n : ℕ}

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

/-- The composition of `c.sizeUpTo i` formed by the first `i` blocks of `c`. -/
def take (c : Composition n) (i : ℕ) : Composition (c.sizeUpTo i) where
  blocks := c.blocks.take i
  blocks_pos h := c.blocks_pos (List.mem_of_mem_take h)
  blocks_sum := rfl

/-- The composition of `n - c.sizeUpTo i` formed by the blocks of `c` after the first `i`. -/
def drop (c : Composition n) (i : ℕ) : Composition (n - c.sizeUpTo i) where
  blocks := c.blocks.drop i
  blocks_pos h := c.blocks_pos (List.mem_of_mem_drop h)
  blocks_sum := Nat.eq_sub_of_add_eq' <| by rw [sizeUpTo, List.sum_take_add_sum_drop, c.blocks_sum]

@[simp]
theorem take_blocks (c : Composition n) (i : ℕ) : (c.take i).blocks = c.blocks.take i := (rfl)

@[simp]
theorem drop_blocks (c : Composition n) (i : ℕ) : (c.drop i).blocks = c.blocks.drop i := (rfl)

@[simp]
theorem length_take (c : Composition n) (i : ℕ) : (c.take i).length = min i c.length := by
  simp [Composition.length]

@[simp]
theorem length_drop (c : Composition n) (i : ℕ) : (c.drop i).length = c.length - i := by
  simp [Composition.length]

/-- The `j`-th block of `c.take i` is the `j`-th block of `c`. -/
@[simp]
theorem take_blocksFun (c : Composition n) (i : ℕ) (j : Fin (c.take i).length) :
    (c.take i).blocksFun j = c.blocksFun ⟨j, j.isLt.trans_le (by simp)⟩ := by
  simp [blocksFun]

/-- The `j`-th block of `c.drop i` is the `(i + j)`-th block of `c`. -/
@[simp]
theorem drop_blocksFun (c : Composition n) (i : ℕ) (j : Fin (c.drop i).length) :
    (c.drop i).blocksFun j =
      c.blocksFun ⟨i + j, Nat.lt_sub_iff_add_lt'.mp (c.length_drop i ▸ j.isLt)⟩ := by
  simp [blocksFun]

end Composition
