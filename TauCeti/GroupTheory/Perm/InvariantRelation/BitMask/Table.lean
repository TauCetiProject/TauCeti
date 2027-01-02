/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Table

/-!
# Invariance of a relation kept as bit masks, from a table

A relation on the points `0, …, n - 1` is kept as the function `row : ℕ → ℕ` that gives the bit
mask of the points related to a point, as in `TauCeti/GroupTheory/Perm/InvariantRelation/BitMask`.
This file shows that a permutation `g` preserves the relation from a check with the table of `g`
(`Equiv.Perm.HasTable`): bit `y` of the row of `x` is bit `g y` of the row of `g x`.

`TauCeti.testBit_bitRow_apply_apply_of_deltaSwaps` is the counterpart in which a network of delta
swaps moves the bits. A network moves all the bits of a row together, whereas the table is read once
for each bit. But no network has to be found and stored, which is simpler for about a hundred
points.

## Main declarations

* `TauCeti.testBit_bitRow_apply_apply_of_table`: a permutation preserves the relation when the
  bits of the row of `g x`, read at the images in the table of `g`, form the row of `x`.
-/

public section

open Equiv.Perm

namespace TauCeti

/-- **A permutation preserves a relation kept as bit masks when each row is the row of the image,
read through the permutation.** Bit `y` of the row of `x` has to be bit `g y` of the row of `g x`.
The image `g y` is read from the table of `g`, so that the kernel can evaluate the condition. -/
theorem testBit_bitRow_apply_apply_of_table {n w r m : ℕ} {row : ℕ → ℕ} {g : Equiv.Perm (Fin n)}
    [HasTable w r m g]
    (h : ∀ x : Fin n, row x = Nat.packRows 1 r m fun y ↦
      Nat.readField 1 (row (g x)) (Nat.readField w (HasTable.table g) y))
    (x y : Fin n) : (row (g x)).testBit (g y) = (row x).testBit y := by
  have hy : Nat.bitField 1 (row x) y = Nat.bitField 1 (row (g x)) (g y) := by
    rw [h x, Nat.bitField_packRows (fun i _ ↦ ?_)
      (y.isLt.trans_eq (HasTable.size g).1)]
    · rw [Nat.readField_eq_bitField, Nat.readField_eq_bitField, HasTable.bitField_table]
    · rw [Nat.readField_eq_bitField]
      exact Nat.bitField_lt ..
  -- Fields of width `1` are bits.
  simpa only [Nat.testBit_bitField, zero_lt_one, decide_true, Bool.true_and, one_mul,
    Nat.add_zero] using congrArg (Nat.testBit · 0) hy.symm

end TauCeti
