/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.GetD.Tails
public import TauCeti.Data.Nat.Bit.Field

/-!
# Tables kept in blocks of bit fields

A table of natural numbers below `2 ^ w` can be kept as a list of numbers, its *blocks*, each with
`c` fields of width `w`: the entry `p` of the table is the field `p % c` of the block `p / c`.
`Nat.readBlocks w c blocks p` reads this entry. One number with all the entries would need no list,
but a reading shifts the number, and the kernel keeps the shifted number; the blocks keep these
numbers small.

## Main declarations

* `Nat.readBlocks`: an entry of a table kept in blocks, in a form for evaluation by the kernel.
* `Nat.readBlocks_eq`: the entry in terms of `Nat.bitField` and `List.getD`.
-/

public section

namespace Nat

/-- Field `p % c` of width `w` of the entry `p / c` of the list `blocks`: the entry `p` of a table
that is kept in blocks of `c` fields (`Nat.readBlocks_eq`), counted from the front of the list. The
number of the block passes through `Nat.force`, because `List.getDTails` costs the kernel fewer
steps when it is a numeral. The body is exposed so that the kernel can evaluate the entry in
importing modules. -/
@[expose]
def readBlocks (w c : ℕ) (blocks : List ℕ) (p : ℕ) : ℕ :=
  force p fun p ↦ force (Nat.div p c) fun q ↦ readField w (blocks.getDTails q 0) (Nat.mod p c)

/-- `Nat.readBlocks` in terms of `Nat.bitField` and `List.getD`. -/
theorem readBlocks_eq (w c : ℕ) (blocks : List ℕ) (p : ℕ) :
    readBlocks w c blocks p = bitField w (blocks.getD (p / c) 0) (p % c) := by
  rw [readBlocks, force_eq, force_eq, readField_eq_bitField, List.getDTails_eq_getD]
  -- `Nat.div` and `Nat.mod` are the functions that the notation stands for
  rfl

/-- A number read from a table with entries of width `w` is less than `2 ^ w`. -/
theorem readBlocks_lt (w c : ℕ) (blocks : List ℕ) (p : ℕ) : readBlocks w c blocks p < 2 ^ w := by
  rw [readBlocks_eq]
  exact bitField_lt ..

end Nat
