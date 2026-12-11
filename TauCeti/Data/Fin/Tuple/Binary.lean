/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.OfFn

/-!
# Binary indices of Boolean tuples

`binaryTupleIndex` reads a Boolean tuple in most-significant-bit order. Appending a bit
selects a child in a binary subdivision, and the index stays below the number of tuples.
The encoding uses Lean's `BitVec` list conversion and natural-number decoding.
-/

public section

namespace TauCeti

/-- The natural-number index encoded by a Boolean tuple, most significant bit first. -/
def binaryTupleIndex {n : ℕ} (e : Fin n → Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn e).reverse).toNat

/-- The Boolean tuple index is the decoded reverse of its little-endian bit list. -/
theorem binaryTupleIndex_def {n : ℕ} (e : Fin n → Bool) :
    binaryTupleIndex e = (BitVec.ofBoolListLE (List.ofFn e).reverse).toNat := (rfl)

/-- Appending a bit chooses the corresponding child index. -/
@[simp]
theorem binaryTupleIndex_snoc {n : ℕ} (e : Fin n → Bool) (b : Bool) :
    binaryTupleIndex (Fin.snoc e b) = 2 * binaryTupleIndex e + b.toNat := by
  have h : (List.ofFn (Fin.snoc e b)).reverse = b :: (List.ofFn e).reverse := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.reverse_concat]
  have hbits : BitVec.ofBoolListLE (b :: (List.ofFn e).reverse) =
      (BitVec.ofBoolListLE (List.ofFn e).reverse).concat b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases i <;> simp only [BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_concat_zero,
      BitVec.getLsbD_concat_succ, List.getD_cons_zero, List.getD_cons_succ]
  -- Decode only after rewriting the list, whose length determines the bit-vector width.
  rw [binaryTupleIndex_def]
  exact (congrArg (fun l : List Bool => (BitVec.ofBoolListLE l).toNat) h).trans
    (by simpa only [hbits, BitVec.toNat_concat, binaryTupleIndex_def] using
      congrArg (fun j => j + b.toNat) (Nat.mul_comm (binaryTupleIndex e) 2))

/-- An `n`-bit tuple indexes the first `2 ^ n` natural numbers. -/
theorem binaryTupleIndex_lt {n : ℕ} (e : Fin n → Bool) : binaryTupleIndex e < 2 ^ n := by
  simpa [binaryTupleIndex_def] using (BitVec.ofBoolListLE (List.ofFn e).reverse).isLt

/-- The empty Boolean tuple has index zero. -/
@[simp]
theorem binaryTupleIndex_zero (e : Fin 0 → Bool) : binaryTupleIndex e = 0 := by
  have := binaryTupleIndex_lt e
  omega

end TauCeti
