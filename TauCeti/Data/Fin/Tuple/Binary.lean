/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Binary indices of Boolean tuples

`binaryTupleIndex` reads a Boolean tuple in most-significant-bit order. Appending a bit
selects a child in a binary subdivision, and the index stays below the number of tuples.
`binaryTupleEquivFin` identifies the Boolean cube with the corresponding finite interval.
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
  rw [binaryTupleIndex_def, binaryTupleIndex_def, h, hbits, BitVec.toNat_concat]
  omega

/-- An `n`-bit tuple indexes the first `2 ^ n` natural numbers. -/
theorem binaryTupleIndex_lt {n : ℕ} (e : Fin n → Bool) : binaryTupleIndex e < 2 ^ n := by
  simpa [binaryTupleIndex_def] using (BitVec.ofBoolListLE (List.ofFn e).reverse).isLt

grind_pattern binaryTupleIndex_lt => binaryTupleIndex e

/-- The empty Boolean tuple has index zero. -/
@[simp]
theorem binaryTupleIndex_zero (e : Fin 0 → Bool) : binaryTupleIndex e = 0 := by
  have := binaryTupleIndex_lt e
  omega

/-- Distinct Boolean tuples have distinct binary indices. -/
theorem binaryTupleIndex_injective (n : ℕ) :
    Function.Injective (binaryTupleIndex (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro e f h
    rw [← Fin.snoc_init_self e, ← Fin.snoc_init_self f, binaryTupleIndex_snoc,
      binaryTupleIndex_snoc] at h
    have hb : e (Fin.last n) = f (Fin.last n) := by
      cases he : e (Fin.last n) <;> cases hf : f (Fin.last n) <;> simp_all
      all_goals omega
    have hi : Fin.init e = Fin.init f := ih (by rw [hb] at h; omega)
    rw [← Fin.snoc_init_self e, ← Fin.snoc_init_self f, hi, hb]

/-- Boolean tuples correspond to the indices of blocks at depth `n` in a binary tree. -/
noncomputable def binaryTupleEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun e => ⟨binaryTupleIndex e, binaryTupleIndex_lt e⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => binaryTupleIndex_injective n (congrArg Fin.val h), by simp⟩)

/-- The forward value of the Boolean-cube equivalence is the binary tuple index. -/
@[simp]
theorem binaryTupleEquivFin_apply_val {n : ℕ} (e : Fin n → Bool) :
    (binaryTupleEquivFin n e).val = binaryTupleIndex e := (rfl)

end TauCeti
