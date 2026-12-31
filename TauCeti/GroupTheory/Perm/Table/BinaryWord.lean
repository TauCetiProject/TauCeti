/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Word
public import TauCeti.Data.Nat.Bit.Word.Product
public import TauCeti.GroupTheory.Perm.Table
import Mathlib.Algebra.Group.Action.End

/-!
# Images of points under words in two permutations

This file evaluates a word `TauCeti.binaryWord a b c` in two permutations `a` and `b` of `Fin n` on
the points, by computations with natural numbers that the kernel can evaluate.

A statement `binaryWord a b c x = y` says that the inverse of the word sends `y` to `x`. The inverse
is the product of the inverse letters in the opposite order (`TauCeti.inv_binaryWord`), which is the
order of the letters for `Nat.binaryWordImage`. So `Nat.binaryWordImage` computes the point `x` from
`y`, given the tables (`Equiv.Perm.HasTable`) of `a⁻¹` and `b⁻¹`; this is `Nat.binaryWordPreimage`.
The kernel then reads one field of a table for each letter, whereas it unfolds the product and the
permutations at each letter when the word itself is applied to a point. With instances for the two
tables, a statement about the images of points under many words is proved by
```
  simp only [Equiv.Perm.binaryWord_apply_eq_iff]
  decide +kernel
```

## Main declarations

* `Nat.binaryWordPreimage`: the preimage of a point under a word in two permutations, from the
  tables of their inverses.
* `Equiv.Perm.binaryWord_apply_eq_iff`: `Nat.binaryWordPreimage` computes the preimage.
* `Equiv.Perm.HasTable.binaryWordInv`: the table of the inverse of a word, for words in
  permutations that are themselves given by words.
-/

public section

namespace Nat

/-- The preimage of the point `y` under the word in two permutations encoded by `c`
(`TauCeti.binaryWord`), when the images of the points under the inverses of the two permutations
are the fields of width `w` of `A` and `B`. A word has at most as many letters as the number `c`
that encodes it, so `c` also bounds the number of letters to read. This is the form the kernel
evaluates, and the body is exposed for that. Reasoning uses `Nat.binaryWordPreimage_def`. -/
@[expose]
def binaryWordPreimage (w A B c y : ℕ) : ℕ :=
  binaryWordImage (fun t i ↦ readField w (Nat.rec A (fun _ _ ↦ B) t) i) c c y

/-- `Nat.binaryWordPreimage` is the evaluation `Nat.binaryWordImage` of the word whose letters are
read from the fields of width `w` of `A`, for the digit `0`, and of `B`, for the digit `1`. -/
theorem binaryWordPreimage_def (w A B c y : ℕ) :
    binaryWordPreimage w A B c y =
      binaryWordImage (fun t i ↦ bitField w (if t = 0 then A else B) i) c c y := by
  rw [binaryWordPreimage]
  congr 1
  funext t i
  cases t <;> simp

/-- The number `0` encodes the empty word. -/
@[simp]
theorem binaryWordPreimage_zero (w A B y : ℕ) : binaryWordPreimage w A B 0 y = y := by
  rw [binaryWordPreimage_def, binaryWordImage_zero]

/-- The number `1` encodes the empty word. -/
@[simp]
theorem binaryWordPreimage_one (w A B y : ℕ) : binaryWordPreimage w A B 1 y = y := by
  rw [binaryWordPreimage_def, binaryWordImage_succ, ite_eq_left le_rfl]

end Nat

namespace Equiv.Perm

open TauCeti

variable {n w r m : ℕ}

/-- **The images of points under a word, from the tables of the inverse letters.** The word encoded
by `c` sends `x` to `y` exactly when `Nat.binaryWordPreimage`, with the tables of `a⁻¹` and `b⁻¹`,
gives `x` for `y`. -/
theorem binaryWord_apply_eq_iff {r' m' : ℕ} {a b : Perm (Fin n)} [HasTable w r m a⁻¹]
    [HasTable w r' m' b⁻¹] {c : ℕ} {x y : Fin n} :
    binaryWord a b c x = y ↔
      Nat.binaryWordPreimage w (HasTable.table a⁻¹) (HasTable.table b⁻¹) c y = x := by
  -- The action of an inverse letter on the numbers of the points is read from its table.
  have hs (t : ℕ) (_ : t < 2) (x : Fin n) : (((if t = 0 then a⁻¹ else b⁻¹) • x : Fin n) : ℕ) =
      Nat.bitField w (if t = 0 then HasTable.table a⁻¹ else HasTable.table b⁻¹) x := by
    split_ifs <;> simp
  have h := Nat.apply_prod_map_digits_smul (φ := Fin.val) hs (f := c)
    (c.lt_two_pow_self.trans (Nat.pow_lt_pow_succ one_lt_two)) y
  rw [← inv_binaryWord, Equiv.Perm.smul_def] at h
  rw [Nat.binaryWordPreimage_def, ← h, Fin.val_inj, inv_eq_iff_eq, eq_comm]

/-- The table of the inverse of a word, from the tables of the inverse letters. The kernel computes
it once for all the points. -/
@[expose, implicit_reducible]
def HasTable.binaryWordInv {r' m' : ℕ} (a b : Perm (Fin n)) (c : ℕ) [HasTable w r m a⁻¹]
    [HasTable w r' m' b⁻¹] : HasTable w r m (binaryWord a b c)⁻¹ :=
  .ofImage (Nat.binaryWordPreimage w (HasTable.table a⁻¹) (HasTable.table b⁻¹) c)
    (HasTable.size a⁻¹) fun x ↦ binaryWord_apply_eq_iff.mp (Equiv.apply_symm_apply _ x)

end Equiv.Perm
