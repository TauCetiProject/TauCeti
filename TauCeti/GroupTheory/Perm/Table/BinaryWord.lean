/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Nat.Bits
public import TauCeti.Data.Nat.Bit.Word
public import TauCeti.GroupTheory.Perm.Table
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Permutations given by words in two generators

A word in two generators `a` and `b` can be stored as a natural number: its binary digits, least
significant first, are the letters, `0` for `a` and `1` for `b`, followed by a terminal digit `1`.
The word stands for the product of its letters in that order, so its last letter acts first. This
file defines this product, `TauCeti.binaryWord a b c`, and evaluates it on the points of `Fin n`
when `a` and `b` are permutations.

A statement `binaryWord a b c x = y` says that the inverse of the word sends `y` to `x`. The inverse
is the product of the inverse letters in the opposite order: the first digit of `c` acts first. This
is the order of the letters for `Nat.binaryWordImage`, opposite to that of `TauCeti.binaryWord`. So
`Nat.binaryWordImage` computes the point `x` from `y`, given the tables (`Equiv.Perm.HasTable`)
of `a⁻¹` and `b⁻¹`. The kernel then reads one field of a table for each letter, whereas it
unfolds the product and the permutations at each letter when the word itself is applied to a point.
With instances for the two tables, a statement about the images of points under many words is
proved by
```
  simp only [Equiv.Perm.binaryWord_apply_eq_iff]
  decide +kernel
```

## Main declarations

* `TauCeti.binaryWord`: the product given by a word in two elements of a monoid.
* `TauCeti.binaryWord_mem`: the product lies in every submonoid that contains the two elements.
* `Equiv.Perm.binaryWordPreimage`: the preimage of a point under a word in two permutations, from
  the tables of their inverses.
* `Equiv.Perm.binaryWord_apply_eq_iff`: `Equiv.Perm.binaryWordPreimage` computes the preimage.
* `Equiv.Perm.HasTable.binaryWordInv`: the table of the inverse of a word, for words in
  permutations that are themselves given by words.
-/

public section

namespace TauCeti

/-- The product in a monoid given by a word in `a` and `b`. The word is encoded by a natural
number: its binary digits, least significant first, are the letters (`0` for `a`, `1` for `b`),
followed by a terminal digit `1`. The element is the product of the letters in that order. -/
def binaryWord {M : Type*} [Monoid M] (a b : M) (c : ℕ) : M :=
  (c.bits.dropLast.map fun t ↦ if t then b else a).prod

/-- `binaryWord a b c` as a product over the binary digits of `c`. -/
theorem binaryWord_def {M : Type*} [Monoid M] (a b : M) (c : ℕ) :
    binaryWord a b c = (c.bits.dropLast.map fun t ↦ if t then b else a).prod := (rfl)

/-- The number `0` encodes the empty word, as `1` does. -/
@[simp]
theorem binaryWord_zero {M : Type*} [Monoid M] (a b : M) : binaryWord a b 0 = 1 := by
  simp [binaryWord]

/-- The number `1` consists of the terminal digit alone and encodes the empty word. -/
@[simp]
theorem binaryWord_one {M : Type*} [Monoid M] (a b : M) : binaryWord a b 1 = 1 := by
  simp [binaryWord]

/-- A submonoid that contains two elements contains every word in them. -/
theorem binaryWord_mem {M S : Type*} [Monoid M] [SetLike S M] [SubmonoidClass S M] {H : S}
    {a b : M} (ha : a ∈ H) (hb : b ∈ H) (c : ℕ) : binaryWord a b c ∈ H := by
  refine list_prod_mem fun g hg ↦ ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
  split_ifs
  exacts [hb, ha]

end TauCeti

namespace Equiv.Perm

open TauCeti

variable {n w r m : ℕ}

/-- The preimage of the point `y` under the word in two permutations encoded by `c`
(`TauCeti.binaryWord`), when the images of the points under the inverses of the two permutations
are the fields of width `w` of `A` and `B`. A word has at most as many letters as the number `c`
that encodes it, so `c` also bounds the number of letters to read. The body is exposed so that the
kernel can evaluate it in importing modules. -/
@[expose] def binaryWordPreimage (w A B c y : ℕ) : ℕ :=
  Nat.binaryWordImage (fun t i ↦ Nat.readField w (Nat.rec A (fun _ _ ↦ B) t) i) c c y

/-- **The images of points under a word, from the tables of the inverse letters.** The word encoded
by `c` sends `x` to `y` exactly when `Equiv.Perm.binaryWordPreimage`, with the tables of `a⁻¹` and
`b⁻¹`, gives `x` for `y`. -/
theorem binaryWord_apply_eq_iff {r' m' : ℕ} {a b : Perm (Fin n)} [HasTable w r m a⁻¹]
    [HasTable w r' m' b⁻¹] {c : ℕ} {x y : Fin n} :
    binaryWord a b c x = y ↔
      binaryWordPreimage w (HasTable.table a⁻¹) (HasTable.table b⁻¹) c y = x := by
  -- The inverse word has the inverse letters in the opposite order.
  have hinv : (binaryWord a b c)⁻¹ =
      ((Nat.digits 2 c).reverse.tail.map fun t ↦ if t = 0 then a⁻¹ else b⁻¹).prod := by
    rw [binaryWord, List.prod_inv_reverse, Nat.digits_two_eq_bits, List.tail_reverse,
      ← List.map_dropLast, List.map_reverse, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun t _ ↦ ?_
    cases t <;> simp
  have hs (t : ℕ) (ht : t < 2) (x : Fin n) : (((if t = 0 then a⁻¹ else b⁻¹) • x : Fin n) : ℕ) =
      Nat.readField w (Nat.rec (HasTable.table a⁻¹) (fun _ _ ↦ HasTable.table b⁻¹) t) x := by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals simp
  have h := Nat.apply_prod_map_digits_smul (φ := Fin.val) hs (f := c)
    (c.lt_two_pow_self.trans (Nat.pow_lt_pow_succ one_lt_two)) y
  rw [← hinv, Equiv.Perm.smul_def] at h
  rw [binaryWordPreimage, ← h, Fin.val_inj, inv_eq_iff_eq, eq_comm]

/-- The table of the inverse of a word, from the tables of the inverse letters. The kernel computes
it once for all the points. -/
@[expose, implicit_reducible]
def HasTable.binaryWordInv {r' m' : ℕ} (a b : Perm (Fin n)) (c : ℕ) [HasTable w r m a⁻¹]
    [HasTable w r' m' b⁻¹] : HasTable w r m (binaryWord a b c)⁻¹ :=
  .ofImage (binaryWordPreimage w (HasTable.table a⁻¹) (HasTable.table b⁻¹) c) (HasTable.size a⁻¹)
    fun x ↦ binaryWord_apply_eq_iff.mp (Equiv.apply_symm_apply _ x)

end Equiv.Perm
