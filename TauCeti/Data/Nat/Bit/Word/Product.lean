/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The product of a word in two letters encoded by binary digits

A word in two elements `a` and `b` of a monoid can be stored as a natural number: its binary digits,
least significant first, are the letters, `0` for `a` and `1` for `b`, followed by a terminal digit
`1`. So `0b1011` encodes the word `b, b, a`, and both `0` and `1` encode the empty word. This file
defines the product of the letters in that order, `TauCeti.binaryWord a b c`.

The order of the letters is opposite to that of `TauCeti/Data/Nat/Bit/Word`, where the letters are
read from the most significant digit. In a group the inverse of a word has the inverse letters in
the opposite order, so the inverse of `TauCeti.binaryWord a b c` is a product of the form
considered there (`TauCeti.inv_binaryWord`).

## Main declarations

* `TauCeti.binaryWord`: the product given by a word in two elements of a monoid.
* `TauCeti.binaryWord_mem`: the product lies in every submonoid that contains the two elements.
* `TauCeti.inv_binaryWord`: the inverse of the product, as a product over the binary digits from the
  most significant one.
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
  simp [binaryWord_def]

/-- The number `1` consists of the terminal digit alone and encodes the empty word. -/
@[simp]
theorem binaryWord_one {M : Type*} [Monoid M] (a b : M) : binaryWord a b 1 = 1 := by
  simp [binaryWord_def]

/-- A submonoid that contains two elements contains every word in them. -/
theorem binaryWord_mem {M S : Type*} [Monoid M] [SetLike S M] [SubmonoidClass S M] {H : S}
    {a b : M} (ha : a ∈ H) (hb : b ∈ H) (c : ℕ) : binaryWord a b c ∈ H := by
  rw [binaryWord_def]
  refine list_prod_mem fun g hg ↦ ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
  split_ifs
  exacts [hb, ha]

/-- **The inverse of a word** in two elements of a group is the word in the inverse letters in the
opposite order: the product over the binary digits below the leading one, from the most significant
digit to the least significant one. -/
theorem inv_binaryWord {G : Type*} [Group G] (a b : G) (c : ℕ) :
    (binaryWord a b c)⁻¹ =
      ((Nat.digits 2 c).reverse.tail.map fun t ↦ if t = 0 then a⁻¹ else b⁻¹).prod := by
  -- The two ways to write the inverse of a letter, for a digit given as a `Bool` or as a number.
  have hletter : (fun g : G ↦ g⁻¹) ∘ (fun t : Bool ↦ if t then b else a) =
      (fun t : ℕ ↦ if t = 0 then a⁻¹ else b⁻¹) ∘ fun t : Bool ↦ cond t 1 0 :=
    funext fun t ↦ by cases t <;> simp
  rw [binaryWord_def, List.prod_inv_reverse, Nat.digits_two_eq_bits]
  simp only [List.tail_reverse, ← List.map_dropLast, List.map_reverse, List.map_map, hletter]

end TauCeti
