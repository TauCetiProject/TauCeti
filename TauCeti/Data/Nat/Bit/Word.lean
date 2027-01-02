/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import TauCeti.Data.Nat.Bit.Field

/-!
# The images of numbered points under words

A word in two letters can be stored as a natural number `w`: its binary digits below the leading
one, read from the most significant one, are the letters, so that `0b1011` encodes the word
`0, 1, 1`, and both `0` and `1` encode the empty word. If the letters stand for elements of a
monoid, the word stands for their product `((Nat.digits 2 w).reverse.tail.map g).prod` in that
order, whose last letter acts first.

This file evaluates such a product on a point when the points are numbered and the action of each
letter is given as a function on the numbers. The evaluation `Nat.binaryWordImage` only computes
with natural numbers, in a form that costs the kernel few reduction steps, so that a statement
about many words can be checked by `decide`. `Nat.wordImage` evaluates a word
given as the list of its letters, which may be of any type. It reads no digits, so it is the faster
form for a few fixed words applied to many points.

Evaluating a product of letters along the list of the letters follows the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyThree.Word`, which does so for the two
generators of its model of `Fi₂₃`. There the word is folded to a function on the numbers of the
points. Here the letters are arbitrary, and the image of one number is computed letter by letter,
reduced to a numeral with `Nat.force` after each letter.

## Main definitions

* `Nat.binaryWordImage`: the image of a number under a word, for given images under the letters.
* `Nat.wordImage`: the same for a word given as a list of letters.

## Main results

* `Nat.binaryWordImage_zero`, `Nat.binaryWordImage_succ`: the equations of the recursion.
* `Nat.apply_prod_map_digits_smul`: `Nat.binaryWordImage` computes the action of the product of
  the letters.
* `Nat.wordImage_nil`, `Nat.wordImage_cons`, `Nat.apply_prod_map_smul`: the same for
  `Nat.wordImage`.
-/

public section

namespace Nat

/-- The image of the number `n` under the word encoded by the binary digits of `w` below the
leading one, read with at most `f` letters: `binaryWordImage s f w n`. The number `s t n` is the
image of `n` under the letter `t`, and the letter of the lowest digit acts first. This is the form
the kernel evaluates: the word and the image are passed through `Nat.force`, so that the kernel
reduces them to numerals before the next letter is read. Reasoning uses
`Nat.binaryWordImage_zero` and `Nat.binaryWordImage_succ`. -/
@[expose]
def binaryWordImage (s : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ n ↦ n) fun _ ih w n ↦
    Nat.rec n (fun _ _ ↦ Nat.force (Nat.div w 2) fun v ↦
      Nat.force (s (Nat.mod w 2) n) (ih v)) (Nat.sub w 1)

/-- With no letter left to read, the image of a number is the number itself. -/
@[simp]
theorem binaryWordImage_zero (s : ℕ → ℕ → ℕ) (w n : ℕ) : binaryWordImage s 0 w n = n := by
  -- the recursor is at `0`, where it returns its last argument
  rfl

/-- One step of the evaluation: the letter of the lowest digit acts, and the remaining digits are
read from `w / 2`, until only the leading digit is left. -/
theorem binaryWordImage_succ (s : ℕ → ℕ → ℕ) (f w n : ℕ) :
    binaryWordImage s (f + 1) w n =
      if w ≤ 1 then n else binaryWordImage s f (w / 2) (s (w % 2) n) := by
  rcases w with _ | _ | w
  -- For the words `0` and `1` the inner recursor is at `Nat.sub w 1 = 0` and returns `n`, and
  -- the condition `w ≤ 1` on the right side is decided to be true.
  · rfl
  · rfl
  · rw [ite_eq_right (by omega)]
    -- The outer recursor is at a successor, and so is the inner one, at
    -- `Nat.sub (w + 1 + 1) 1 = w + 1`; this is the step of the recursion that reads a letter.
    change Nat.force (Nat.div (w + 1 + 1) 2) (fun v ↦
      Nat.force (s (Nat.mod (w + 1 + 1) 2) n) (binaryWordImage s f v)) = _
    rw [Nat.force_eq, Nat.force_eq]
    -- `Nat.div` and `Nat.mod` are the functions that `/` and `%` unfold to, through the
    -- instances `Nat.instDiv` and `Nat.instMod`; there is no lemma to rewrite with.
    rfl

/-- **Evaluation of a word on numbered points.** Let `φ` number the points of a monoid action, and
let `s t` be the action of the letter `g t` on the numbers, for the digits `t = 0, 1`. Then
`binaryWordImage s f w` is the action on the numbers of the product of the letters `g t` over the
binary digits `t` of `w` below the leading one, if `w` has at most `f` such digits. -/
theorem apply_prod_map_digits_smul {M α : Type*} [Monoid M] [MulAction M α] {g : ℕ → M}
    {s : ℕ → ℕ → ℕ} {φ : α → ℕ} (h : ∀ t < 2, ∀ x, φ (g t • x) = s t (φ x)) {f w : ℕ}
    (hw : w < 2 ^ (f + 1)) (x : α) :
    φ (((digits 2 w).reverse.tail.map g).prod • x) = binaryWordImage s f w (φ x) := by
  have hle {w : ℕ} (hw : w ≤ 1) : ((digits 2 w).reverse.tail.map g).prod = 1 := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hw <;> simp
  induction f generalizing w x with
  | zero => rw [hle (by omega), one_smul, binaryWordImage_zero]
  | succ f ih =>
    rw [binaryWordImage_succ]
    split_ifs with hw1
    · rw [hle hw1, one_smul]
    · have hne : (digits 2 (w / 2)).reverse ≠ [] := by
        simpa [digits_ne_nil_iff_ne_zero] using by omega
      rw [digits_def' one_lt_two (by omega), List.reverse_cons, List.tail_append_of_ne_nil hne,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_smul,
        ih (by omega), h _ (mod_lt _ two_pos)]

/-- The image of the number `n` under the word with the list of letters `w`, whose last letter acts
first. The number `s t n` is the image of `n` under the letter `t`. This is the form the kernel
evaluates: the two uses of `Nat.force` reduce the argument `n` and the image `s t n` to numerals.
Where syntactically identical letters act on the same number, the kernel therefore meets identical
terms `s t n`, and can reuse an earlier reduction. -/
@[expose]
def wordImage {L : Type*} (s : L → ℕ → ℕ) (w : List L) (n : ℕ) : ℕ :=
  List.rec n (fun t _ m ↦ Nat.force m fun m ↦ Nat.force (s t m) fun k ↦ k) w

/-- The empty word fixes every number. -/
@[simp]
theorem wordImage_nil {L : Type*} (s : L → ℕ → ℕ) (n : ℕ) : wordImage s [] n = n := by
  rw [wordImage]

/-- The first letter of a word acts after the others. -/
@[simp]
theorem wordImage_cons {L : Type*} (s : L → ℕ → ℕ) (t : L) (w : List L) (n : ℕ) :
    wordImage s (t :: w) n = s t (wordImage s w n) := by
  simp only [wordImage, force_eq]

/-- **Evaluation of a list of letters on numbered points.** Let `φ` number the points of a monoid
action, and let `s t` be the action of `g t` on the numbers, for each letter `t` of `w`. Then
`wordImage s w` is the action on the numbers of the product of the `g t` over `w`. -/
theorem apply_prod_map_smul {L M α : Type*} [Monoid M] [MulAction M α] {g : L → M} {s : L → ℕ → ℕ}
    {φ : α → ℕ} {w : List L} (h : ∀ t ∈ w, ∀ x, φ (g t • x) = s t (φ x)) (x : α) :
    φ ((w.map g).prod • x) = wordImage s w (φ x) := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul, wordImage_nil]
  | cons t w ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.prod_cons, mul_smul, h.1, ih h.2, wordImage_cons]

end Nat
