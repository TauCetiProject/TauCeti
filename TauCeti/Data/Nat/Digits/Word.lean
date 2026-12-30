/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import TauCeti.Data.Nat.Bit.Field

/-!
# Words encoded by the digits of a natural number

A word in some letters can be stored as a natural number `w`: its digits in a base `B`, read from
the most significant one, are the letters, so that in base `4` the number `0x1e` encodes the word
`1, 3, 2`, and `0` encodes the empty word. If the letters stand for elements of a monoid, the word
stands for their product `((Nat.digits B w).reverse.map g).prod` in that order, whose last letter
acts first. No word starts with the letter `0`.

This file evaluates such a product on a point when the points are numbered and the action of each
letter is given as a function on the numbers. As with `Nat.binaryWordImage`, which is for words in
two letters below a leading digit `1`, the evaluation `Nat.digitsWordImage` only computes with
natural numbers, in a form that costs the kernel few reduction steps, so that a statement about
many words can be checked by `decide`.

## Main definitions

* `Nat.digitsWordImage`: the image of a number under a word, for given images under the letters.

## Main results

* `Nat.digitsWordImage_zero`, `Nat.digitsWordImage_succ`: the equations of the recursion.
* `Nat.apply_prod_map_reverse_digits_smul`: `Nat.digitsWordImage` computes the action of the
  product of the letters.
-/

public section

namespace Nat

/-- The image of the number `n` under the word encoded by the digits of `w` in base `B`, read with
at most `f` letters: `digitsWordImage B s f w n`. The number `s t n` is the image of `n` under the
letter `t`, and the letter of the lowest digit acts first. This is the form the kernel evaluates:
the word and the image are passed through `Nat.force`, so that the kernel reduces them to numerals
before the next letter is read. Reasoning uses `Nat.digitsWordImage_zero` and
`Nat.digitsWordImage_succ`. -/
@[expose]
def digitsWordImage (B : ℕ) (s : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ n ↦ n) fun _ ih w n ↦
    Nat.rec n (fun _ _ ↦ Nat.force (Nat.div w B) fun v ↦
      Nat.force (s (Nat.mod w B) n) (ih v)) w

/-- With no letter left to read, the image of a number is the number itself. -/
@[simp]
theorem digitsWordImage_zero (B : ℕ) (s : ℕ → ℕ → ℕ) (w n : ℕ) :
    digitsWordImage B s 0 w n = n := by
  -- the recursor is at `0`, where it returns its last argument
  rfl

/-- One step of the evaluation: the letter of the lowest digit acts, and the remaining digits are
read from `w / B` with at most `f` letters. The evaluation stops when the remaining number is `0`
or when no letter is left to read, whichever comes first. -/
theorem digitsWordImage_succ (B : ℕ) (s : ℕ → ℕ → ℕ) (f w n : ℕ) :
    digitsWordImage B s (f + 1) w n =
      if w = 0 then n else digitsWordImage B s f (w / B) (s (w % B) n) := by
  rcases w with _ | w
  -- for the word `0` the inner recursor returns `n`
  · rfl
  · rw [ite_eq_right (succ_ne_zero w)]
    -- both recursors are at a successor; this is the step of the recursion that reads a letter
    change Nat.force (Nat.div (w + 1) B) (fun v ↦
      Nat.force (s (Nat.mod (w + 1) B) n) (digitsWordImage B s f v)) = _
    rw [Nat.force_eq, Nat.force_eq]
    -- `Nat.div` and `Nat.mod` are the functions that `/` and `%` unfold to
    rfl

/-- **Evaluation of a word on numbered points.** Let `φ` number the points of a monoid action, and
let `s t` be the action of the letter `g t` on the numbers, for the digits `t < B`. Then
`digitsWordImage B s f w` is the action on the numbers of the product of the letters `g t` over the
digits `t` of `w` in base `B`, if `w < B ^ f`. For `2 ≤ B` this bound says that `w` has at most
`f` digits; for `B ≤ 1` it leaves only the empty word `w = 0`. -/
theorem apply_prod_map_reverse_digits_smul {M α : Type*} [Monoid M] [MulAction M α] {B : ℕ}
    {g : ℕ → M} {s : ℕ → ℕ → ℕ} {φ : α → ℕ} (h : ∀ t < B, ∀ x, φ (g t • x) = s t (φ x))
    {f w : ℕ} (hw : w < B ^ f) (x : α) :
    φ (((digits B w).reverse.map g).prod • x) = digitsWordImage B s f w (φ x) := by
  induction f generalizing w x with
  | zero =>
    obtain rfl : w = 0 := by simpa using hw
    simp
  | succ f ih =>
    rw [digitsWordImage_succ]
    split_ifs with hw0
    · simp [hw0]
    · -- in base `0` or `1` only `w = 0` satisfies the bound
      have hB : 1 < B := lt_of_not_ge fun hB ↦ hw0 <| by
        simpa using hw.trans_le (Nat.pow_le_pow_left hB (f + 1))
      have hdiv : w / B < B ^ f := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
      rw [digits_def' hB (pos_of_ne_zero hw0), ← h _ (mod_lt _ (by omega)), ← ih hdiv]
      simp [mul_smul]

end Nat
