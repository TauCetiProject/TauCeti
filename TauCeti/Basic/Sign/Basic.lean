/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic

/-!
# Signs and alternating factors

Multiplying by `(-1) ^ n` multiplies the sign by `(-1) ^ n` (`sign_neg_one_pow_mul`). Unlike
`sign_mul`, this needs no strict order: an ordered additive group structure suffices.
-/

public section

open SignType

variable {α : Type*} [Ring α] [Preorder α] [DecidableLT α] [AddLeftStrictMono α]

/-- Multiplying by `(-1) ^ n` keeps the sign for even `n` and flips it for odd `n`. -/
theorem sign_neg_one_pow_mul (n : ℕ) (a : α) : sign ((-1) ^ n * a) = (-1) ^ n * sign a := by
  rcases n.even_or_odd with hn | hn
  · simp [hn.neg_one_pow]
  · simp [hn.neg_one_pow, Left.sign_neg]
