/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Nonnegative elements of `WithBot ℤ`

The nonnegative elements of `ℤ ∪ {−∞}` are the natural numbers. This is used for string functions
with values in `ℤ ∪ {−∞}`, such as those of seminormal Kashiwara crystals.

## Main results

* `WithBot.exists_eq_natCast_of_nonneg`: a nonnegative element of `WithBot ℤ` is the cast of a
  natural number.
-/

public section

namespace WithBot

/-- A nonnegative element of `WithBot ℤ` is the cast of a natural number. -/
theorem exists_eq_natCast_of_nonneg {a : WithBot ℤ} (ha : 0 ≤ a) : ∃ k : ℕ, a = k := by
  induction a with
  | bot => simp at ha
  | coe a =>
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (WithBot.coe_nonneg.1 ha)
    exact ⟨k, WithBot.coe_natCast k⟩

end WithBot
