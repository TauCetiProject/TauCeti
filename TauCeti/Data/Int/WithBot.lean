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

A nonnegative element of `WithBot ℤ` is the image of a natural number, namely of the one obtained by
`WithBot.unbotD` and `Int.toNat`. This converts string functions with values in `ℤ ∪ {−∞}`, such as
those of Kashiwara crystals, into string lengths.

## Main results

* `WithBot.coe_toNat_unbotD`: the natural number of a nonnegative element maps to that element.
* `WithBot.exists_eq_natCast_of_nonneg`: a nonnegative element is the cast of a natural number.
-/

public section

namespace WithBot

/-- A nonnegative element of `WithBot ℤ` is the image of a natural number. -/
theorem coe_toNat_unbotD {a : WithBot ℤ} (ha : 0 ≤ a) :
    (((a.unbotD 0).toNat : ℤ) : WithBot ℤ) = a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at ha
  | coe n =>
    rw [WithBot.unbotD_coe, Int.toNat_of_nonneg (by exact_mod_cast ha)]

/-- A nonnegative element of `WithBot ℤ` is the cast of a natural number. -/
theorem exists_eq_natCast_of_nonneg {a : WithBot ℤ} (ha : 0 ≤ a) : ∃ k : ℕ, a = k :=
  ⟨(a.unbotD 0).toNat, ((WithBot.coe_natCast _).symm.trans (coe_toNat_unbotD ha)).symm⟩

end WithBot
