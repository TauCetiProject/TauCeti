/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Tactic.Linarith

/-!
# Lower bounds by a negated quotient

For `0 < b`, the integers `c` with `0 ≤ b * c + a` are those with `-(a / b) ≤ c`, where `a / b`
is the floor quotient. The same holds for `c` in `WithTop ℤ`, where `c = ⊤` satisfies both sides.
This is how a bound on orders after a pullback that multiplies orders by `b` descends: the order
`c` of a meromorphic function becomes `b * c`, and a correction `a` is added.

## Main results

* `Int.neg_ediv_le_iff_mul_add_nonneg`: `-(a / b) ≤ c ↔ 0 ≤ b * c + a` for `0 < b`.
* `WithTop.coe_neg_ediv_le_iff_mul_add_nonneg`: the same for `c : WithTop ℤ`.
-/

public section

/-- For `0 < b`, the integers `c` with `0 ≤ b * c + a` are those with `-(a / b) ≤ c`. -/
theorem Int.neg_ediv_le_iff_mul_add_nonneg {a b c : ℤ} (hb : 0 < b) :
    -(a / b) ≤ c ↔ 0 ≤ b * c + a := by
  rw [neg_le, Int.le_ediv_iff_mul_le hb]
  constructor <;> intro h <;> linarith

/-- For `0 < b`, the elements `c` of `WithTop ℤ` with `0 ≤ b * c + a` are those with
`-(a / b) ≤ c`. -/
theorem WithTop.coe_neg_ediv_le_iff_mul_add_nonneg {a b : ℤ} {c : WithTop ℤ} (hb : 0 < b) :
    ((-(a / b) : ℤ) : WithTop ℤ) ≤ c ↔ 0 ≤ (b : WithTop ℤ) * c + a := by
  induction c with
  | top => simp [WithTop.mul_top (WithTop.coe_ne_zero.mpr hb.ne')]
  | coe c => exact_mod_cast Int.neg_ediv_le_iff_mul_add_nonneg hb
