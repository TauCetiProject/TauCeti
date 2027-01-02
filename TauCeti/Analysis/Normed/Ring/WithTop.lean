/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Order.WithBot

/-!
# Powers with an exponent that may be infinite

For an element `r` of a normed ring and `t : WithTop ℕ`, the expression
`(t.map (r ^ ·)).untopD 0` is the power `r ^ t`, read as `0` at `t = ∞`. This is the integrand of
the generating function of a random time that may be infinite. For `‖r‖ ≤ 1` its norm is at most
`1`.

## Main results

* `WithTop.norm_untopD_map_pow_le_one`: the bound `‖r ^ t‖ ≤ 1` for `‖r‖ ≤ 1`.
-/

public section

namespace WithTop

/-- For `‖r‖ ≤ 1` the powers `r ^ t` with `t : WithTop ℕ`, read as `0` at `t = ∞`, have norm at most
`1`. -/
theorem norm_untopD_map_pow_le_one {R : Type*} [SeminormedRing R] [NormOneClass R] {r : R}
    (hr : ‖r‖ ≤ 1) (t : WithTop ℕ) : ‖(t.map (r ^ ·)).untopD 0‖ ≤ 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [map_coe, untopD_coe]
    exact (norm_pow_le r k).trans (pow_le_one₀ (norm_nonneg r) hr)

end WithTop
