/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Ring

/-!
# Induction on integrability exponents

A Sobolev embedding raises an integrability exponent `s` to any `t ≥ s` with `1/s ≤ 1/t + ν`, where
`ν = 1/n` in dimension `n`. An elliptic bootstrap alternates such a gain with a regularity estimate,
until a prescribed exponent `q` is reached. The induction principle of this file is the exponent
bookkeeping of that argument: a property of exponents that passes from `s` to every such `t`
between `p` and `q` passes from `p` to `q`, because finitely many steps of size `ν` cover the
interval `[1/q, 1/p]`.

## Main declarations

* `ENNReal.induction_of_inv_le_inv_add`: the induction principle.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16, whose proof iterates the Sobolev embedding in this way.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- **Induction on integrability exponents.** Let `0 < p ≤ q` be extended exponents and let `ν > 0`.
If a property holds at `p`, and passes from `s` to `t` whenever `p ≤ s ≤ t ≤ q` and
`1/s ≤ 1/t + ν`, then it holds at `q`. -/
theorem induction_of_inv_le_inv_add {P : ℝ≥0∞ → Prop} {p q ν : ℝ≥0∞} (hp : p ≠ 0) (hν : ν ≠ 0)
    (hpq : p ≤ q) (base : P p)
    (step : ∀ s t, p ≤ s → s ≤ t → t ≤ q → s⁻¹ ≤ t⁻¹ + ν → P s → P t) : P q := by
  -- `k` steps reach every exponent `t` with `1/p ≤ 1/t + k ν`.
  have key (k : ℕ) : ∀ t, p ≤ t → t ≤ q → p⁻¹ ≤ t⁻¹ + k * ν → P t := by
    induction k with
    | zero =>
      intro t hpt _ hk
      rw [Nat.cast_zero, zero_mul, add_zero, ENNReal.inv_le_inv] at hk
      exact hk.antisymm hpt ▸ base
    | succ k ih =>
      intro t hpt htq hk
      -- The last step starts at `s` with `1/s = min (1/p) (1/t + ν)`.
      have hs : ((min p⁻¹ (t⁻¹ + ν))⁻¹)⁻¹ = min p⁻¹ (t⁻¹ + ν) := inv_inv _
      have hst : (min p⁻¹ (t⁻¹ + ν))⁻¹ ≤ t := by
        rw [← ENNReal.inv_le_inv, hs]
        exact le_min (ENNReal.inv_le_inv.2 hpt) le_self_add
      have hps : p ≤ (min p⁻¹ (t⁻¹ + ν))⁻¹ := by
        rw [← ENNReal.inv_le_inv, hs]
        exact min_le_left _ _
      refine step _ t hps hst htq (hs.trans_le (min_le_right _ _))
        (ih _ hps (hst.trans htq) ?_)
      rw [hs, ← min_add_add_right]
      refine le_min le_self_add (hk.trans_eq ?_)
      push_cast
      ring
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hν (ENNReal.inv_ne_top.2 hp)
  exact key k q hpq le_rfl (hk.le.trans le_add_self)

end ENNReal
