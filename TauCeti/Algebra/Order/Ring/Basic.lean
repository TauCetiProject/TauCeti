/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequalities in ordered rings

For `0 ≤ c` and `1 ≤ p` in a linearly ordered commutative ring, a lower bound `-c < a * p` gives
`-c < a`, since multiplying a negative `a` by `p ≥ 1` only decreases it. With `c` the dimension
of the space, this is the exponent step showing that a power `‖x‖ ^ a` which is locally `Lᵖ` is
also locally integrable.

In an ordered semiring, for `s, t ≥ 0` and `i + j ≤ M`, the product `(1 + s) ^ i (1 + t) ^ j` is
at most `(1 + s + t) ^ M`. This combines polynomial weights in two variables into one, as in
decay estimates in `1 + ‖ξ‖ + ‖m‖`.

In a linearly ordered semifield, for `0 < ε ≤ 1`, a comparison `ε b ≤ a` gives
`1 + b ≤ ε⁻¹ (1 + a)`: a weight `1 + ‖η‖` is controlled by `1 + ‖m‖` when `ε ‖η‖ ≤ ‖m‖`. In
the same setting a factor `F` growing at most like `(1 + a) ^ N` times a factor `G` decaying like
`(1 + a) ^ (-(N + r))` decays like `(1 + a) ^ (-r)`, the bookkeeping of the terms of lattice series
in such decay estimates.

## Main results

* `TauCeti.neg_lt_of_neg_lt_mul`: `-c < a` from `-c < a * p` for `0 ≤ c` and `1 ≤ p`.
* `TauCeti.one_add_pow_mul_one_add_pow_le`: `(1 + s) ^ i (1 + t) ^ j ≤ (1 + s + t) ^ M` for
  `s, t ≥ 0` and `i + j ≤ M`.
* `TauCeti.one_add_le_inv_mul_one_add`: `1 + b ≤ ε⁻¹ (1 + a)` from `ε b ≤ a` for `0 < ε ≤ 1`.
* `TauCeti.mul_mul_mul_le_of_le_mul_one_add_pow`: `t (κ F G) ≤ κ M C (1 + a) ^ (-r)` from
  `t F ≤ M (1 + a) ^ N` and `(1 + a) ^ (N + r) G ≤ C`.
-/

public section

namespace TauCeti

/-- For `c ≥ 0` and `p ≥ 1`, the condition `a p > -c` implies `a > -c`, since multiplying a
negative `a` by `p` only decreases it. With `c` the dimension of the space: when `‖x‖ ^ a` is
locally `Lᵖ`, it is also locally integrable. -/
theorem neg_lt_of_neg_lt_mul {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a p c : α} (hc : 0 ≤ c) (hp : 1 ≤ p) (h : -c < a * p) : -c < a := by
  nlinarith

/-- `(1 + s) ^ i (1 + t) ^ j ≤ (1 + s + t) ^ M` for `s, t ≥ 0` and `i + j ≤ M`. -/
theorem one_add_pow_mul_one_add_pow_le {α : Type*} [Semiring α] [PartialOrder α]
    [IsOrderedRing α] {s t : α} (hs : 0 ≤ s) (ht : 0 ≤ t) {i j M : ℕ} (h : i + j ≤ M) :
    (1 + s) ^ i * (1 + t) ^ j ≤ (1 + s + t) ^ M := by
  have hs' : 0 ≤ 1 + s := add_nonneg zero_le_one hs
  have ht' : 0 ≤ 1 + t := add_nonneg zero_le_one ht
  have hst : 1 + t ≤ 1 + s + t := by rw [add_right_comm]; exact le_add_of_nonneg_right hs
  calc (1 + s) ^ i * (1 + t) ^ j ≤ (1 + s + t) ^ i * (1 + s + t) ^ j :=
        mul_le_mul (pow_le_pow_left₀ hs' (le_add_of_nonneg_right ht) i)
          (pow_le_pow_left₀ ht' hst j) (pow_nonneg ht' j) (pow_nonneg (ht'.trans hst) i)
    _ = (1 + s + t) ^ (i + j) := (pow_add _ _ _).symm
    _ ≤ (1 + s + t) ^ M :=
        pow_le_pow_right₀ ((le_add_of_nonneg_right ht).trans' (le_add_of_nonneg_right hs)) h

/-- For `0 < ε ≤ 1`, the comparison `ε b ≤ a` gives `1 + b ≤ ε⁻¹ (1 + a)`. -/
theorem one_add_le_inv_mul_one_add {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b ε : α} (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ε * b ≤ a) :
    1 + b ≤ ε⁻¹ * (1 + a) := by
  rw [le_inv_mul_iff₀ hε, mul_add, mul_one]
  exact add_le_add hε1 h

/-- **Trading a polynomial weight for decay.** If `t F ≤ M (1 + a) ^ N` and
`(1 + a) ^ (N + r) G ≤ C`, then `t (κ F G) ≤ κ M C (1 + a) ^ (-r)`: the growth of `F` in `1 + a`
is absorbed by the faster decay of `G`, leaving `r` powers of decay. -/
theorem mul_mul_mul_le_of_le_mul_one_add_pow {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a t κ F G M C : α} {N r : ℕ} (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hF : t * F ≤ M * (1 + a) ^ N)
    (hC : (1 + a) ^ (N + r) * G ≤ C) :
    t * (κ * F * G) ≤ κ * M * C * ((1 + a) ^ r)⁻¹ := by
  have hr : 0 < (1 + a) ^ r := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ha) r
  calc t * (κ * F * G) = κ * (t * F) * G := by ring
    _ ≤ κ * (M * (1 + a) ^ N) * G := by gcongr
    _ = κ * M * ((1 + a) ^ (N + r) * G) * ((1 + a) ^ r)⁻¹ := by
      rw [pow_add, mul_right_comm ((1 + a) ^ N), mul_assoc _ _ ((1 + a) ^ r)⁻¹,
        mul_inv_cancel_right₀ hr.ne']
      ring
    _ ≤ κ * M * C * ((1 + a) ^ r)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (mul_nonneg hκ hM))
        (inv_nonneg.2 hr.le)

end TauCeti
