/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Two-term recurrences from a linear relation

Let `r 0, …, r (k - 1)` be linearly independent over a semiring without zero divisors. If the
combination of the `r b` with coefficients `d b * α b + d (b + 1) * β b` is zero and no `β b` is
zero, then `d 0 = 0` implies that all of `d 0, …, d k` are zero. This is the uniqueness argument for
vectors killed by an operator that maps each vector of a family to a combination of two consecutive
vectors of an independent family.

## Main results

* `LinearIndepOn.eq_zero_of_sum_range_smul_eq_zero`: the vanishing of `d 0, …, d k`.
-/

public section

open Finset

/-- If `∑_(b < k) (d b * α b + d (b + 1) * β b) • r b = 0` with `r 0, …, r (k - 1)` linearly
independent over a semiring without zero divisors, `d 0 = 0` and `β b ≠ 0` for `b < k`, then
`d b = 0` for all `b ≤ k`. -/
theorem LinearIndepOn.eq_zero_of_sum_range_smul_eq_zero {R M : Type*} [Semiring R]
    [NoZeroDivisors R] [AddCommMonoid M] [Module R M] {k : ℕ} {r : ℕ → M}
    (hr : LinearIndepOn R r (range k : Set ℕ)) {d α β : ℕ → R}
    (h : ∑ b ∈ range k, (d b * α b + d (b + 1) * β b) • r b = 0) (h0 : d 0 = 0)
    (hβ : ∀ b < k, β b ≠ 0) {b : ℕ} (hb : b ≤ k) : d b = 0 := by
  have hc := linearIndepOn_finset_iffₛ.mp hr _ 0 (h.trans (by simp))
  induction b with
  | zero => exact h0
  | succ b ih =>
    have := hc b (mem_range.mpr (by omega))
    rw [ih (by omega), zero_mul, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right (hβ b (by omega))
