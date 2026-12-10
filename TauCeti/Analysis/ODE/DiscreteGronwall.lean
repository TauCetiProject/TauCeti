/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A discrete Grönwall inequality with normalized errors

If `u (i + 1) ≤ c i * (u i + (∏ j < i, c j) * ε i)` for nonnegative `c i` and all `i < n`, then
`u n ≤ (∏ j < n, c j) * (u 0 + ∑ j < n, ε j)`: each error, measured in units of the product of
the constants so far, is added once to the initial value. This is the normalized form of
Mathlib's `discrete_gronwall_prod_general` (with `b i = (∏ j ≤ i, c j) * ε i`), on a bounded
range of indices, which is how iterated one-step estimates are usually stated.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- **Discrete Grönwall inequality with normalized errors.** If
`u (i + 1) ≤ c i * (u i + (∏ j < i, c j) * ε i)` with `0 ≤ c i` for every `i < n`, then
`u n ≤ (∏ j < n, c j) * (u 0 + ∑ j < n, ε j)`. -/
theorem discrete_gronwall_prod_mul_add_sum_range {u c ε : ℕ → R} {n : ℕ}
    (hc : ∀ i < n, 0 ≤ c i)
    (hu : ∀ i < n, u (i + 1) ≤ c i * (u i + (∏ j ∈ range i, c j) * ε i)) :
    u n ≤ (∏ j ∈ range n, c j) * (u 0 + ∑ j ∈ range n, ε j) := by
  induction n with
  | zero => simp
  | succ i ih =>
    have hprev := ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj))
    calc
      _ ≤ c i * (u i + (∏ j ∈ range i, c j) * ε i) := hu i (Nat.lt_succ_self i)
      _ ≤ c i * ((∏ j ∈ range i, c j) * (u 0 + ∑ j ∈ range i, ε j) +
          (∏ j ∈ range i, c j) * ε i) := by
        have := hc i (Nat.lt_succ_self i)
        gcongr
      _ = _ := by rw [prod_range_succ, sum_range_succ]; ring

end TauCeti
