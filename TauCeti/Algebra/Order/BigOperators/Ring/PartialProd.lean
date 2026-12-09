/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Signs of the factors of nonnegative partial products

`TauCeti.forall_pos_or_exists_eq_zero_of_prod_range_nonneg`: in a linearly ordered semiring, if
every partial product `∏ k < n, f k` of a sequence is nonnegative, then either every term is
positive or some term vanishes. The first nonpositive term cannot be negative, since the partial
product before it is positive.
-/

public section

open Finset

namespace TauCeti

/-- If every partial product of a sequence in a linearly ordered semiring is nonnegative, then
either every term is positive or some term vanishes. -/
theorem forall_pos_or_exists_eq_zero_of_prod_range_nonneg {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {f : ℕ → R} (h : ∀ n, 0 ≤ ∏ k ∈ range n, f k) :
    (∀ k, 0 < f k) ∨ ∃ k, f k = 0 := by
  by_contra! H
  obtain ⟨hex, hne⟩ := H
  classical
  let k₀ := Nat.find hex
  have hk₀ : f k₀ < 0 := (Nat.find_spec hex).lt_of_ne (hne k₀)
  have hlt : 0 < ∏ j ∈ range k₀, f j := prod_pos fun j hj ↦
    not_le.1 (Nat.find_min hex (mem_range.1 hj))
  have := h (k₀ + 1)
  rw [prod_range_succ] at this
  exact (mul_neg_of_pos_of_neg hlt hk₀).not_ge this

end TauCeti
