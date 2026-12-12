/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Tactic.Positivity

/-!
# Preorder bounds for finite expectations

Lower and upper bounds for `Finset.expect` (`𝔼`) in a preordered `ℚ≥0`-module whose addition and
nonnegative rational scalar multiplication are monotone (`IsOrderedAddMonoid E` and
`PosSMulMono ℚ≥0 E`), without requiring antisymmetry:

* `TauCeti.expect_nonneg`: the expectation of nonnegative terms over any finset is nonnegative.
* `TauCeti.expect_le`: the expectation over a nonempty finset of terms bounded above by `c` is at
  most `c`.
* `TauCeti.expect_le_of_nonneg`: the expectation over any finset (including empty, where it is `0`)
  of terms bounded above by a nonnegative bound `c` is at most `c`.
-/

public section

open scoped BigOperators

namespace TauCeti

section Order

variable {ι E : Type*} [AddCommMonoid E] [Preorder E] [IsOrderedAddMonoid E]
  [Module ℚ≥0 E] [PosSMulMono ℚ≥0 E] {s : Finset ι} {f : ι → E} {c : E}

/-- The expectation of nonnegative terms over any finset (including empty) is nonnegative, in any
preordered `ℚ≥0`-module with monotone addition and nonnegative rational scaling (generalizing
Mathlib's `Finset.expect_nonneg` by dropping antisymmetry). -/
theorem expect_nonneg (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ 𝔼 i ∈ s, f i := by
  rw [Finset.expect]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg hf)

/-- The expectation over a nonempty finset of terms bounded above by `c` is at most `c`, in any
preordered `ℚ≥0`-module with monotone addition and nonnegative rational scaling (generalizing
Mathlib's `Finset.expect_le` by dropping antisymmetry). -/
theorem expect_le (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rw [Finset.expect]
  have hle := smul_le_smul_of_nonneg_left (a := (s.card : ℚ≥0)⁻¹)
    (Finset.sum_le_card_nsmul s f c hf) (by positivity)
  rwa [← Nat.cast_smul_eq_nsmul ℚ≥0, inv_smul_smul₀ (by exact_mod_cast hs.card_ne_zero)] at hle

/-- The expectation over any finset (including empty, where the expectation is `0`) of terms
bounded above by a nonnegative bound `c` is at most `c`, in any preordered `ℚ≥0`-module with
monotone addition and nonnegative rational scaling. -/
theorem expect_le_of_nonneg (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · exact expect_le hs hf

end Order

end TauCeti
