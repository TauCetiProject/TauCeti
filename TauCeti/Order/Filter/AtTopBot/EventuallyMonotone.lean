/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Eventually monotone functions

A function with values in a linear order that is monotone or antitone on some half-line `[N, ∞)`
stays, from some point on, on one side of any given value. In particular a real sequence with this
property has eventually one sign. Conversely, if the terms of a sequence have eventually one sign,
then its partial sums are monotone or antitone on some half-line.

## Main results

* `MonotoneOn.eventually_ge_or_eventually_le`, `AntitoneOn.eventually_ge_or_eventually_le`: a
  function that is monotone, or antitone, on `[N, ∞)` is eventually `≥ c` or eventually `≤ c`.
* `TauCeti.exists_monotoneOn_or_antitoneOn_sum_range`: the partial sums of a sequence whose terms
  are eventually nonnegative or eventually nonpositive.
-/

public section

open Filter Set

section Order

variable {α β : Type*} [Preorder α] [LinearOrder β] {f : α → β} {N : α}

/-- A function that is monotone on `[N, ∞)` is eventually `≥ c` or eventually `≤ c`. -/
theorem MonotoneOn.eventually_ge_or_eventually_le (hf : MonotoneOn f (Ici N)) (c : β) :
    (∀ᶠ x in atTop, c ≤ f x) ∨ ∀ᶠ x in atTop, f x ≤ c := by
  by_cases h : ∃ x ≥ N, c ≤ f x
  · obtain ⟨x, hx, hcx⟩ := h
    exact .inl ((eventually_ge_atTop x).mono fun y hy ↦ hcx.trans (hf hx (hx.trans hy) hy))
  · push Not at h
    exact .inr ((eventually_ge_atTop N).mono fun x hx ↦ (h x hx).le)

/-- A function that is antitone on `[N, ∞)` is eventually `≥ c` or eventually `≤ c`. -/
theorem AntitoneOn.eventually_ge_or_eventually_le (hf : AntitoneOn f (Ici N)) (c : β) :
    (∀ᶠ x in atTop, c ≤ f x) ∨ ∀ᶠ x in atTop, f x ≤ c :=
  (MonotoneOn.eventually_ge_or_eventually_le (β := βᵒᵈ) hf.dual_right (OrderDual.toDual c)).symm

end Order

namespace TauCeti

/-- If the terms of a sequence are eventually nonnegative, or eventually nonpositive, then its
partial sums are monotone, or antitone, on some half-line `[N, ∞)`. -/
theorem exists_monotoneOn_or_antitoneOn_sum_range {M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {a : ℕ → M} (ha : (∀ᶠ n in atTop, 0 ≤ a n) ∨ ∀ᶠ n in atTop, a n ≤ 0) :
    ∃ N, MonotoneOn (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) (Ici N) ∨
      AntitoneOn (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) (Ici N) := by
  obtain h | h := ha
  all_goals obtain ⟨N, hN⟩ := eventually_atTop.1 h
  · refine ⟨N, .inl (monotoneOn_nat_Ici_of_le_succ fun n hn ↦ ?_)⟩
    simpa only [Finset.sum_range_succ _ (n + 1)] using
      le_add_of_nonneg_right (hN (n + 1) (hn.trans n.le_succ))
  · refine ⟨N, .inr (antitoneOn_nat_Ici_of_succ_le fun n hn ↦ ?_)⟩
    simpa only [Finset.sum_range_succ _ (n + 1)] using
      add_le_of_nonpos_right (hN (n + 1) (hn.trans n.le_succ))

end TauCeti
