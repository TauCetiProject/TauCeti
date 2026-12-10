/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.Directed
public import Mathlib.Order.WithBot

/-!
# Lower bounds, truncation monotonicity, and bounded addition in `WithTop` and `WithBot`

In a downward directed order `α`, every element of `WithTop α` lies above the coercion of some
element of `α` below any given bound. This brings finitely many elements of `WithTop α` down to a
common coercion that is itself bounded, for instance a common exponent `m ≤ -1` below the orders
of several meromorphic functions. In a nonempty linear order, truncating a `WithTop α` element at
`(s : WithTop α)` and unwrapping via `WithTop.untopA` is monotone in `s`. Finally, addition in
`WithBot (WithTop α)` and `WithBot ℕ∞` preserves the strict upper bound `< ⊤`.

## Main results

* `WithTop.exists_le_and_coe_le`: for `x : WithTop α` and `a : α` there is `b ≤ a` with `↑b ≤ x`.
* `WithTop.monotone_untopA_min_coe`: `s ↦ (min (s : WithTop α) τ).untopA` is monotone.
* `WithBot.add_lt_top_of_lt_top` and `ENat.WithBot.add_lt_top_of_lt_top`: addition in
  `WithBot (WithTop α)` and `WithBot ℕ∞` stays `< ⊤` when both summands are `< ⊤`.
-/

public section

namespace WithTop

variable {α : Type*}

/-- In a downward directed order, every `x : WithTop α` lies above the coercion of some element
below any given `a : α`. -/
theorem exists_le_and_coe_le [Preorder α] [IsCodirectedOrder α] (x : WithTop α) (a : α) :
    ∃ b : α, b ≤ a ∧ (b : WithTop α) ≤ x := by
  induction x with
  | top => exact ⟨a, le_rfl, le_top⟩
  | coe k =>
    obtain ⟨b, hbk, hba⟩ := exists_le_le k a
    exact ⟨b, hba, coe_le_coe.2 hbk⟩

/-- Unwrapping the truncation `min (s : WithTop α) τ` via `WithTop.untopA` is monotone in `s`. -/
theorem monotone_untopA_min_coe [LinearOrder α] [Nonempty α] (τ : WithTop α) :
    Monotone fun s : α ↦ (min (s : WithTop α) τ).untopA :=
  fun _ _ hst ↦ WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top inf_le_left)
    (inf_le_inf_right τ (WithTop.coe_le_coe.mpr hst))

end WithTop

namespace WithBot

/-- Addition in `WithBot (WithTop α)` stays strictly below `⊤` when both summands are below `⊤`. -/
theorem add_lt_top_of_lt_top {α : Type*} [Add α] [LT α] {x y : WithBot (WithTop α)}
    (hx : x < ⊤) (hy : y < ⊤) : x + y < ⊤ := by
  cases x with
  | bot => simp [← WithBot.coe_top]
  | coe x =>
    cases y with
    | bot => simp [← WithBot.coe_top]
    | coe y =>
      simp only [← WithBot.coe_add, ← WithBot.coe_top, WithBot.coe_lt_coe,
        WithTop.add_lt_top] at hx hy ⊢
      exact ⟨hx, hy⟩

end WithBot

namespace ENat.WithBot

/-- Addition in `WithBot ℕ∞` stays strictly below `⊤` when both summands are below `⊤`. -/
theorem add_lt_top_of_lt_top {x y : WithBot ℕ∞} (hx : x < ⊤) (hy : y < ⊤) : x + y < ⊤ := by
  cases x with
  | bot => simp [← WithBot.coe_top]
  | coe x =>
    cases y with
    | bot => simp [← WithBot.coe_top]
    | coe y =>
      simp only [← WithBot.coe_add, ← WithBot.coe_top, WithBot.coe_lt_coe,
        ENat.add_lt_top] at hx hy ⊢
      exact ⟨hx, hy⟩

end ENat.WithBot
