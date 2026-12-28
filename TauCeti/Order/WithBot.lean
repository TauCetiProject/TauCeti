/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Directed
public import Mathlib.Order.WithBot
import Mathlib.Data.Nat.Cast.WithTop

/-!
# Coercions into `WithTop` and `WithBot`: lower bounds, truncation and natural numbers

In a downward directed order `α`, every element of `WithTop α` lies above the coercion of some
element of `α` below any given bound. This brings finitely many elements of `WithTop α` down to a
common coercion that is itself bounded, for instance a common exponent `m ≤ -1` below the orders
of several meromorphic functions. In a nonempty linear order, truncating a `WithTop α` element at
`(s : WithTop α)` gives a finite value, which `WithTop.untopA` recovers and which is monotone in
`s`. A function with values in `WithTop α` is finite exactly where some coercion bounds it from
above. The elements of `WithBot ℕ` other than `⊥` are the casts of natural numbers. In general the
coercion of `α` into `WithBot α` or `WithTop α` reaches everything except the adjoined element.

## Main results

* `WithTop.exists_le_and_coe_le`: for `x : WithTop α` and `a : α` there is `b ≤ a` with `↑b ≤ x`.
* `WithTop.coe_untopA_min`: the truncation `min (a : WithTop α) x` is the coercion of its
  `WithTop.untopA`.
* `WithTop.monotone_untopA_min_coe`: `s ↦ (min (s : WithTop α) τ).untopA` is monotone.
* `WithTop.iUnion_setOf_le_coe`: `⋃ a : α, {x | f x ≤ a} = {x | f x < ⊤}`.
* `WithBot.ne_bot_iff_exists_natCast`: `w : WithBot ℕ` is not `⊥` exactly when `w = n` for some
  `n : ℕ`.
* `WithBot.range_coe_eq_compl`, `WithTop.range_coe_eq_compl`: the range of the coercion is the
  complement of the adjoined element.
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

/-- The truncation `min (a : WithTop α) x` is not `⊤`, so `WithTop.untopA` recovers it. -/
@[simp]
theorem coe_untopA_min [LinearOrder α] [Nonempty α] (a : α) (x : WithTop α) :
    ((min (a : WithTop α) x).untopA : WithTop α) = min (a : WithTop α) x := by
  rw [untopA_eq_untop (ne_top_of_le_ne_top coe_ne_top (min_le_left _ _)), coe_untop]

/-- Unwrapping the truncation `min (s : WithTop α) τ` via `WithTop.untopA` is monotone in `s`. -/
theorem monotone_untopA_min_coe [LinearOrder α] [Nonempty α] (τ : WithTop α) :
    Monotone fun s : α ↦ (min (s : WithTop α) τ).untopA :=
  fun _ _ hst ↦ WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top inf_le_left)
    (inf_le_inf_right τ (WithTop.coe_le_coe.mpr hst))

/-- A function with values in `WithTop α` is finite exactly where it is at most the coercion of some
element of `α`. -/
theorem iUnion_setOf_le_coe [Preorder α] {β : Type*} (f : β → WithTop α) :
    ⋃ a : α, {x | f x ≤ a} = {x | f x < ⊤} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, ha⟩ ↦ ha.trans_lt (coe_lt_top a), fun hx ↦ ?_⟩
  lift f x to α using WithTop.lt_top_iff_ne_top.1 hx with a
  exact ⟨a, le_rfl⟩

/-- The elements of `α` are the elements of `WithTop α` other than `⊤`. -/
theorem range_coe_eq_compl (α : Type*) : Set.range ((↑) : α → WithTop α) = {⊤}ᶜ := by
  ext x
  cases x <;> simp

end WithTop

namespace WithBot

/-- An element of `WithBot ℕ` is not `⊥` exactly when it is the cast of a natural number. This is
`WithBot.ne_bot_iff_exists` with the coercion `WithBot.some` replaced by `Nat.cast`. -/
theorem ne_bot_iff_exists_natCast {w : WithBot ℕ} : w ≠ ⊥ ↔ ∃ n : ℕ, w = n := by
  simp only [ne_bot_iff_exists, Nat.cast_withBot, eq_comm]

/-- The elements of `α` are the elements of `WithBot α` other than `⊥`. -/
theorem range_coe_eq_compl (α : Type*) : Set.range ((↑) : α → WithBot α) = {⊥}ᶜ := by
  ext x
  cases x <;> simp

end WithBot
