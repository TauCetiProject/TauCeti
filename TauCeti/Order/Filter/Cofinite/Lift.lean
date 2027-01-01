/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Find

/-!
# Lifting eventual bounds along a map

A family with values in the range of a map can be lifted along that map while satisfying every
member of a countable decreasing family of bounds eventually, along any filter on the index type
for which some function to `ℕ` tends to infinity. The bounds may depend on the family index. For
the cofinite filter on a countable type such a function always exists. This supplies a common
diagonal choice for lifting convergent families and coefficients of weighted restricted series.

`TauCeti.exists_lift_tendsto_cofinite_nhds` is the case of bounds constant in the family index,
taken from an antitone neighbourhood basis.

## Implementation notes

Let `r : ι → ℕ` tend to infinity along the filter; for the cofinite filter on a countable type, take
an injection. For each `α`, choose a lift in the bound indexed by
`Nat.findGreatest (fun m ↦ g α ∈ φ '' V m α) (r α)` whenever that image contains `g α`,
and otherwise use an arbitrary preimage. The cap `r α` makes the search finite even when the
admissible indices are unbounded; `findGreatest` also handles the empty case. For each fixed
`j`, eventually `j ≤ r α` and `g α ∈ φ '' V j α`, so the chosen index is at least `j`.
Antitonicity then puts the chosen lift in `V j α`.
-/

public section

open Filter Set

namespace TauCeti

variable {ι M N : Type*}

/-- A family with values in the range of `φ` lifts along `φ` while satisfying every decreasing bound
eventually along `l`, if its members lie in the images of those bounds eventually along `l`, and if
some function `r : ι → ℕ` tends to infinity along `l`. Bounds may vary with the family index. -/
theorem exists_lift_eventually_mem_of_tendsto_atTop {l : Filter ι} {r : ι → ℕ}
    (hr : Tendsto r l atTop) (φ : M → N) (V : ℕ → ι → Set M)
    (hV : ∀ α, Antitone (fun n ↦ V n α)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : ∀ n, ∀ᶠ α in l, g α ∈ φ '' V n α) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ ∀ n, ∀ᶠ α in l, f α ∈ V n α := by
  classical
  let n (α : ι) := Nat.findGreatest (fun m ↦ g α ∈ φ '' V m α) (r α)
  have hpick (α : ι) : ∃ x, φ x = g α ∧ (g α ∈ φ '' V (n α) α → x ∈ V (n α) α) := by
    by_cases h : g α ∈ φ '' V (n α) α
    · exact h.imp fun x hx ↦ ⟨hx.2, fun _ ↦ hx.1⟩
    · exact (hrange α).imp fun x hx ↦ ⟨hx, fun hc ↦ (h hc).elim⟩
  choose f hf using hpick
  refine ⟨f, fun α ↦ (hf α).1, fun j ↦ ?_⟩
  filter_upwards [hg j, hr.eventually_ge_atTop j] with α hα hj
  exact hV α (Nat.le_findGreatest hj hα) <|
    (hf α).2 (Nat.findGreatest_spec (P := fun m ↦ g α ∈ φ '' V m α) hj hα)

/-- A countable family with values in the range of `φ` lifts along `φ` while eventually
satisfying every decreasing bound, if its images eventually lie in the images of those bounds.
Bounds may vary with the family index. -/
theorem exists_lift_eventually_mem_cofinite [Countable ι] (φ : M → N) (V : ℕ → ι → Set M)
    (hV : ∀ α, Antitone (fun n ↦ V n α)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : ∀ n, ∀ᶠ α in cofinite, g α ∈ φ '' V n α) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ ∀ n, ∀ᶠ α in cofinite, f α ∈ V n α := by
  obtain ⟨r, hr⟩ := exists_injective_nat ι
  exact exists_lift_eventually_mem_of_tendsto_atTop
    (Nat.cofinite_eq_atTop ▸ hr.tendsto_cofinite) φ V hV g hrange hg

end TauCeti
