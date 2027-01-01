/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Filter.AtTopBot.Lift
public import Mathlib.Order.Filter.Cofinite

/-!
# Lifting cofinite bounds along a map

A countable family with values in the range of a map can be lifted along that map while
satisfying every member of a countable decreasing family of bounds eventually. The bounds may
depend on the family index. This is `TauCeti.exists_lift_eventually_mem_of_tendsto_atTop` for the
cofinite filter, along which an injection `ι → ℕ` tends to infinity.

`TauCeti.exists_lift_tendsto_cofinite_nhds` is the case of bounds constant in the family index,
taken from an antitone neighbourhood basis.
-/

public section

open Filter Set

namespace TauCeti

variable {ι M N : Type*}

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
