/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
import TauCeti.Data.Set.Card

/-!
# Families with prescribed multiplicities

For a function `m : α → ℕ∞` and a set `U` in `α`, there is a family of points of `U` in which each
`z ∈ U` occurs exactly `m z` times (`Set.exists_encard_fiber_eq`). For `m` the order of vanishing of
a function, this lists the zeros of the function in `U` with multiplicity.
-/

public section

namespace Set

/-- **Families with prescribed multiplicities**: for `m : α → ℕ∞` there is a family `(aᵢ)` of points
of `U` in which each `z ∈ U` occurs exactly `m z` times. -/
theorem exists_encard_fiber_eq.{u} {α : Type u} (U : Set α) (m : α → ℕ∞) :
    ∃ (ι : Type u) (a : ι → α), (∀ i, a i ∈ U) ∧ ∀ z ∈ U, {i | a i = z}.encard = m z := by
  refine ⟨Σ z : U, {k : ℕ | (k : ℕ∞) < m z}, fun i ↦ i.1, fun i ↦ i.1.property, fun z hz ↦ ?_⟩
  have h := encard_setOf_sigma_fst_eq (fun z : U ↦ {k : ℕ | (k : ℕ∞) < m z}) ⟨z, hz⟩
  simpa only [Subtype.ext_iff, ENat.card_coe_set_eq, encard_setOf_natCast_lt] using h

end Set
