/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Order

/-!
# Unique maximizers of finite families

In a conditionally complete linear order, a finite family with distinct values attains its
supremum at exactly one index (`TauCeti.existsUnique_eq_iSup_of_injective`). If the supremum of
`x` is attained exactly at the index `i`, then the supremum of `x ∘ k` equals that of `x` exactly
when `k` takes the value `i` (`TauCeti.iSup_comp_eq_iSup_iff`).
-/

public section

namespace TauCeti

/-- If the maximum of `x` is attained exactly at the index `i`, then the maximum of `x ∘ k`
equals that of `x` exactly when `k` takes the value `i`. -/
theorem iSup_comp_eq_iSup_iff {α ι κ : Type*} [ConditionallyCompleteLinearOrder α] [Finite ι]
    [Nonempty κ] [Finite κ] {x : ι → α} {i : ι} (hi : ∀ j, x j = ⨆ l, x l ↔ j = i) (k : κ → ι) :
    ⨆ j, x (k j) = ⨆ l, x l ↔ i ∈ Set.range k := by
  have hle (j : ι) : x j ≤ ⨆ l, x l := le_ciSup (Finite.bddAbove_range x) j
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ x (k j))
    exact ⟨j, (hi _).1 (hj.trans h)⟩
  · rintro ⟨j, rfl⟩
    exact le_antisymm (ciSup_le fun j' ↦ hle _)
      (((hi _).2 rfl).symm.le.trans (le_ciSup (Finite.bddAbove_range fun j ↦ x (k j)) j))

/-- A family with distinct values on a nonempty finite index type attains its maximum at exactly
one index. -/
theorem existsUnique_eq_iSup_of_injective {α ι : Type*} [ConditionallyCompleteLinearOrder α]
    [Finite ι] [Nonempty ι] {x : ι → α} (hx : Function.Injective x) : ∃! i, x i = ⨆ j, x j := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  exact ⟨i, hi, fun j hj ↦ hx (hj.trans hi.symm)⟩

end TauCeti
