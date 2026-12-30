/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Order

/-!
# Suprema and infima of finite families

A nonempty finite subfamily of a bounded family has the same supremum as the original family exactly
when it contains a maximizer (`TauCeti.ciSup_comp_eq_ciSup_iff`), and the supremum or infimum of a
pair indexed by `Fin 2` in a semilattice with compatible `sSup` or `sInf` is the binary join or
meet (`TauCeti.iSup_fin_two`, `TauCeti.iInf_fin_two`).
-/

public section

namespace TauCeti

/-- For a family `x` bounded above and a nonempty finite index type `κ`, the maximum of `x ∘ k`
equals the supremum of `x` exactly when some `k j` maximizes `x`. -/
theorem ciSup_comp_eq_ciSup_iff {α ι κ : Type*} [ConditionallyCompleteLinearOrder α]
    [Nonempty κ] [Finite κ] {x : ι → α} (hx : BddAbove (Set.range x)) (k : κ → ι) :
    ⨆ j, x (k j) = ⨆ l, x l ↔ ∃ j, x (k j) = ⨆ l, x l := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ x (k j))
    exact ⟨j, hj.trans h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (ciSup_le fun l ↦ le_ciSup hx (k l))
      (hj.symm.le.trans (le_ciSup (Finite.bddAbove_range fun l ↦ x (k l)) j))

/-- The supremum of a pair `f : Fin 2 → α` is `f 0 ⊔ f 1`. -/
@[to_dual /-- The infimum of a pair `f : Fin 2 → α` is `f 0 ⊓ f 1`. -/]
theorem iSup_fin_two {α : Type*} [SemilatticeSup α] [OrderSupSet α] (f : Fin 2 → α) :
    (⨆ i : Fin 2, f i) = f 0 ⊔ f 1 := by
  have hr : Set.range f = {f 0, f 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [iSup, hr, sSup_pair]

end TauCeti
