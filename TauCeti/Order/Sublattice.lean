/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Sublattice

/-!
# Sublattices

A sublattice of a modular lattice is modular, since its supremum and infimum are those of the
ambient lattice. For instance, the subspaces invariant under an endomorphism
(`Module.End.invtSubmodule`) form a modular lattice.

## Main results

* `Sublattice.instIsModularLatticeCoe`: a sublattice of a modular lattice is modular.
* `Sublattice.supIrred_coe`: in a sublattice that is a lower set, sup-irreducibility can be
  tested in the ambient lattice.
-/

public section

namespace Sublattice

/-- A sublattice of a modular lattice inherits a modular lattice structure. -/
instance instIsModularLatticeCoe {α : Type*} [Lattice α] [IsModularLattice α]
    (L : Sublattice α) : IsModularLattice L :=
  ⟨fun {_} y {_} h ↦ IsModularLattice.sup_inf_le_assoc_of_le (y : α) h⟩

/-- In a sublattice that contains every element below one of its members, the sup-irreducible
elements are those of the ambient lattice. -/
theorem supIrred_coe {α : Type*} [Lattice α] {L : Sublattice α}
    (hL : IsLowerSet (L : Set α)) {a : L} : SupIrred (a : α) ↔ SupIrred a := by
  refine and_congr (not_congr ⟨fun h b hb ↦ h hb, fun h b hb ↦ h (b := ⟨b, hL hb a.property⟩) hb⟩)
    ⟨fun h b c hbc ↦ ?_, fun h b c hbc ↦ ?_⟩
  · simpa only [Subtype.ext_iff] using h (by rw [← coe_sup, hbc])
  · have hb : b ∈ L := hL (hbc ▸ le_sup_left) a.property
    have hc : c ∈ L := hL (hbc ▸ le_sup_right) a.property
    simpa only [Subtype.ext_iff] using h (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (Subtype.ext hbc)

end Sublattice
