/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite rings with cyclic additive group

The characteristic of a ring is the exponent of its additive group. For a finite cyclic
group this is its cardinality, so `ZMod.ringEquiv` identifies the ring with `ZMod` of that
order. This lets one recognize a residue ring from its additive group alone.
-/

public section

namespace TauCeti

/-- A finite ring has cyclic additive group of order `n` exactly when it is isomorphic
to `ZMod n` as a ring. -/
theorem isAddCyclic_and_natCard_eq_iff_nonempty_ringEquiv_zmod (R : Type*) [Ring R] [Finite R]
    (n : ℕ) : IsAddCyclic R ∧ Nat.card R = n ↔ Nonempty (R ≃+* ZMod n) := by
  constructor
  · rintro ⟨hc, rfl⟩
    let := Fintype.ofFinite R
    have hchar : ringChar R = Nat.card R := by
      rw [ringChar_eq_addMonoidExponent, IsAddCyclic.exponent_eq_card]
    have : CharP R (Nat.card R) := hchar ▸ ringChar.charP _
    exact ⟨(ZMod.ringEquiv R Nat.card_eq_fintype_card.symm).symm⟩
  · rintro ⟨e⟩
    exact ⟨e.toAddEquiv.isAddCyclic.mpr inferInstance,
      (Nat.card_congr e.toEquiv).trans (Nat.card_zmod n)⟩

end TauCeti
