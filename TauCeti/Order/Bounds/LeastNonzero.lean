/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Essential
public import TauCeti.Order.Superfluous
import Mathlib.Order.Minimal

/-!
# Essential atoms and superfluous coatoms

In a submodule lattice an essential simple submodule lies in every nonzero submodule.
Dually, a superfluous maximal submodule contains every proper submodule.
Neither statement requires a chain condition.
-/

public section

namespace TauCeti

attribute [to_dual existing IsSuperfluous] IsEssential
attribute [to_dual existing isSuperfluous_iff] isEssential_iff

/-- An essential atom is precisely a least nonzero element. -/
@[to_dual isGreatest_ne_top_iff_isCoatom_and_isSuperfluous
  /-- A superfluous coatom is precisely a greatest proper element. -/]
theorem isLeast_ne_bot_iff_isAtom_and_isEssential {α : Type*} [SemilatticeInf α] [OrderBot α]
    {a : α} : IsLeast {b | b ≠ ⊥} a ↔ IsAtom a ∧ IsEssential a := by
  rw [isEssential_iff]
  constructor
  · intro h
    refine ⟨minimal_ne_bot_iff.mp h.minimal, ?_⟩
    intro b hab
    by_contra hb
    exact h.1 ((inf_eq_left.mpr (h.2 hb)).symm.trans hab)
  · rintro ⟨ha, h⟩
    exact ⟨ha.ne_bot, fun b hb ↦ ha.not_disjoint_iff_le.mp
      fun hd ↦ hb (h b (disjoint_iff.mp hd))⟩

end TauCeti
