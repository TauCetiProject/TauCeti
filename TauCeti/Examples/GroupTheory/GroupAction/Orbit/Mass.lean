/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.GroupAction.Orbit.Mass
import Mathlib.FieldTheory.Finite.Basic

/-!
# Stabilizer weights for multiplication modulo three

The units modulo three fix zero and act freely on the two nonzero residues.
Reciprocal orbit lengths would give the same total mass but interchange the two weights.
-/

open MulAction MulAction.orbitRel.Quotient

namespace TauCeti

/-- In the regular action the unique orbit has unit weight, even for an infinite group. -/
example (G : Type*) [Group G] (q : orbitRel.Quotient G G) : q.stabilizerWeight = 1 := by
  induction q using Quotient.inductionOn with
  | h g => exact (stabilizerWeight_mk_eq_one_iff g).mpr (IsCancelSMul.stabilizer_eq_bot g)

/-- The fixed orbit contributes half a unit. -/
example : stabilizerWeight (⟦(0 : ZMod 3)⟧ : orbitRel.Quotient (ZMod 3)ˣ (ZMod 3)) = 1 / 2 := by
  have hs : stabilizer (ZMod 3)ˣ (0 : ZMod 3) = ⊤ := by
    ext
    simp [mem_stabilizer_iff]
  rw [stabilizerWeight_mk, hs, Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units]
  norm_num

/-- Every nonzero residue represents an orbit of unit weight. -/
example (x : ZMod 3) (hx : x ≠ 0) :
    stabilizerWeight (⟦x⟧ : orbitRel.Quotient (ZMod 3)ˣ (ZMod 3)) = 1 := by
  rw [stabilizerWeight_mk_eq_one_iff]
  exact Module.stabilizer_units_eq_bot_of_ne_zero (ZMod 3) hx

/-- The two orbits have total mass three halves. -/
example : ∑ᶠ q : orbitRel.Quotient (ZMod 3)ˣ (ZMod 3), q.stabilizerWeight = 3 / 2 := by
  rw [finsum_stabilizerWeight, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units, ZMod.card]
  norm_num

end TauCeti
