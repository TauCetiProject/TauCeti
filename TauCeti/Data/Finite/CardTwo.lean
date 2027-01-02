/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The involution of a two-element type

Each element is paired with the unique element distinct from it. A type of size at most
two can first be padded to size two by adjoining the missing number of elements.
-/

public section

namespace TauCeti.CardTwo

variable {X : Type*}

/-- The unique element distinct from `x`. -/
noncomputable def partner (h : Nat.card X = 2) (x : X) : X :=
  ((Nat.card_eq_two_iff' x).mp h).choose

/-- A position is never paired with itself. -/
@[simp]
theorem partner_ne (h : Nat.card X = 2) (x : X) : partner h x ≠ x :=
  ((Nat.card_eq_two_iff' x).mp h).choose_spec.1

/-- Distinct elements are necessarily partners. -/
theorem partner_eq_iff (h : Nat.card X = 2) {x y : X} : partner h x = y ↔ y ≠ x :=
  ⟨fun e => e ▸ partner_ne h x, fun hy =>
    ((Nat.card_eq_two_iff' x).mp h).unique (partner_ne h x) hy⟩

/-- Pairing the two elements gives an involution. -/
theorem partner_involutive (h : Nat.card X = 2) : Function.Involutive (partner h) :=
  fun x => (partner_eq_iff h).mpr (partner_ne h x).symm

@[simp]
theorem partner_partner (h : Nat.card X = 2) (x : X) : partner h (partner h x) = x :=
  partner_involutive h x

/-- For a type of size at most two, adjoin one formal position for each missing element. -/
abbrev Padded (X : Type*) := X ⊕ Fin (2 - Nat.card X)

/-- Padding any type of size at most two gives exactly two positions. -/
theorem card_padded (h : ENat.card X ≤ 2) : Nat.card (Padded X) = 2 := by
  have : Finite X := ENat.card_lt_top.mp (h.trans_lt (ENat.natCast_lt_top 2))
  rw [Padded, Nat.card_sum, Nat.card_fin, Nat.add_sub_of_le]
  simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top 2)

end TauCeti.CardTwo
