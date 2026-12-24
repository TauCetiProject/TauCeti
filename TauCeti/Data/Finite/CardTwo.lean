/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The involution of a two-element type

Each element is paired with the unique element distinct from it.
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
@[simp]
theorem partner_involutive (h : Nat.card X = 2) : Function.Involutive (partner h) :=
  fun x => (partner_eq_iff h).mpr (partner_ne h x).symm

@[simp]
theorem partner_partner (h : Nat.card X = 2) (x : X) : partner h (partner h x) = x :=
  partner_involutive h x

end TauCeti.CardTwo
