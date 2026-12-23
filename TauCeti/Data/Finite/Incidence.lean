/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting and pairing incidences of gentle paths

At a quiver vertex, count each outgoing arrow and each incoming arrow with no permitted
successor. This counts internal positions once, even on a path visiting the vertex twice.
The two uniqueness conditions on *forbidden* pairs suffice for the bound. Adding formal
positions up to two then gives a canonical pairing.
-/

public section

namespace TauCeti.Incidence

variable {A B X : Type*}

/-- If there are both outgoing arrows and terminal incoming arrows, each class is a
subsingleton, since every crossing between the two classes is forbidden. -/
theorem card_incidence_le_two (R : A → B → Prop) (hA : ENat.card A ≤ 2) (hB : ENat.card B ≤ 2)
    (hrow : ∀ a, Subsingleton {b // ¬ R a b}) (hcol : ∀ b, Subsingleton {a // ¬ R a b}) :
    ENat.card (B ⊕ {a // ∀ b, ¬ R a b}) ≤ 2 := by
  rw [ENat.card_sum]
  rcases isEmpty_or_nonempty B with he | hb₀
  · rw [(ENat.card_eq_zero_iff_empty _).mpr he, zero_add]
    exact (ENat.card_le_card_of_injective Subtype.val_injective).trans hA
  rcases isEmpty_or_nonempty {a // ∀ y, ¬ R a y} with he | ⟨⟨a, ha⟩⟩
  · rw [(ENat.card_eq_zero_iff_empty _).mpr he, add_zero]
    exact hB
  have hb : Subsingleton B :=
    ⟨fun x y => congrArg Subtype.val ((hrow a).elim ⟨x, ha x⟩ ⟨y, ha y⟩)⟩
  have hu : Subsingleton {a // ∀ y, ¬ R a y} := by
    obtain ⟨b⟩ := hb₀
    refine ⟨fun x y => Subtype.ext ?_⟩
    have e := (hcol b).elim ⟨x.val, x.property b⟩ ⟨y.val, y.property b⟩
    exact congrArg (fun z : {a // ¬ R a b} => z.val) e
  exact (add_le_add ENat.card_le_one ENat.card_le_one).trans_eq one_add_one_eq_two

/-- An isolated vertex is precisely one without an incidence of either kind. -/
theorem isEmpty_incidence_iff (R : A → B → Prop) :
    IsEmpty (B ⊕ {a // ∀ b, ¬ R a b}) ↔ IsEmpty A ∧ IsEmpty B := by
  constructor
  · intro h
    have hB : IsEmpty B := ⟨fun b => h.false (.inl b)⟩
    exact ⟨⟨fun a => h.false (.inr ⟨a, fun b => isEmptyElim b⟩)⟩, hB⟩
  · rintro ⟨ha, hb⟩
    infer_instance

/-- Adjoin a distinct formal trivial path for every missing incidence. -/
abbrev Padded (X : Type*) := X ⊕ Fin (2 - Nat.card X)

/-- The padded fibre has exactly two positions, including at an isolated vertex. -/
theorem card_padded (h : ENat.card X ≤ 2) : Nat.card (Padded X) = 2 := by
  have : Finite X := ENat.card_lt_top.mp (h.trans_lt (ENat.natCast_lt_top 2))
  rw [Padded, Nat.card_sum, Nat.card_fin, Nat.add_sub_of_le]
  simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top 2)

/-- The unique other position over the same vertex. -/
noncomputable def partner (h : ENat.card X ≤ 2) (x : Padded X) : Padded X :=
  ((Nat.card_eq_two_iff' x).mp (card_padded h)).choose

/-- A position is never paired with itself. -/
@[simp]
theorem partner_ne (h : ENat.card X ≤ 2) (x : Padded X) : partner h x ≠ x :=
  ((Nat.card_eq_two_iff' x).mp (card_padded h)).choose_spec.1

/-- Distinct positions in the same padded fibre are necessarily partners. -/
theorem partner_eq_iff (h : ENat.card X ≤ 2) {x y : Padded X} : partner h x = y ↔ y ≠ x :=
  ⟨fun e => e ▸ partner_ne h x, fun hy =>
    ((Nat.card_eq_two_iff' x).mp (card_padded h)).unique (partner_ne h x) hy⟩

/-- Pairing the positions over one vertex gives an involution. -/
@[simp]
theorem partner_involutive (h : ENat.card X ≤ 2) : Function.Involutive (partner h) :=
  fun x => (partner_eq_iff h).mpr (partner_ne h x).symm

@[simp]
theorem partner_partner (h : ENat.card X ≤ 2) (x : Padded X) : partner h (partner h x) = x :=
  partner_involutive h x

end TauCeti.Incidence
