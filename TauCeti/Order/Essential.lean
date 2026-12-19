/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms

/-!
# Essential elements of a lattice

An element is essential if every element whose meet with it is the bottom is already the bottom.
In a subobject lattice this describes the images of essential monomorphisms. The definition and
the lattice results generalize the essential submodule API, and are order-dual to
`TauCeti.Order.Superfluous`.

## Main results

* `TauCeti.isEssential_iff` and `TauCeti.isEssential_iff_forall_inf_ne_bot`: essentiality, in the
  form `a ⊓ b = ⊥ → b = ⊥` and in the nonzero-meet form `b ≠ ⊥ → a ⊓ b ≠ ⊥`.
* `TauCeti.isEssential_top`, `TauCeti.IsEssential.mono`, `TauCeti.isEssential_inf_iff`: the
  essential elements are closed upwards and under binary meets, and contain `⊤`.
* `TauCeti.isEssential_bot_iff`: `⊥` is essential exactly in a subsingleton order.
* `TauCeti.IsEssential.atom_le` and `TauCeti.isEssential_iff_forall_atom_le`: an essential element
  lies above every atom, and in an atomic lattice that property characterizes essentiality.
* `OrderIso.isEssential_iff`: an order isomorphism preserves and reflects essential elements.
-/

public section

namespace TauCeti

variable {α : Type*} [SemilatticeInf α] [OrderBot α]

/-- An element `a` is **essential** (or *large*) when it meets every nonzero element: every element
`b` with `a ⊓ b = ⊥` is itself `⊥`. -/
def IsEssential (a : α) : Prop :=
  ∀ b : α, a ⊓ b = ⊥ → b = ⊥

/-- Essentiality, restated. The body of `TauCeti.IsEssential` is not exposed outside this module,
so this is the interface through which essentiality is both proved and used. -/
theorem isEssential_iff {a : α} : IsEssential a ↔ ∀ b : α, a ⊓ b = ⊥ → b = ⊥ :=
  (Iff.rfl)

/-- Essentiality as a nonzero-meet condition: an element is essential exactly when its meet with
every nonzero element is nonzero. -/
theorem isEssential_iff_forall_inf_ne_bot {a : α} : IsEssential a ↔ ∀ b : α, b ≠ ⊥ → a ⊓ b ≠ ⊥ :=
  isEssential_iff.trans <| forall_congr' fun _ => not_imp_not.symm

/-- If the meet of an essential element with a second element is the bottom, the second is the
bottom. -/
theorem IsEssential.eq_bot_of_inf_eq_bot {a b : α} (ha : IsEssential a) (h : a ⊓ b = ⊥) :
    b = ⊥ :=
  ha b h

/-- An element disjoint from an essential element is the bottom. -/
theorem IsEssential.eq_bot_of_disjoint {a b : α} (ha : IsEssential a) (h : Disjoint a b) :
    b = ⊥ :=
  ha.eq_bot_of_inf_eq_bot (disjoint_iff.mp h)

/-- The top element is essential. -/
@[simp]
theorem isEssential_top [OrderTop α] : IsEssential (⊤ : α) := by
  intro b hb
  simpa using hb

/-- An element above an essential element is essential. -/
theorem IsEssential.mono {a b : α} (ha : IsEssential a) (hab : a ≤ b) : IsEssential b := by
  intro c hc
  exact ha.eq_bot_of_inf_eq_bot (eq_bot_mono (inf_le_inf_right c hab) hc)

/-- The meet of two essential elements is essential. -/
theorem IsEssential.inf {a b : α} (ha : IsEssential a) (hb : IsEssential b) :
    IsEssential (a ⊓ b) := by
  intro c hc
  exact hb.eq_bot_of_inf_eq_bot (ha.eq_bot_of_inf_eq_bot (by rwa [← inf_assoc]))

/-- A binary meet is essential exactly when both elements are. -/
@[simp]
theorem isEssential_inf_iff {a b : α} : IsEssential (a ⊓ b) ↔ IsEssential a ∧ IsEssential b :=
  ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf h.2⟩

/-- The bottom element is essential exactly when the order is a subsingleton. -/
@[simp]
theorem isEssential_bot_iff : IsEssential (⊥ : α) ↔ Subsingleton α := by
  refine ⟨fun h => ?_, fun _ b _ => Subsingleton.elim b ⊥⟩
  have hbot (a : α) : a = ⊥ := h.eq_bot_of_inf_eq_bot (bot_inf_eq a)
  exact ⟨fun a b => (hbot a).trans (hbot b).symm⟩

/-- The bottom element of a nontrivial order is not essential. -/
theorem not_isEssential_bot [Nontrivial α] : ¬ IsEssential (⊥ : α) :=
  fun h => not_subsingleton α (isEssential_bot_iff.mp h)

/-- An essential element of a nontrivial order is nonzero. -/
theorem IsEssential.ne_bot [Nontrivial α] {a : α} (ha : IsEssential a) : a ≠ ⊥ :=
  fun h => not_isEssential_bot (h ▸ ha)

/-- An essential element lies above every atom. -/
theorem IsEssential.atom_le {a m : α} (ha : IsEssential a) (hm : IsAtom m) : m ≤ a := by
  by_contra h
  -- Otherwise `a ⊓ m` is strictly below the atom `m`, hence `⊥`, contradicting essentiality.
  exact hm.1 (ha.eq_bot_of_inf_eq_bot (hm.2 _ (inf_lt_right.mpr h)))

/-- Conversely, in an atomic order an element above every atom is essential. -/
theorem isEssential_of_forall_atom_le [IsAtomic α] {a : α} (h : ∀ m : α, IsAtom m → m ≤ a) :
    IsEssential a := by
  intro b hb
  rcases eq_bot_or_exists_atom_le b with hbot | ⟨m, hm, hmb⟩
  · exact hbot
  · exact absurd (le_bot_iff.mp (hb ▸ le_inf (h m hm) hmb)) hm.1

/-- In an atomic order — for instance the submodule lattice of an Artinian module — the essential
elements are exactly the elements above every atom. -/
theorem isEssential_iff_forall_atom_le [IsAtomic α] {a : α} :
    IsEssential a ↔ ∀ m : α, IsAtom m → m ≤ a :=
  ⟨fun h _ hm => h.atom_le hm, isEssential_of_forall_atom_le⟩

end TauCeti

open TauCeti

/-- An order isomorphism preserves and reflects essential elements. -/
@[simp]
theorem OrderIso.isEssential_iff {α β : Type*} [SemilatticeInf α] [OrderBot α]
    [SemilatticeInf β] [OrderBot β] (e : α ≃o β) (a : α) :
    IsEssential (e a) ↔ IsEssential a := by
  simp only [TauCeti.isEssential_iff, e.surjective.forall, ← e.map_inf, ← e.map_bot,
    e.injective.eq_iff]
