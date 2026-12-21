/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fintype

/-!
# Labelling the two sides of a partial matching

A relation with at most one neighbour on each side admits injective labellings of both
sides by a common finite type large enough for each side, with equal labels on matched
pairs. For instance, incoming and outgoing arrows at a vertex of a special biserial quiver
can be labelled by two signs so that the signs agree on surviving compositions.
-/

public section

/-- A bound on extended cardinalities gives an embedding into a finite type. -/
theorem Function.Embedding.nonempty_of_enatCard_le {α β : Type*} [Finite β]
    (h : ENat.card α ≤ ENat.card β) : Nonempty (α ↪ β) := by
  have : Finite α := ENat.card_lt_top.mp (h.trans_lt ENat.card_lt_top_of_finite)
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  apply Function.Embedding.nonempty_of_card_le
  rwa [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
    ENat.natCast_le_natCast] at h

/-- Label the two sides of a partial matching injectively with the same label on each
matched pair. Labels are allowed to agree on unmatched pairs as well. -/
theorem Relation.exists_embeddings {α β : Type*} (r : α → β → Prop) (γ : Type*) [Finite γ]
    (ha : ENat.card α ≤ ENat.card γ) (hb : ENat.card β ≤ ENat.card γ)
    (hl : ∀ a, Subsingleton {b // r a b}) (hr : ∀ b, Subsingleton {a // r a b}) :
    ∃ (f : α ↪ γ) (g : β ↪ γ), ∀ a b, r a b → f a = g b := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_enatCard_le ha
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_enatCard_le hb
  -- Both projections of the matching are injective, so their labels differ by a permutation.
  let M := {p : α × β // r p.1 p.2}
  have hf : Function.Injective (fun p : M ↦ f p.val.1) := by
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ he
    obtain rfl : a = a' := f.injective he
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((hl a).allEq ⟨b, h⟩ ⟨b', h'⟩)))
  have hg : Function.Injective (fun p : M ↦ g p.val.2) := by
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ he
    obtain rfl : b = b' := g.injective he
    exact Subtype.ext (Prod.ext (congrArg Subtype.val ((hr b).allEq ⟨a, h⟩ ⟨a', h'⟩)) rfl)
  have : Finite M := Finite.of_injective _ hf
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  exact ⟨f.trans σ.toEmbedding, g, fun a b h ↦ hσ ⟨(a, b), h⟩⟩
