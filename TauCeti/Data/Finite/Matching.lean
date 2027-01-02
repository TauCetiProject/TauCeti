/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fintype

/-!
# Labelling the two sides of a partial matching

A relation with at most one neighbour on each side admits injective labellings of both
sides by a common finite type large enough for each side, with equal labels on matched
pairs. For instance, incoming and outgoing arrows at a vertex of a special biserial quiver
can be labelled by two signs so that the signs agree on surviving compositions.

When the complement of a relation is a partial matching between sets of size at most
two, the right side and the unrelated elements on the left together also have size
at most two. This counts occurrences of a vertex on maximal gentle paths.
-/

public section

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

variable {A B : Type*}

/-- If each side has at most two elements and each row and column of the complement
has at most one entry, the right side together with all unrelated elements on
the left has at most two elements. -/
theorem Relation.card_sum_unrelated_le_two (R : A → B → Prop)
    (hA : ENat.card A ≤ 2) (hB : ENat.card B ≤ 2)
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

/-- The right side together with the unrelated elements on the left is empty
exactly when both sides are empty. -/
theorem Relation.isEmpty_sum_unrelated_iff (R : A → B → Prop) :
    IsEmpty (B ⊕ {a // ∀ b, ¬ R a b}) ↔ IsEmpty A ∧ IsEmpty B := by
  constructor
  · intro h
    have hB : IsEmpty B := ⟨fun b => h.false (.inl b)⟩
    exact ⟨⟨fun a => h.false (.inr ⟨a, fun b => isEmptyElim b⟩)⟩, hB⟩
  · rintro ⟨ha, hb⟩
    infer_instance
