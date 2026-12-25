/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Relation

/-!
# Sets connected by chains of a relation

A set `S` is chain-connected for a relation `r` (`Relation.IsChainConnectedOn r S`) when it is
nonempty and any two of its members are joined by a chain of `r`-steps between members of `S`.
The chains must stay inside `S`: in Habiro's rigidity theorems for cyclotomic completions, `r` is
an adjacency relation between orders or between roots of unity, and a chain through an element
outside the set does not count.

## Main results

* `Relation.isChainConnectedOn_iff_exists`: for a symmetric relation, a set is chain-connected
  exactly when one of its members is joined to every member.
* `Relation.isChainConnectedOn_pair_iff`: for a reflexive symmetric relation, a two-element set is
  chain-connected exactly when its members are related.
-/

public section

namespace Relation

variable {α : Type*} (r : α → α → Prop)

/-- A set is chain-connected for a relation `r` when it is nonempty and any two of its members
are joined by a chain of `r`-steps between members of the set. -/
structure IsChainConnectedOn (S : Set α) : Prop where
  /-- A chain-connected set is nonempty. -/
  nonempty : S.Nonempty
  /-- Any two members of a chain-connected set are joined by a chain of `r`-steps inside it. -/
  chain : ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b

variable {r}

/-- A chain of `r`-steps between members of `S` that starts in `S` stays in `S`. -/
theorem ReflTransGen.mem_of_mem {S : Set α} {a b : α}
    (h : ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.1

theorem isChainConnectedOn_iff {S : Set α} :
    IsChainConnectedOn r S ↔
      S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b :=
  ⟨fun h ↦ ⟨h.nonempty, h.chain⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem IsChainConnectedOn.reflTransGen {S : Set α} (h : IsChainConnectedOn r S) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) : ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b :=
  h.chain a ha b hb

/-- For a symmetric relation, a set is chain-connected exactly when one of its members is joined
to every member by a chain inside the set. -/
theorem isChainConnectedOn_iff_exists [Std.Symm r] {S : Set α} :
    IsChainConnectedOn r S ↔
      ∃ a ∈ S, ∀ b ∈ S, ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) a b := by
  refine ⟨fun h ↦ ⟨_, h.nonempty.some_mem, fun b hb ↦ h.reflTransGen h.nonempty.some_mem hb⟩,
    ?_⟩
  rintro ⟨a, ha, h⟩
  -- The relation inside `S` is symmetric, hence so are chains of it (`ReflTransGen.stdSymm`).
  have : Std.Symm (fun x y ↦ x ∈ S ∧ y ∈ S ∧ r x y) :=
    ⟨fun _ _ h ↦ ⟨h.2.1, h.1, Std.Symm.symm _ _ h.2.2⟩⟩
  exact ⟨⟨a, ha⟩, fun b hb c hc ↦ (symm (h b hb)).trans (h c hc)⟩

@[simp]
theorem not_isChainConnectedOn_empty : ¬IsChainConnectedOn r ∅ :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

@[simp]
theorem isChainConnectedOn_singleton (a : α) : IsChainConnectedOn r {a} := by
  refine ⟨Set.singleton_nonempty a, fun b hb c hc ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hb, Set.mem_singleton_iff.1 hc]

/-- For a reflexive symmetric relation, a two-element set is chain-connected exactly when its
members are related. -/
@[simp]
theorem isChainConnectedOn_pair_iff [Std.Refl r] [Std.Symm r] {a b : α} :
    IsChainConnectedOn r {a, b} ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ isChainConnectedOn_iff_exists.2 ⟨a, .inl rfl, fun c hc ↦ ?_⟩⟩
  · -- Every element reached from `a` inside `{a, b}` is related to `a`.
    suffices ∀ c, ReflTransGen (fun x y ↦ x ∈ ({a, b} : Set α) ∧ y ∈ ({a, b} : Set α) ∧ r x y)
        a c → r a c from this b (h.reflTransGen (.inl rfl) (.inr rfl))
    intro c hc
    induction hc with
    | refl => exact Std.Refl.refl a
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, hxy⟩ := hxy
      rcases hy with rfl | rfl
      · exact Std.Refl.refl _
      · rcases hx with rfl | rfl
        · exact hxy
        · exact ih
  · rcases hc with rfl | rfl
    · exact .refl
    · exact .single ⟨.inl rfl, .inr rfl, hab⟩

end Relation
