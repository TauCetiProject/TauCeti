/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Basic
import TauCeti.Data.List.Forall2

/-!
# Homeomorphic embedding of plane trees

For a relation `r` on labels, `TauCeti.PlaneTree.Embeds r s t` says that the plane tree `s` embeds
homeomorphically into `t`: the nodes of `s` map injectively to nodes of `t` with `r`-larger labels,
respecting ancestors, branching points and the order of siblings. It is defined inductively by two
rules. A tree that embeds into a child of `node b ts` embeds into `node b ts`; and `node a ss`
embeds into `node b ts` when `r a b` holds and `ss` embeds entry by entry into a sublist of `ts`,
in the sense of `List.SublistForall₂`, the relation of Higman's lemma.

This is the relation of Kruskal's tree theorem, which says that it is a well-quasi-order when `r`
is one. The file proves the order-theoretic API that the theorem rests on:

* `Embeds r` is reflexive, transitive, a preorder or a partial order when `r` is
  (`TauCeti.PlaneTree.Embeds.refl`, `TauCeti.PlaneTree.Embeds.trans`,
  `TauCeti.PlaneTree.Embeds.antisymm`, and the corresponding instances);
* the source of an embedding has at most as many nodes as its target
  (`TauCeti.PlaneTree.Embeds.size_le`);
* with labels compared by equality, an embedding forces equality if the target has at most
  as many nodes as the source (`TauCeti.PlaneTree.Embeds.eq_of_size_le`);
* the empty label relation admits no embeddings (`TauCeti.PlaneTree.not_embeds_false`);
* embedding is monotone in the relation on labels, compared only on the labels of the two trees
  (`TauCeti.PlaneTree.Embeds.imp_of_mem_labels`);
* the characterisation of embeddings into a `node` (`TauCeti.PlaneTree.embeds_node_iff`), and of
  embeddings of a leaf, into a tree with a node whose label is `r`-above the leaf's
  (`TauCeti.PlaneTree.embeds_node_nil_iff`). With just one label compared by equality, the leaf
  embeds into every tree (`TauCeti.PlaneTree.leaf_embeds`).

## References

* J. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), Definition 4.4 and the remark after
  it.
-/

public section

namespace TauCeti

namespace PlaneTree

variable {α : Type*} {r : α → α → Prop}

/-- Homeomorphic embedding of plane trees, for a relation `r` on labels: `Embeds r s t` says that
`s` embeds into `t`, mapping nodes injectively to nodes with `r`-larger labels and respecting
ancestors, branching points and the order of siblings (Gallier (1991), Definition 4.4). -/
inductive Embeds (r : α → α → Prop) : PlaneTree α → PlaneTree α → Prop
  /-- A tree that embeds into one of the children of `node b ts` embeds into `node b ts`. -/
  | child {s t : PlaneTree α} {b : α} {ts : List (PlaneTree α)} :
      t ∈ ts → Embeds r s t → Embeds r s (node b ts)
  /-- `node a ss` embeds into `node b ts` when `r a b` and the children `ss` embed, entry by entry
  and in order, into a sublist of the children `ts`. -/
  | node {a b : α} {ss ts : List (PlaneTree α)} :
      r a b → List.SublistForall₂ (Embeds r) ss ts → Embeds r (node a ss) (node b ts)

/-- A tree embeds into `node b ts` exactly when it embeds into one of the children `ts`, or its
root label is `r`-below `b` and its children embed entry by entry into a sublist of `ts`. -/
theorem embeds_node_iff {s : PlaneTree α} {b : α} {ts : List (PlaneTree α)} :
    Embeds r s (node b ts) ↔
      (∃ t ∈ ts, Embeds r s t) ∨ r s.label b ∧ List.SublistForall₂ (Embeds r) s.children ts := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | child ht h => exact .inl ⟨_, ht, h⟩
    | node hab h =>
      rw [label_node, children_node]
      exact .inr ⟨hab, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨hab, h⟩)
    · exact .child ht h
    · rw [← node_label_children s]
      exact .node hab h

/-- A tree that embeds into a child of `t` embeds into `t`. -/
theorem Embeds.of_mem_children {s t' t : PlaneTree α} (ht : t' ∈ t.children)
    (h : Embeds r s t') : Embeds r s t := by
  rw [← node_label_children t]
  exact .child ht h

/-- Embedding is monotone in the relation on labels, which only needs comparing on the labels of
the two trees. -/
theorem Embeds.imp_of_mem_labels {r' : α → α → Prop} {s t : PlaneTree α}
    (H : ∀ a ∈ s.labels, ∀ b ∈ t.labels, r a b → r' a b) (h : Embeds r s t) : Embeds r' s t := by
  induction t generalizing s with
  | step b ts ih =>
    cases h with
    | child ht h =>
      simp only [labels_node, List.mem_cons, List.mem_flatMap] at H
      exact .child ht (ih _ ht (fun a ha c hc ↦ H a ha c (.inr ⟨_, ht, hc⟩)) h)
    | @node a _ ss _ hab h =>
      simp only [labels_node, List.mem_cons, List.mem_flatMap] at H
      refine .node (H a (.inl rfl) b (.inl rfl) hab) (h.imp_of_mem fun s hs t ht hst ↦ ?_)
      exact ih t ht (fun a' ha' c hc ↦ H a' (.inr ⟨s, hs, ha'⟩) c (.inr ⟨t, ht, hc⟩)) hst

/-- No tree embeds into any tree when the label relation is empty. -/
@[simp] theorem not_embeds_false (s t : PlaneTree α) : ¬ Embeds (fun _ _ ↦ False) s t := by
  induction t with
  | step b ts ih => simpa [embeds_node_iff] using ih

/-- Every tree embeds into itself when `r` is reflexive. -/
@[refl] theorem Embeds.refl [Std.Refl r] (t : PlaneTree α) : Embeds r t t := by
  induction t with
  | step a ts ih =>
    exact .node (Std.Refl.refl a)
      (List.sublistForall₂_iff.2 ⟨ts, List.forall₂_same.2 ih, List.Sublist.refl ts⟩)

instance [Std.Refl r] : Std.Refl (Embeds r) :=
  ⟨Embeds.refl⟩

/-- Embedding is transitive when `r` is. -/
@[trans] theorem Embeds.trans [IsTrans α r] {s t u : PlaneTree α} (hst : Embeds r s t)
    (htu : Embeds r t u) : Embeds r s u := by
  induction u generalizing s t with
  | step c us ih =>
    cases htu with
    | child hu htu => exact .child hu (ih _ hu hst htu)
    | node hbc htu =>
      cases hst with
      | child ht hst =>
        obtain ⟨u, hu, htu⟩ := htu.exists_of_mem_left ht
        exact .child hu (ih u hu hst htu)
      | node hab hst =>
        exact .node (_root_.trans hab hbc)
          (hst.trans_of_mem (S := Embeds r) (fun _ _ _ _ u hu ↦ ih u hu) htu)

instance [IsTrans α r] : IsTrans (PlaneTree α) (Embeds r) :=
  ⟨fun _ _ _ ↦ Embeds.trans⟩

instance [IsPreorder α r] : IsPreorder (PlaneTree α) (Embeds r) where

/-- If `s` embeds into `t`, then `s` has at most as many nodes as `t`. -/
theorem Embeds.size_le {s t : PlaneTree α} (h : Embeds r s t) : s.size ≤ t.size := by
  induction t generalizing s with
  | step b ts ih =>
    cases h with
    | child ht h => exact (ih _ ht h).trans (size_lt_size_of_mem ht).le
    | @node _ _ ss _ _ h =>
      have h : List.SublistForall₂ (· ≤ ·) (ss.map size) (ts.map size) :=
        List.sublistForall₂_map_left_iff.2 <| List.sublistForall₂_map_right_iff.2 <|
          h.imp_of_mem fun _ _ t ht ↦ ih t ht
      rw [size_node, size_node]
      exact Nat.add_le_add_left (h.sum_le_sum fun _ _ ↦ Nat.zero_le _) 1

/-- With labels compared by equality, an embedding into a tree no larger than the source
forces equality. -/
theorem Embeds.eq_of_size_le {s t : PlaneTree α} (h : Embeds (· = ·) s t)
    (hs : t.size ≤ s.size) : s = t := by
  -- Matching child lists either preserves the whole list or strictly increases its total size.
  induction h using Embeds.rec (motive_2 := fun ss ts _ ↦
      ss = ts ∨ PlaneForest.size ss < PlaneForest.size ts) with
  | child ht h _ => exact absurd hs (h.size_le.trans_lt (size_lt_size_of_mem ht)).not_ge
  | node hab _ ih =>
    simp only [size_node, ← PlaneForest.size_def, Nat.add_le_add_iff_left] at hs
    rw [hab, ih.resolve_right (not_lt_of_ge hs)]
  | @nil ts =>
    cases ts with
    | nil => exact Or.inl rfl
    | cons t ts =>
      exact Or.inr (by simpa using Nat.add_pos_left t.size_pos (PlaneForest.size ts))
  | cons h _ ih ihs =>
    simp only [PlaneForest.size_cons]
    rcases ihs with rfl | hlt
    · rcases h.size_le.eq_or_lt with he | hl
      · exact Or.inl (by rw [ih he.ge])
      · exact Or.inr (Nat.add_lt_add_right hl _)
    · exact Or.inr (Nat.add_lt_add_of_le_of_lt h.size_le hlt)
  | @cons_right t _ _ _ ih =>
    right
    rw [PlaneForest.size_cons]
    have := t.size_pos
    rcases ih with rfl | hlt <;> omega

/-- Two trees that embed into each other are equal when `r` is antisymmetric (Gallier (1991), the
remark after Definition 4.4). -/
theorem Embeds.antisymm [Std.Antisymm r] {s t : PlaneTree α} (hst : Embeds r s t)
    (hts : Embeds r t s) : s = t := by
  induction t generalizing s with
  | step b ts ih =>
    cases hst with
    | child ht hst =>
      have := (size_lt_size_of_mem ht).trans_le hts.size_le
      exact absurd hst.size_le this.not_ge
    | node hab hst =>
      cases hts with
      | child hs hts =>
        have := (size_lt_size_of_mem hs).trans_le (Embeds.node hab hst).size_le
        exact absurd hts.size_le this.not_ge
      | node hba hts =>
        rw [Std.Antisymm.antisymm _ _ hab hba,
          hst.antisymm_of_mem (fun s _ t ht h h' ↦ ih t ht h h') hts]

instance [Std.Antisymm r] : Std.Antisymm (Embeds r) :=
  ⟨fun _ _ ↦ Embeds.antisymm⟩

instance [IsPartialOrder α r] : IsPartialOrder (PlaneTree α) (Embeds r) where

/-- The leaf `node a []` embeds into `t` exactly when `r a b` for the label `b` of some node of
`t`. -/
theorem embeds_node_nil_iff {a : α} {t : PlaneTree α} :
    Embeds r (node a []) t ↔ ∃ b ∈ t.labels, r a b := by
  induction t with
  | step b ts ih =>
    simp only [embeds_node_iff, label_node, children_node, labels_node, List.mem_cons,
      List.mem_flatMap, or_and_right, exists_or, exists_eq_left]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ht, h⟩ | ⟨hab, -⟩)
      · obtain ⟨c, hc, hac⟩ := (ih t ht).1 h
        exact .inr ⟨c, ⟨t, ht, hc⟩, hac⟩
      · exact .inl hab
    · rintro (hab | ⟨c, ⟨t, ht, hc⟩, hac⟩)
      · exact .inr ⟨hab, .nil⟩
      · exact .inl ⟨t, ht, (ih t ht).2 ⟨c, hc, hac⟩⟩

/-- With only one possible label, the leaf embeds into every tree under label equality. -/
@[simp] theorem leaf_embeds [Subsingleton α] {a : α} (t : PlaneTree α) :
    Embeds Eq (leaf a) t := by
  cases t
  rw [leaf_def]
  exact .node (Subsingleton.elim _ _) .nil

end PlaneTree

end TauCeti
