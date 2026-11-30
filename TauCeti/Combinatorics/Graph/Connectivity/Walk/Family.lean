/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Families of multigraph walks

This file develops the operations on indexed families of edge-labelled multigraph walks that
preserve vertex or edge disjointness. Reversal preserves both notions exactly, concatenation
preserves edge-disjointness when all four constituent families are mutually compatible, and
bypassing repeated vertices preserves both notions by taking sublists of the original supports
and edge lists.

The injectivity results make explicit when an indexed disjoint family really consists of distinct
walks. For internally disjoint families this needs distinct nonadjacent terminals: a direct walk
has no internal vertex with which to distinguish a repeated member. The corresponding simple-graph
argument follows `SimpleGraph.Walk.injective_of_pairwise_internallyDisjoint`.

## Main results

* `Graph.Walk.pairwise_disjoint_edges_reverse_iff` and
  `Graph.Walk.pairwise_internallyDisjoint_reverse_iff`: reversal preserves disjoint families.
* `Graph.Walk.pairwise_disjoint_edges_append`: compatible edge-disjoint families may be
  concatenated memberwise.
* `Graph.Walk.pairwise_disjoint_edges_bypass` and
  `Graph.Walk.pairwise_internallyDisjoint_bypass`: extracting simple paths preserves disjointness.
* `Graph.Walk.injective_of_pairwise_disjoint_edges` and
  `Graph.Walk.injective_of_pairwise_internallyDisjoint`: disjoint indexed families have distinct
  members under the necessary endpoint hypotheses.
-/

public section

open Function

universe u v w

namespace Graph.Walk

variable {α : Type u} {β : Type v} {G : Graph α β}
variable {x y z x' y' z' : α}

/-- Reversing both walks preserves and reflects internal vertex-disjointness. -/
@[simp]
theorem internallyDisjoint_reverse_iff (p q : G.Walk x y) :
    p.reverse.InternallyDisjoint q.reverse ↔ p.InternallyDisjoint q := by
  simp only [internallyDisjoint_def, support_reverse, List.mem_reverse]
  constructor <;> intro h a ha hb <;> simpa [or_comm] using h a ha hb

/-- Reversing every member preserves and reflects pairwise edge-disjointness. -/
theorem pairwise_disjoint_edges_reverse_iff {ι : Type w} {s t : ι → α}
    (P : ∀ i, G.Walk (s i) (t i)) :
    (Pairwise fun i j ↦ (P i).reverse.edges.Disjoint (P j).reverse.edges) ↔
      Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges := by
  constructor <;> intro h i j hij
  · simpa using h hij
  · simpa using h hij

/-- Reversing every member preserves and reflects pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_reverse_iff {ι : Type w} {P : ι → G.Walk x y} :
    (Pairwise fun i j ↦ (P i).reverse.InternallyDisjoint (P j).reverse) ↔
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  constructor <;> intro h i j hij
  · exact ((P i).internallyDisjoint_reverse_iff (P j)).mp (h hij)
  · exact ((P i).internallyDisjoint_reverse_iff (P j)).mpr (h hij)

/-- Two concatenated walks are edge-disjoint exactly when every constituent on the left is
edge-disjoint from every constituent on the right. -/
theorem disjoint_edges_append_iff (p : G.Walk x y) (q : G.Walk y z)
    (r : G.Walk x' y') (s : G.Walk y' z') :
    (p.append q).edges.Disjoint (r.append s).edges ↔
      (p.edges.Disjoint r.edges ∧ p.edges.Disjoint s.edges) ∧
        q.edges.Disjoint r.edges ∧ q.edges.Disjoint s.edges := by
  simp only [edges_append, List.disjoint_append_left, List.disjoint_append_right]
  tauto

/-- Memberwise concatenation preserves pairwise edge-disjointness when the two families are
pairwise edge-disjoint and every member of the first is edge-disjoint from every member of the
second. -/
theorem pairwise_disjoint_edges_append {ι : Type w} {m : ι → α}
    {P : ∀ i, G.Walk x (m i)} {Q : ∀ i, G.Walk (m i) z}
    (hP : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges)
    (hQ : Pairwise fun i j ↦ (Q i).edges.Disjoint (Q j).edges)
    (hPQ : ∀ i j, (P i).edges.Disjoint (Q j).edges) :
    Pairwise fun i j ↦ ((P i).append (Q i)).edges.Disjoint
      ((P j).append (Q j)).edges := by
  intro i j hij
  rw [disjoint_edges_append_iff]
  exact ⟨⟨hP hij, hPQ i j⟩, (hPQ j i).symm, hQ hij⟩

/-- Bypassing repeated vertices in two walks preserves their edge-disjointness. -/
theorem disjoint_edges_bypass [DecidableEq α] {p : G.Walk x y} {q : G.Walk x' y'}
    (h : p.edges.Disjoint q.edges) : p.bypass.edges.Disjoint q.bypass.edges := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.edges_bypass_subset_edges hp) (q.edges_bypass_subset_edges hq)

/-- Bypassing repeated vertices in two walks preserves disjointness of their whole supports. -/
theorem disjoint_support_bypass [DecidableEq α] {p : G.Walk x y} {q : G.Walk x' y'}
    (h : p.support.Disjoint q.support) : p.bypass.support.Disjoint q.bypass.support := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.support_bypass_subset_support hp)
    (q.support_bypass_subset_support hq)

/-- Bypassing repeated vertices in two walks preserves internal vertex-disjointness. -/
theorem InternallyDisjoint.bypass [DecidableEq α] {p q : G.Walk x y}
    (h : p.InternallyDisjoint q) : p.bypass.InternallyDisjoint q.bypass := by
  rw [internallyDisjoint_def] at h ⊢
  exact fun a ha hb ↦ h a (p.support_bypass_subset_support ha)
    (q.support_bypass_subset_support hb)

/-- Extracting simple paths memberwise preserves pairwise edge-disjointness. -/
theorem pairwise_disjoint_edges_bypass [DecidableEq α] {ι : Type w} {s t : ι → α}
    {P : ∀ i, G.Walk (s i) (t i)}
    (h : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) :
    Pairwise fun i j ↦ (P i).bypass.edges.Disjoint (P j).bypass.edges :=
  fun _ _ hij ↦ disjoint_edges_bypass (h hij)

/-- Extracting simple paths memberwise preserves pairwise disjointness of whole supports. -/
theorem pairwise_disjoint_support_bypass [DecidableEq α] {ι : Type w} {s t : ι → α}
    {P : ∀ i, G.Walk (s i) (t i)}
    (h : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) :
    Pairwise fun i j ↦ (P i).bypass.support.Disjoint (P j).bypass.support :=
  fun _ _ hij ↦ disjoint_support_bypass (h hij)

/-- Extracting simple paths memberwise preserves pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_bypass [DecidableEq α] {ι : Type w}
    {P : ι → G.Walk x y} (h : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Pairwise fun i j ↦ (P i).bypass.InternallyDisjoint (P j).bypass :=
  fun _ _ hij ↦ InternallyDisjoint.bypass (h hij)

/-- An edge-disjoint family of walks between distinct vertices has distinct members. -/
theorem injective_of_pairwise_disjoint_edges (hxy : x ≠ y) {ι : Type w}
    {P : ι → G.Walk x y} (hP : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) :
    Injective P := by
  intro i j hij
  by_contra hne
  have hnonempty : (P j).edges ≠ [] := by
    intro h
    exact hxy ((P j).eq_of_length_eq_zero (by simpa using congrArg List.length h))
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnonempty
  exact hP hne (hij ▸ he) he

/-- A walk between distinct nonadjacent vertices visits a vertex other than its endpoints. -/
theorem exists_mem_support_ne_ne (hxy : x ≠ y) (hadj : ¬G.Adj x y) (p : G.Walk x y) :
    ∃ a ∈ p.support, a ≠ x ∧ a ≠ y := by
  classical
  have hq : p.bypass.IsPath := p.bypass_isPath
  have hsub : p.bypass.support ⊆ p.support := p.support_bypass_subset_support
  cases hb : p.bypass with
  | nil => exact absurd rfl hxy
  | @cons _ a _ e he r =>
      rw [hb] at hq hsub
      have hax : a ≠ x := by
        intro h
        subst a
        exact ((isPath_cons e he r).mp hq).2 r.start_mem_support
      have hay : a ≠ y := fun h ↦ hadj (h ▸ he.adj)
      exact ⟨a, hsub (by simp), hax, hay⟩

/-- Pairwise internally disjoint walks between distinct nonadjacent terminals have distinct
members. -/
theorem injective_of_pairwise_internallyDisjoint {ι : Type w} {P : ι → G.Walk x y}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hxy : x ≠ y) (hadj : ¬G.Adj x y) : Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨a, ha, hax, hay⟩ := (P i).exists_mem_support_ne_ne hxy hadj
  exact (internallyDisjoint_def.mp (hP hne) a ha (hij ▸ ha)).elim hax hay

/-- Bypassing an edge-disjoint family between distinct endpoints leaves its members distinct. -/
theorem injective_bypass_of_pairwise_disjoint_edges [DecidableEq α] (hxy : x ≠ y)
    {ι : Type w} {P : ι → G.Walk x y}
    (hP : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) :
    Injective fun i ↦ (P i).bypass :=
  injective_of_pairwise_disjoint_edges hxy (pairwise_disjoint_edges_bypass hP)

/-- Bypassing an internally disjoint family between distinct nonadjacent endpoints leaves its
members distinct. -/
theorem injective_bypass_of_pairwise_internallyDisjoint [DecidableEq α]
    {ι : Type w} {P : ι → G.Walk x y}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hxy : x ≠ y) (hadj : ¬G.Adj x y) : Injective fun i ↦ (P i).bypass :=
  injective_of_pairwise_internallyDisjoint (pairwise_internallyDisjoint_bypass hP) hxy hadj

end Graph.Walk
