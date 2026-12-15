/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Bounded extension properties of simple graphs

`SimpleGraph.HasExtensionPropertyUpTo` restricts the requests in the full
`SimpleGraph.HasExtensionProperty` to a given total size.
`SimpleGraph.HasExtensionPropertyUpTo.mono` lowers the bound, and
`SimpleGraph.hasExtensionProperty_iff` characterizes full extension by all finite bounds. At the
bound `0` only the empty request remains, so the property says that the graph has a vertex
(`SimpleGraph.hasExtensionPropertyUpTo_zero_iff`).

Over a family of at most `d` vertices, a graph with the extension property up to `d` has a vertex
outside the family realising any adjacency pattern compatible with the repetitions in the family
(`SimpleGraph.HasExtensionPropertyUpTo.exists_adj_iff`); with full extension the family may be any
finite family (`SimpleGraph.HasExtensionProperty.exists_adj_iff`). By greedy vertex-by-vertex
extension, every finite graph on at most `d + 1` vertices embeds as an induced subgraph of any
graph with the extension property up to `d`
(`SimpleGraph.HasExtensionPropertyUpTo.nonempty_embedding`).
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A graph has the extension property up to `d` if each pair of disjoint finite vertex sets
`s` and `t` with total size at most `d` has a witness outside `t` adjacent to every vertex
of `s` and to no vertex of `t`. The absence of loops also forces the witness outside `s`. -/
def HasExtensionPropertyUpTo (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ s t : Finset V, Disjoint s t → s.card + t.card ≤ d →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- Bounded extension is the existence of a witness for every disjoint request of size
at most `d`. -/
theorem hasExtensionPropertyUpTo_def (G : SimpleGraph V) (d : ℕ) :
    G.HasExtensionPropertyUpTo d ↔
      ∀ s t : Finset V, Disjoint s t → s.card + t.card ≤ d →
        ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w := Iff.rfl

/-- The bounded extension property becomes stronger as the bound increases. -/
theorem hasExtensionPropertyUpTo_antitone (G : SimpleGraph V) :
    Antitone G.HasExtensionPropertyUpTo := by
  intro d d' hd
  simp only [hasExtensionPropertyUpTo_def]
  intro h s t hst hcard
  exact h s t hst (hcard.trans hd)

/-- Bounded extension at `d'` gives bounded extension at every smaller bound `d`. -/
theorem HasExtensionPropertyUpTo.mono {G : SimpleGraph V} {d d' : ℕ}
    (h : G.HasExtensionPropertyUpTo d') (hd : d ≤ d') : G.HasExtensionPropertyUpTo d :=
  hasExtensionPropertyUpTo_antitone G hd h

/-- The extension property up to `0` only asks for a witness of the empty request, so it holds
exactly when the graph has a vertex. -/
@[simp]
theorem hasExtensionPropertyUpTo_zero_iff (G : SimpleGraph V) :
    G.HasExtensionPropertyUpTo 0 ↔ Nonempty V := by
  rw [hasExtensionPropertyUpTo_def]
  refine ⟨fun h => ?_, fun ⟨x⟩ s t _ hst => ?_⟩
  · obtain ⟨z, -⟩ := h ∅ ∅ (Finset.disjoint_empty_left _) (by simp)
    exact ⟨z⟩
  · obtain ⟨rfl, rfl⟩ : s = ∅ ∧ t = ∅ := by simpa using hst
    exact ⟨x, by simp⟩

/-- A graph with the full extension property has the bounded extension property at any bound. -/
theorem HasExtensionProperty.hasExtensionPropertyUpTo {G : SimpleGraph V}
    (h : G.HasExtensionProperty) (d : ℕ) : G.HasExtensionPropertyUpTo d := by
  simp only [hasExtensionProperty_def] at h
  simp only [hasExtensionPropertyUpTo_def]
  intro s t hst _
  exact h s t hst

/-- A graph has the full extension property if and only if it has the bounded extension
property at every bound `d`. -/
theorem hasExtensionProperty_iff (G : SimpleGraph V) :
    G.HasExtensionProperty ↔ ∀ d, G.HasExtensionPropertyUpTo d := by
  refine ⟨fun h d ↦ h.hasExtensionPropertyUpTo d, ?_⟩
  simp only [hasExtensionProperty_def, hasExtensionPropertyUpTo_def]
  intro h s t hst
  exact h (s.card + t.card) s t hst le_rfl

/-- Over a finite family of at most `d` vertices, a graph with the extension property up to `d`
has a vertex outside the family whose adjacencies to the members follow any prescribed pattern
compatible with the repetitions in the family. -/
theorem HasExtensionPropertyUpTo.exists_adj_iff {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasExtensionPropertyUpTo d) {ι : Type*} [Finite ι] (a : ι → V) (p : ι → Prop)
    (hp : ∀ i j, a i = a j → (p i ↔ p j)) (hι : Nat.card ι ≤ d) :
    ∃ x, (∀ i, x ≠ a i) ∧ ∀ i, G.Adj x (a i) ↔ p i := by
  classical
  have := Fintype.ofFinite ι
  -- The request lists the members whose pattern holds positively and the others negatively.
  obtain ⟨x, hxt, hs, ht⟩ := (hasExtensionPropertyUpTo_def G d).mp hG
    ((Finset.univ.filter p).image a) ((Finset.univ.filter fun i => ¬ p i).image a) (by
      simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter_univ]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      exact hj ((hp j i hji).mpr hi)) (by
      refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
      rwa [Finset.card_filter_add_card_filter_not, Finset.card_univ,
        ← Nat.card_eq_fintype_card])
  have hadj (i : ι) : G.Adj x (a i) ↔ p i := by
    by_cases hi : p i
    · exact iff_of_true (hs _ (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))) hi
    · exact iff_of_false (ht _ (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))) hi
  refine ⟨x, fun i => ?_, hadj⟩
  by_cases hi : p i
  · exact ((hadj i).mpr hi).ne
  · rintro rfl
    exact hxt (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))

/-- Over any finite family of vertices, a graph with the extension property has a vertex outside
the family whose adjacencies to the members follow any prescribed pattern compatible with the
repetitions in the family. -/
theorem HasExtensionProperty.exists_adj_iff {G : SimpleGraph V} (hG : G.HasExtensionProperty)
    {ι : Type*} [Finite ι] (a : ι → V) (p : ι → Prop) (hp : ∀ i j, a i = a j → (p i ↔ p j)) :
    ∃ x, (∀ i, x ≠ a i) ∧ ∀ i, G.Adj x (a i) ↔ p i :=
  (hG.hasExtensionPropertyUpTo _).exists_adj_iff a p hp le_rfl

-- proof-specific: Fin-indexed inductive helper feeding HasExtensionPropertyUpTo.nonempty_embedding.
/-- Every simple graph on `Fin k` with `k ≤ d + 1` embeds as an induced subgraph of any graph with
the extension property up to `d`. -/
private theorem HasExtensionPropertyUpTo.nonempty_embedding_fin {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasExtensionPropertyUpTo d) :
    ∀ {k : ℕ}, k ≤ d + 1 → ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)
  | 0, _, H => ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ Fin.elim0 a⟩⟩
  | m + 1, hm, H => by
    obtain ⟨f⟩ := hG.nonempty_embedding_fin (by omega : m ≤ d + 1) (H.comap Fin.castSuccEmb)
    obtain ⟨z, hz_ne, hadj⟩ := hG.exists_adj_iff f (fun i ↦ H.Adj (Fin.last m) i.castSucc)
      (fun i j hij ↦ by rw [f.injective hij])
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    exact f.nonempty_of_comap_castSucc hz_ne hadj

/-- Every finite graph on at most `d + 1` vertices embeds as an induced subgraph of any graph with
the extension property up to `d`. -/
theorem HasExtensionPropertyUpTo.nonempty_embedding {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasExtensionPropertyUpTo d) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ d + 1) : Nonempty (H ↪g G) := by
  have := Fintype.ofFinite W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  obtain ⟨f⟩ := hG.nonempty_embedding_fin (by rwa [← Nat.card_eq_fintype_card]) (H.comap e.symm)
  exact ⟨⟨e.toEmbedding.trans f.toEmbedding, fun {u v} ↦ by
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding,
      f.map_rel_iff, comap_adj, Equiv.symm_apply_apply]⟩⟩

end SimpleGraph
