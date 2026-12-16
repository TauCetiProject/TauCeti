/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Regular bipartite graphs with as few vertices as possible

In the complete bipartite graph with parts `W` and `X` the vertices of `W` have degree `|X|` and
those of `X` have degree `|W|`. Conversely, a bipartite graph that is `m`-regular has at least `m`
vertices in each part, if it has any vertex at all, and if it has `2 m` vertices it is the complete
bipartite graph `Kₘ,ₘ`.

## Main results

* `SimpleGraph.degree_completeBipartiteGraph_inl`, `SimpleGraph.degree_completeBipartiteGraph_inr`:
  the degrees in a complete bipartite graph.
* `SimpleGraph.IsRegularOfDegree.nonempty_iso_completeBipartiteGraph`: an `m`-regular bipartite
  graph on `2 m` vertices is `Kₘ,ₘ`.
-/

public section

open Finset

namespace SimpleGraph

variable {W X : Type*}

/-- A vertex of the first part of a complete bipartite graph is adjacent to the whole second
part. -/
@[simp]
theorem degree_completeBipartiteGraph_inl [Fintype X] (w : W)
    [Fintype ((completeBipartiteGraph W X).neighborSet (.inl w))] :
    (completeBipartiteGraph W X).degree (.inl w) = Fintype.card X := by
  have h : (completeBipartiteGraph W X).neighborFinset (.inl w) = univ.map .inr := by
    ext (x | x) <;> simp
  rw [← card_neighborFinset_eq_degree, h, card_map, card_univ]

/-- A vertex of the second part of a complete bipartite graph is adjacent to the whole first
part. -/
@[simp]
theorem degree_completeBipartiteGraph_inr [Fintype W] (x : X)
    [Fintype ((completeBipartiteGraph W X).neighborSet (.inr x))] :
    (completeBipartiteGraph W X).degree (.inr x) = Fintype.card W := by
  have h : (completeBipartiteGraph W X).neighborFinset (.inr x) = univ.map .inl := by
    ext (w | w) <;> simp
  rw [← card_neighborFinset_eq_degree, h, card_map, card_univ]

variable {V : Type*} [Fintype V] [Fintype W] [Fintype X] {G : SimpleGraph V} [G.LocallyFinite]

/-- **An `m`-regular bipartite graph on `2 m` vertices is `Kₘ,ₘ`.** The parts of the complete
bipartite graph may be any two types with `m` elements. -/
theorem IsRegularOfDegree.nonempty_iso_completeBipartiteGraph {m : ℕ}
    (hG : G.IsRegularOfDegree m) (hb : G.IsBipartite) (hV : Fintype.card V = 2 * m)
    (hW : Fintype.card W = m) (hX : Fintype.card X = m) :
    Nonempty (G ≃g completeBipartiteGraph W X) := by
  classical
  obtain ⟨c⟩ := hb
  let P : Finset V := {v | c v = 0}
  have hP {v w : V} (hvw : G.Adj v w) : v ∈ P ↔ w ∉ P := by
    have := c.valid hvw
    simp only [P, mem_filter, mem_univ, true_and]
    omega
  -- The neighbours of a vertex lie in the other part, which therefore has at least `m` vertices.
  have hsub {v : V} (hv : v ∈ P) : G.neighborFinset v ⊆ Pᶜ := fun w hw ↦
    mem_compl.2 ((hP ((G.mem_neighborFinset v w).1 hw)).1 hv)
  have hsub' {v : V} (hv : v ∉ P) : G.neighborFinset v ⊆ P := fun w hw ↦
    (hP ((G.mem_neighborFinset v w).1 hw).symm).2 hv
  have hle {v : V} (hv : v ∈ P) : m ≤ #Pᶜ := by simpa [hG v] using card_le_card (hsub hv)
  have hle' {v : V} (hv : v ∉ P) : m ≤ #P := by simpa [hG v] using card_le_card (hsub' hv)
  have hcard : #P = m ∧ #Pᶜ = m := by
    have hadd := P.card_add_card_compl
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · omega
    have hboth : m ≤ #P ∧ m ≤ #Pᶜ := by
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      by_cases hv : v ∈ P
      · obtain ⟨w, hw⟩ := card_pos.1 (hm.trans_le (hle hv))
        exact ⟨hle' (mem_compl.1 hw), hle hv⟩
      · obtain ⟨w, hw⟩ := card_pos.1 (hm.trans_le (hle' hv))
        exact ⟨hle' hv, hle hw⟩
    omega
  -- So every vertex is adjacent to the whole other part.
  have hadj {v w : V} (hv : v ∈ P) (hw : w ∉ P) : G.Adj v w := by
    rw [← mem_neighborFinset, eq_of_subset_of_card_le (hsub hv) (by simp [hcard.2, hG v])]
    exact mem_compl.2 hw
  let eW : W ≃ {v // v ∈ P} := Fintype.equivOfCardEq (by simp [hW, hcard.1])
  let eX : X ≃ {v // v ∉ P} := Fintype.equivOfCardEq (by
    rw [hX, Fintype.card_subtype_compl, Fintype.card_coe, hcard.1]; omega)
  refine ⟨(RelIso.mk ((eW.sumCongr eX).trans (Equiv.sumCompl (· ∈ P))) ?_ :
    completeBipartiteGraph W X ≃g G).symm⟩
  rintro (a | a) (b | b)
  · simpa using fun h ↦ (hP h).1 (eW a).property (eW b).property
  · simpa using hadj (eW a).property (eX b).property
  · simpa using (hadj (eW b).property (eX a).property).symm
  · simpa using fun h ↦ (eX a).property ((hP h).2 (eX b).property)

end SimpleGraph
