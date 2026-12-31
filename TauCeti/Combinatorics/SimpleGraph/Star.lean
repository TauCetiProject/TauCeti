/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fintype.Sum

/-!
# Star graphs and the complete bipartite graph `K_{1,n}`

Mathlib has two descriptions of a star: the graph `SimpleGraph.starGraph c` on a vertex type `V`,
in which the centre `c` is adjacent to every other vertex and there are no other edges, and the
complete bipartite graph `completeBipartiteGraph Unit W` on `Unit ⊕ W`. This file identifies the
graphs isomorphic to the second with the graphs of the first form, so that a statement about
graphs isomorphic to `K_{1,n}` can be proved or used with a centre on the vertex type at hand. It
also computes the distances in a star.

## Main statements

* `SimpleGraph.Iso.eq_starGraph`: a graph isomorphic to `completeBipartiteGraph Unit W` is the
  star centred at the vertex sent to `Sum.inl ()`.
* `SimpleGraph.nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph`: on a finite
  vertex type with one vertex more than `W`, a graph is isomorphic to
  `completeBipartiteGraph Unit W` if and only if it is `starGraph c` for some vertex `c`.
* `SimpleGraph.Connected.exists_eq_starGraph_or_eq_top`: a connected graph in which each vertex
  that is not adjacent to some other vertex has degree `1` is a star or a complete graph.
* `SimpleGraph.dist_starGraph`: in a star, two distinct vertices are at distance `1` when one of
  them is the centre and at distance `2` otherwise.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-- Adjacency in `completeBipartiteGraph Unit W`, read as the star centred at `Sum.inl ()`
(`SimpleGraph.starGraph_inl_unitMk`). -/
theorem completeBipartiteGraph_unit_adj {x y : Unit ⊕ W} :
    (completeBipartiteGraph Unit W).Adj x y ↔ x ≠ y ∧ (x = .inl () ∨ y = .inl ()) := by
  rw [← starGraph_inl_unitMk, starGraph_adj]

/-- A graph isomorphic to the complete bipartite graph `completeBipartiteGraph Unit W` is the
star centred at the vertex that the isomorphism sends to `Sum.inl ()`. -/
theorem Iso.eq_starGraph (φ : G ≃g completeBipartiteGraph Unit W) :
    G = starGraph (φ.symm (.inl ())) := by
  have h (a : V) : φ a = .inl () ↔ a = φ.symm (.inl ()) :=
    ⟨fun h ↦ by rw [← h, φ.symm_apply_apply], fun h ↦ by rw [h, φ.apply_symm_apply]⟩
  ext a b
  rw [← φ.map_rel_iff, completeBipartiteGraph_unit_adj, starGraph_adj]
  simp [h]

/-- On a finite vertex type `V` with one vertex more than `W`, a graph is isomorphic to the
complete bipartite graph `completeBipartiteGraph Unit W` if and only if it is the star
`starGraph c` centred at some vertex `c`. -/
theorem nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph [Fintype V] [Fintype W]
    (h : Fintype.card V = Fintype.card W + 1) :
    Nonempty (G ≃g completeBipartiteGraph Unit W) ↔ ∃ c, G = starGraph c := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨_, φ.eq_starGraph⟩, ?_⟩
  rintro ⟨c, rfl⟩
  classical
  have hcard : Fintype.card V = Fintype.card (Unit ⊕ W) := by
    rw [h, Fintype.card_sum, Fintype.card_unit, add_comm]
  -- An equivalence `V ≃ Unit ⊕ W` that sends the centre `c` to `Sum.inl ()`.
  let e₀ : V ≃ Unit ⊕ W := Fintype.equivOfCardEq hcard
  let e : V ≃ Unit ⊕ W := e₀.trans (Equiv.swap (e₀ c) (.inl ()))
  have hec : e c = .inl () := by simp [e]
  refine ⟨⟨e, fun {a b} ↦ ?_⟩⟩
  rw [completeBipartiteGraph_unit_adj, starGraph_adj, ← hec]
  simp

/-- A connected graph in which each vertex that is not adjacent to some other vertex has degree
`1` is a star or a complete graph. -/
theorem Connected.exists_eq_starGraph_or_eq_top [G.LocallyFinite] (hG : G.Connected)
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → G.degree u = 1) : (∃ c, G = starGraph c) ∨ G = ⊤ := by
  refine or_iff_not_imp_right.2 fun htop ↦ ?_
  obtain ⟨u, w, huw, hadj⟩ := ne_top_iff_exists_not_adj.1 htop
  -- The vertex `u` has degree `1`; let `c` be its neighbour.
  obtain ⟨c, huc, hc⟩ := degree_eq_one_iff_existsUnique_adj.1 (h u w huw hadj)
  -- `c` is adjacent to every other vertex: otherwise `c` has degree `1`, so `{u, c}` is closed
  -- under adjacency, and `w` is not in it.
  have hcuniv : G.IsUniversal c := by
    intro y hcy
    by_contra hcy'
    obtain ⟨c', -, hc'⟩ := degree_eq_one_iff_existsUnique_adj.1 (h c y hcy hcy')
    have hcu (z : V) (hz : G.Adj c z) : z = u := (hc' z hz).trans (hc' u huc.symm).symm
    obtain ⟨p⟩ := hG.preconnected u w
    have hw : w ∉ ({u, c} : Set V) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨huw.symm, fun hwc ↦ hadj (hwc ▸ huc)⟩
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart ({u, c} : Set V) (by simp) hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd1 hd2
    rcases hd1 with hdu | hdc
    · exact hd2 (Or.inr (hc d.snd (hdu ▸ d.adj)))
    · exact hd2 (Or.inl (hcu d.snd (hdc ▸ d.adj)))
  -- Each vertex `a ≠ c` has degree `1`, and its neighbour is `c`.
  have hleaf (a : V) (hac : a ≠ c) (b : V) (hab : G.Adj a b) : b = c := by
    by_cases hau : a = u
    · exact hc b (hau ▸ hab)
    · obtain ⟨d, -, hd⟩ := degree_eq_one_iff_existsUnique_adj.1
        (h a u hau fun hau' ↦ hac (hc a hau'.symm))
      exact (hd b hab).trans (hd c (hcuniv (Ne.symm hac)).symm).symm
  refine ⟨c, le_antisymm (fun a b hab ↦ starGraph_adj.2 ⟨hab.ne, ?_⟩) (starGraph_le_iff.2 hcuniv)⟩
  by_contra hne
  rw [not_or] at hne
  exact hne.2 (hleaf a hne.1 b hab)

/-- **Distances in a star.** In the star centred at `r`, two distinct vertices are at distance `1`
when one of them is the centre and at distance `2` otherwise. -/
theorem dist_starGraph [DecidableEq V] {r : V} (u v : V) :
    (starGraph r).dist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hr
  · simp [huv]
  · exact dist_eq_one_iff_adj.2 (starGraph_adj.2 ⟨huv, hr⟩)
  · rw [not_or] at hr
    have hle : (starGraph r).dist u v ≤ 2 :=
      dist_le (.cons (starGraph_center_adj' (Ne.symm hr.1))
        (.cons (starGraph_center_adj (Ne.symm hr.2)) .nil))
    have h0 : (starGraph r).dist u v ≠ 0 := ((connected_starGraph r).pos_dist_of_ne huv).ne'
    have h1 : (starGraph r).dist u v ≠ 1 := fun h ↦ by
      simp_all [dist_eq_one_iff_adj]
    omega

end SimpleGraph
