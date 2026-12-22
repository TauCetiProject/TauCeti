/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

import Mathlib.Data.Fintype.Lattice

/-!
# Adding one edge to a chordal graph

A finite chordal graph `G` that is not complete has two distinct nonadjacent vertices `u` and `v`
such that `G ⊔ edge u v` is again chordal and has a unique maximal clique that is not a clique of
`G` (`SimpleGraph.IsChordal.exists_isChordal_sup_edge_existsUnique_maximal`). Moreover that
maximal clique contains every clique of `G ⊔ edge u v` through `u` and `v`
(`SimpleGraph.IsChordal.exists_isChordal_sup_edge`). Adding such edges one at a time joins every
finite chordal graph to the complete graph through chordal graphs, and at each step the cliques
that are new are exactly the cliques inside a single maximal clique. This is how positive definite
completions are built on a chordal pattern: each step specifies one more entry of the matrix, and
only the principal submatrix on the new maximal clique has to be checked.

The proof uses a perfect elimination ordering `σ` of `G`, in which the later neighbours of every
vertex are pairwise adjacent.

* Let `u` be the last vertex that has a nonneighbour after it, and let `v` be such a nonneighbour.
  All vertices after `u` are pairwise adjacent, so `v` is adjacent to every other neighbour of `u`
  that comes after `u`. Then `σ` is still a perfect elimination ordering of `G ⊔ edge u v`
  (`SimpleGraph.IsPerfectEliminationOrder.sup_edge`), so `G ⊔ edge u v` is chordal.
* A clique of `G ⊔ edge u v` through `u` and `v` has no vertex `w` before `u`: such a `w` would be
  adjacent in `G` to both `u` and `v`, which come after it, so `u` and `v` would be adjacent. Hence
  the clique lies in the clique formed by `u` and its neighbours after it
  (`SimpleGraph.IsPerfectEliminationOrder.subset_of_isClique_sup_edge`).

## Main results

* `SimpleGraph.IsPerfectEliminationOrder.sup_edge`: adding an edge `uv`, with `u` before `v` and
  `v` adjacent to every other neighbour of `u` after `u`, keeps a perfect elimination ordering.
* `SimpleGraph.IsPerfectEliminationOrder.subset_of_isClique_sup_edge`: for a perfect elimination
  ordering of `G` and nonadjacent `u` before `v`, every clique of `G ⊔ edge u v` through `u` and
  `v` consists of `u` and neighbours of `u` after it.
* `SimpleGraph.IsChordal.exists_isChordal_sup_edge`: a finite chordal graph that is not complete
  has a nonedge `uv` such that `G ⊔ edge u v` is chordal and has a clique containing every clique
  through `u` and `v`.
* `SimpleGraph.IsChordal.exists_isChordal_sup_edge_existsUnique_maximal`: **chordal completion by
  one edge**, the enlarged graph is chordal and has a unique maximal clique that is not a clique
  of `G`.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Lemma 2.2.5, p. 78.
* R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124, Lemma 3.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {σ : V ≃ Fin n} {u v : V} {s : Set V}

/-- Adding an edge `uv`, where `u` comes before `v`, keeps a perfect elimination ordering perfect
when `v` is adjacent to every other neighbour of `u` that comes after `u`. -/
theorem IsPerfectEliminationOrder.sup_edge (hσ : G.IsPerfectEliminationOrder σ)
    (huv : σ u < σ v) (h : ∀ w, G.Adj u w → σ u < σ w → w ≠ v → G.Adj v w) :
    (G ⊔ edge u v).IsPerfectEliminationOrder σ := by
  -- an edge of `G ⊔ edge u v` towards a later vertex is an edge of `G` or the new edge `uv`
  have hlater {x y : V} (hxy : (G ⊔ edge u v).Adj x y) (hlt : σ x < σ y) :
      G.Adj x y ∨ x = u ∧ y = v := by
    rw [sup_adj, edge_adj] at hxy
    rcases hxy with hxy | ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, -⟩
    · exact .inl hxy
    · exact .inr ⟨hx, hy⟩
    · subst x y
      exact absurd (huv.trans hlt) (lt_irrefl _)
  rw [isPerfectEliminationOrder_iff]
  intro x a b hxa hxb hσa hσb hab
  rw [sup_adj]
  rcases hlater hxa hσa with hxa | ⟨hx, ha⟩ <;> rcases hlater hxb hσb with hxb | ⟨hx', hb⟩
  · exact .inl (hσ.adj hxa hxb hσa hσb hab)
  · subst x b
    exact .inl (h a hxa hσa hab).symm
  · subst x a
    exact .inl (h b hxb hσb hab.symm)
  · exact absurd (ha.trans hb.symm) hab

/-- For a perfect elimination ordering of `G` and a vertex `u` before a vertex `v` not adjacent to
it, every clique of `G ⊔ edge u v` through `u` and `v` consists of `u` and neighbours of `u` in
`G ⊔ edge u v` that come after it. -/
theorem IsPerfectEliminationOrder.subset_of_isClique_sup_edge (hσ : G.IsPerfectEliminationOrder σ)
    (huv : σ u < σ v) (hadj : ¬G.Adj u v) (hs : (G ⊔ edge u v).IsClique s) (hu : u ∈ s)
    (hv : v ∈ s) : s ⊆ insert u {w | (G ⊔ edge u v).Adj u w ∧ σ u < σ w} := by
  intro w hw
  obtain rfl | hwu := eq_or_ne w u
  · exact Set.mem_insert w _
  have huw := hs hu hw hwu.symm
  refine Set.mem_insert_of_mem u ⟨huw, ?_⟩
  by_contra hlt
  have hwu' : σ w < σ u := (not_lt.1 hlt).lt_of_ne (σ.injective.ne hwu)
  have hwv : w ≠ v := by rintro rfl; exact hwu'.not_gt huv
  -- `w` comes before `u` and `v` and is adjacent to both in `G`, so `u` and `v` are adjacent
  have hGu : G.Adj w u := by simpa [sup_adj, edge_adj, hwu, hwv] using huw.symm
  have hGv : G.Adj w v := by simpa [sup_adj, edge_adj, hwu, hwv] using hs hw hv hwv
  exact hadj (hσ.adj hGu hGv hwu' (hwu'.trans huv) (ne_of_apply_ne σ huv.ne))

/-- For any ordering `σ` of the vertices of a graph that is not complete, there are vertices `u`
before `v`, not adjacent, such that `v` is adjacent to every other vertex after `u`: take for `u`
the last vertex with a nonneighbour after it. -/
private theorem exists_lt_not_adj_forall_adj (σ : V ≃ Fin n) (hG : G ≠ ⊤) :
    ∃ u v, σ u < σ v ∧ ¬G.Adj u v ∧ ∀ w, σ u < σ w → w ≠ v → G.Adj v w := by
  have : Finite V := .of_equiv _ σ.symm
  let P : V → Prop := fun x ↦ ∃ y, σ x < σ y ∧ ¬G.Adj x y
  -- a nonedge `ab` gives a vertex with a nonneighbour after it
  have hP : Nonempty {x // P x} := by
    obtain ⟨a, b, hab, hnadj⟩ := ne_top_iff_exists_not_adj.1 hG
    rcases (σ.injective.ne hab).lt_or_gt with h | h
    · exact ⟨a, b, h, hnadj⟩
    · exact ⟨b, a, h, fun h' ↦ hnadj h'.symm⟩
  obtain ⟨⟨u, v, huv, hnadj⟩, hmax⟩ := Finite.exists_max fun x : {x // P x} ↦ σ x
  refine ⟨u, v, huv, hnadj, fun w hw hwv ↦ ?_⟩
  -- the later of `v` and `w` comes after `u`, so it is not a nonneighbour of the earlier one
  by_contra hvw
  rcases (σ.injective.ne hwv).lt_or_gt with h | h
  · exact (hmax ⟨w, v, h, fun h' ↦ hvw h'.symm⟩).not_gt hw
  · exact (hmax ⟨v, w, h, hvw⟩).not_gt huv

/-- A finite chordal graph `G` that is not complete has two distinct nonadjacent vertices `u` and
`v` such that `G ⊔ edge u v` is chordal and has a clique `K` through `u` and `v` that contains
every clique of `G ⊔ edge u v` through `u` and `v`. -/
theorem IsChordal.exists_isChordal_sup_edge [Finite V] (hG : G.IsChordal) (hG' : G ≠ ⊤) :
    ∃ u v, u ≠ v ∧ ¬G.Adj u v ∧ (G ⊔ edge u v).IsChordal ∧
      ∃ K, (G ⊔ edge u v).IsClique K ∧ u ∈ K ∧ v ∈ K ∧
        ∀ s, (G ⊔ edge u v).IsClique s → u ∈ s → v ∈ s → s ⊆ K := by
  obtain ⟨n, σ, hσ⟩ := hG.exists_isPerfectEliminationOrder
  obtain ⟨u, v, huv, hnadj, h⟩ := exists_lt_not_adj_forall_adj σ hG'
  have hσ' := hσ.sup_edge huv fun w _ hw hwv ↦ h w hw hwv
  have hne : u ≠ v := ne_of_apply_ne σ huv.ne
  refine ⟨u, v, hne, hnadj, hσ'.isChordal, _, hσ'.isClique_insert u, Set.mem_insert u _,
    Set.mem_insert_of_mem u ⟨?_, huv⟩, fun s hs hus hvs ↦
      hσ.subset_of_isClique_sup_edge huv hnadj hs hus hvs⟩
  simp [sup_adj, edge_adj, hne]

/-- **Chordal completion by one edge.** A finite chordal graph `G` that is not complete has two
distinct nonadjacent vertices `u` and `v` such that `G ⊔ edge u v` is chordal and has a unique
maximal clique that is not a clique of `G`. -/
theorem IsChordal.exists_isChordal_sup_edge_existsUnique_maximal [Finite V] (hG : G.IsChordal)
    (hG' : G ≠ ⊤) :
    ∃ u v, u ≠ v ∧ ¬G.Adj u v ∧ (G ⊔ edge u v).IsChordal ∧
      ∃! s, Maximal (G ⊔ edge u v).IsClique s ∧ ¬G.IsClique s := by
  obtain ⟨u, v, hne, hnadj, hc, K, hK, hu, hv, hmax⟩ := hG.exists_isChordal_sup_edge hG'
  have hiff (s : Set V) := maximal_isClique_sup_edge_and_not_isClique_iff (s := s) hne hnadj hK
    hu hv hmax
  exact ⟨u, v, hne, hnadj, hc, K, (hiff K).2 rfl, fun s hs ↦ (hiff s).1 hs⟩

end SimpleGraph
