/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Homomorphisms into triangle-free graphs

A graph homomorphism `f : H →g G` into a graph `G` without triangles is rigid on short walks. If
two distinct vertices `i` and `j` of `H` are joined by a walk `i, c, d, j` of length three, then
`f i ≠ f j`, since otherwise `f i`, `f c` and `f d` would form a triangle. If two vertices `i` and
`j` of `H` have a common neighbour `c`, then `f i` and `f j` are not adjacent, since otherwise
`f i`, `f c` and `f j` would form a triangle.

So a homomorphism into a triangle-free graph is injective when any two distinct vertices of its
source are joined by a walk of length three, and it reflects adjacency when any two distinct
nonadjacent vertices of its source have a common neighbour. When both hold and the two graphs
have equally many vertices, the homomorphism is an isomorphism. This recognizes a small
triangle-free graph, such as the pentagon or the Petersen graph, from a homomorphism into another
triangle-free graph with as many vertices.

## Main results

* `SimpleGraph.Hom.injective_of_cliqueFree_three`: a homomorphism into a triangle-free graph is
  injective when any two distinct vertices of its source are joined by a walk of length three.
* `SimpleGraph.Hom.map_adj_iff_of_cliqueFree_three`: a homomorphism into a triangle-free graph
  reflects adjacency when any two distinct nonadjacent vertices of its source have a common
  neighbour.
* `SimpleGraph.Hom.nonempty_iso_of_cliqueFree_three`: under both conditions, a homomorphism
  between graphs with equally many vertices, the target being triangle-free, gives an
  isomorphism.
-/

public section

namespace SimpleGraph.Hom

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A homomorphism into a triangle-free graph is injective when any two distinct vertices of its
source are joined by a walk of length three. -/
theorem injective_of_cliqueFree_three (f : H →g G) (hG : G.CliqueFree 3)
    (hH : ∀ ⦃i j : W⦄, i ≠ j → ∃ c d, H.Adj i c ∧ H.Adj c d ∧ H.Adj d j) :
    Function.Injective f := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨c, d, hic, hcd, hdj⟩ := hH hne
  have hdi : G.Adj (f d) (f i) := hij ▸ f.map_adj hdj
  exact hG _ (is3Clique_triple_iff.2 ⟨f.map_adj hic, hdi.symm, f.map_adj hcd⟩)

/-- A homomorphism into a triangle-free graph reflects adjacency when any two distinct nonadjacent
vertices of its source have a common neighbour. -/
theorem map_adj_iff_of_cliqueFree_three (f : H →g G) (hG : G.CliqueFree 3)
    (hH : ∀ ⦃i j : W⦄, i ≠ j → ¬H.Adj i j → ∃ c, H.Adj i c ∧ H.Adj c j) {i j : W} :
    G.Adj (f i) (f j) ↔ H.Adj i j := by
  classical
  refine ⟨fun hadj ↦ ?_, f.map_adj⟩
  by_contra hnot
  have hne : i ≠ j := by
    rintro rfl
    exact hadj.ne rfl
  obtain ⟨c, hic, hcj⟩ := hH hne hnot
  exact hG _ (is3Clique_triple_iff.2 ⟨f.map_adj hic, hadj, f.map_adj hcj⟩)

/-- A homomorphism into a triangle-free graph with as many vertices is an isomorphism when any two
distinct vertices of its source are joined by a walk of length three and any two distinct
nonadjacent vertices of its source have a common neighbour. -/
theorem nonempty_iso_of_cliqueFree_three [Fintype V] [Fintype W] (f : H →g G)
    (hG : G.CliqueFree 3) (hcard : Fintype.card W = Fintype.card V)
    (hH₃ : ∀ ⦃i j : W⦄, i ≠ j → ∃ c d, H.Adj i c ∧ H.Adj c d ∧ H.Adj d j)
    (hH₂ : ∀ ⦃i j : W⦄, i ≠ j → ¬H.Adj i j → ∃ c, H.Adj i c ∧ H.Adj c j) :
    Nonempty (H ≃g G) :=
  ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨f.injective_of_cliqueFree_three hG hH₃, hcard⟩)
    fun _ _ ↦ f.map_adj_iff_of_cliqueFree_three hG hH₂⟩

end SimpleGraph.Hom
