/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Helly
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Sum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tree decompositions of graphs

A tree decomposition of a graph `G` is a tree whose nodes carry finite sets of vertices of `G`,
the *bags*, such that both ends of every edge of `G` lie in a common bag, and such that for every
vertex the nodes whose bags contain it induce a nonempty connected subgraph of the tree. It
records how `G` is assembled from the bags along a tree, and small bags give small separators.

This file defines tree decompositions, proves that cliques lie in bags and that the nodes meeting
a connected set are connected, and gives the constructions by which decompositions are made: one
bag, blow-up along a map with finite fibres, restriction along a copy, and gluing along a clique.
The least possible size of the bags, the treewidth, is studied in
`TauCeti.Combinatorics.SimpleGraph.TreeDecomposition.Treewidth`.

## Main definitions

* `SimpleGraph.TreeDecomposition G ι`: a tree decomposition of `G` over a tree with node type `ι`.
* `SimpleGraph.TreeDecomposition.oneBag`: the decomposition of a finite graph with a single bag.
* `SimpleGraph.TreeDecomposition.reindex`: transport along an equivalence of node types.
* `SimpleGraph.TreeDecomposition.blowUp`: the decomposition of `G` obtained from one of `H` and a
  map from `G` to `H` with finite fibres that sends the ends of an edge to equal or adjacent
  vertices.
* `SimpleGraph.TreeDecomposition.comap`: the decomposition of `H` obtained from one of `G` and a
  copy of `H` in `G`.
* `SimpleGraph.TreeDecomposition.glue`: the decomposition of `G` obtained from decompositions of
  two induced subgraphs by joining a node of each whose bags contain all common vertices.

## Main results

* `SimpleGraph.TreeDecomposition.exists_subset_bag_of_isClique`: every finite clique lies in a bag.
* `SimpleGraph.TreeDecomposition.connected_induce_setOf_exists_mem_bag`: the nodes whose bags meet
  a connected set of vertices induce a connected subgraph of the tree.

## References

* N. Robertson, P. D. Seymour, *Graph minors. II. Algorithmic aspects of tree-width*,
  J. Algorithms 7 (1986), 309–322.
* G. Joret, W. Lochet, M. T. Seweryn, *Edge separators for graphs excluding a minor*, §2.
-/

public section

open Function

namespace SimpleGraph

variable {V W ι κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A **tree decomposition** of a graph `G` over the node type `ι`: a tree on `ι` together with a
finite set of vertices of `G`, the bag, at every node, such that both ends of every edge of `G`
lie in a common bag and, for every vertex `v`, the nodes whose bags contain `v` induce a connected
subgraph of the tree. Connected graphs are nonempty, so in particular every vertex lies in a bag
(`SimpleGraph.TreeDecomposition.exists_mem_bag`). -/
@[ext]
structure TreeDecomposition (G : SimpleGraph V) (ι : Type*) where
  /-- The tree on the nodes of the decomposition. -/
  tree : SimpleGraph ι
  /-- The bag of a node. -/
  bag : ι → Finset V
  /-- The graph on the nodes is a tree. -/
  isTree_tree : tree.IsTree
  /-- Both ends of every edge lie in a common bag. -/
  exists_mem_bag_of_adj {u v : V} (h : G.Adj u v) : ∃ i, u ∈ bag i ∧ v ∈ bag i
  /-- The nodes whose bags contain a given vertex induce a connected subgraph of the tree. -/
  connected_induce_setOf_mem_bag (v : V) : (tree.induce {i | v ∈ bag i}).Connected

namespace TreeDecomposition

/-- Every vertex lies in a bag. -/
theorem exists_mem_bag (D : G.TreeDecomposition ι) (v : V) : ∃ i, v ∈ D.bag i := by
  obtain ⟨i, hi⟩ := (D.connected_induce_setOf_mem_bag v).nonempty
  exact ⟨i, hi⟩

/-- A graph with a tree decomposition over a finite tree has finitely many vertices: they all lie in
the finitely many finite bags. -/
theorem finite [Finite ι] (D : G.TreeDecomposition ι) : Finite V := by
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion fun i ↦ (D.bag i).finite_toSet).subset ?_)
  exact fun v _ ↦ Set.mem_iUnion.2 (D.exists_mem_bag v)

/-- **Every finite clique lies in a bag** of a tree decomposition. Finiteness matters only for
infinite trees, where an infinite clique need not lie in a single bag. -/
theorem exists_subset_bag_of_isClique (D : G.TreeDecomposition ι) {s : Finset V}
    (hs : G.IsClique s) : ∃ i, s ⊆ D.bag i := by
  -- The subtrees of the vertices of the clique pairwise intersect.
  obtain ⟨i, hi⟩ := D.isTree_tree.helly_theorem (F := fun v ↦ {i | v ∈ D.bag i}) (s := s)
    (fun v _ ↦ (D.connected_induce_setOf_mem_bag v).preconnected) fun u hu v hv ↦ by
      obtain rfl | huv := eq_or_ne u v
      · obtain ⟨i, hi⟩ := D.exists_mem_bag u
        exact ⟨i, hi, hi⟩
      · exact D.exists_mem_bag_of_adj (hs hu hv huv)
  exact ⟨i, fun v hv ↦ Set.mem_iInter₂.1 hi v hv⟩

/-- The nodes whose bags meet a connected set of vertices induce a connected subgraph of the
tree. -/
theorem connected_induce_setOf_exists_mem_bag (D : G.TreeDecomposition ι) {U : Set V}
    (hU : (G.induce U).Connected) : (D.tree.induce {i | ∃ v ∈ U, v ∈ D.bag i}).Connected := by
  obtain ⟨⟨v₀, hv₀⟩⟩ := hU.nonempty
  obtain ⟨i₀, hi₀⟩ := D.exists_mem_bag v₀
  -- Two nodes whose bags share a vertex `v` of `U` are joined within the subtree of `v`.
  have key {v : V} (hv : v ∈ U) {i j : ι} (hi : v ∈ D.bag i) (hj : v ∈ D.bag j) :
      (D.tree.induce {i | ∃ v ∈ U, v ∈ D.bag i}).Reachable ⟨i, v, hv, hi⟩ ⟨j, v, hv, hj⟩ := by
    have hsub : {i | v ∈ D.bag i} ⊆ {i | ∃ v ∈ U, v ∈ D.bag i} := fun _ hk ↦ ⟨v, hv, hk⟩
    exact (D.connected_induce_setOf_mem_bag v ⟨i, hi⟩ ⟨j, hj⟩).map
      (D.tree.induceHomOfLE hsub).toHom
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨i₀, v₀, hv₀, hi₀⟩, ?_⟩
  rintro ⟨i, v, hv, hi⟩
  -- Follow a walk of `U` from `v₀` to `v`; consecutive vertices share a bag.
  refine (hU ⟨v₀, hv₀⟩ ⟨v, hv⟩).imp_of_adj
    (p := fun u : U ↦ ∀ j (hj : (u : V) ∈ D.bag j),
      (D.tree.induce {i | ∃ v ∈ U, v ∈ D.bag i}).Reachable
        ⟨i₀, v₀, hv₀, hi₀⟩ ⟨j, u, u.property, hj⟩)
    (fun a b hab ha j hj ↦ ?_) (fun j hj ↦ key hv₀ hi₀ hj) i hi
  obtain ⟨k, hka, hkb⟩ := D.exists_mem_bag_of_adj hab
  exact (ha k hka).trans (key b.property hkb hj)

/-! ### Constructions -/

/-- The tree decomposition of a finite graph with one node, whose bag is the set of all
vertices. -/
def oneBag (G : SimpleGraph V) [Fintype V] : G.TreeDecomposition Unit where
  tree := ⊥
  bag _ := Finset.univ
  isTree_tree := .of_subsingleton
  exists_mem_bag_of_adj _ := ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
  connected_induce_setOf_mem_bag v :=
    have : Nonempty {_i : Unit | v ∈ Finset.univ} := ⟨⟨(), Finset.mem_univ v⟩⟩
    ⟨.of_subsingleton⟩

@[simp]
theorem tree_oneBag [Fintype V] : (oneBag G).tree = ⊥ := (rfl)

@[simp]
theorem bag_oneBag [Fintype V] (i : Unit) : (oneBag G).bag i = Finset.univ := (rfl)

/-- Transport of a tree decomposition along an equivalence of node types. -/
def reindex (D : G.TreeDecomposition ι) (e : ι ≃ κ) : G.TreeDecomposition κ where
  tree := D.tree.comap e.symm
  bag := D.bag ∘ e.symm
  isTree_tree := (Iso.comap e.symm D.tree).isTree_iff.2 D.isTree_tree
  exists_mem_bag_of_adj h := by simpa [e.symm.surjective.exists] using D.exists_mem_bag_of_adj h
  connected_induce_setOf_mem_bag v :=
    ((Iso.comap e.symm D.tree).induce (e.symm.bijOn fun _ ↦ Iff.rfl)).connected_iff.2
      (D.connected_induce_setOf_mem_bag v)

@[simp]
theorem tree_reindex (D : G.TreeDecomposition ι) (e : ι ≃ κ) :
    (D.reindex e).tree = D.tree.comap e.symm := (rfl)

@[simp]
theorem bag_reindex (D : G.TreeDecomposition ι) (e : ι ≃ κ) (k : κ) :
    (D.reindex e).bag k = D.bag (e.symm k) := (rfl)

section BlowUp

variable {f : V → W}

/-- **Blowing up a tree decomposition.** Let `f` be a map from the vertices of `G` to those of `H`
with finite fibres that sends the ends of every edge of `G` to equal or adjacent vertices. A tree
decomposition of `H` gives one of `G` on the same tree: the bags are the preimages of the bags of
`H`. -/
noncomputable def blowUp (D : H.TreeDecomposition ι) (f : V → W) (hf : ∀ w, (f ⁻¹' {w}).Finite)
    (hadj : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) : G.TreeDecomposition ι where
  tree := D.tree
  bag i := ((D.bag i).finite_toSet.preimage' fun w _ ↦ hf w).toFinset
  isTree_tree := D.isTree_tree
  exists_mem_bag_of_adj {u v} h := by
    obtain h | h := hadj h
    · simpa [h] using D.exists_mem_bag (f v)
    · simpa using D.exists_mem_bag_of_adj h
  connected_induce_setOf_mem_bag v := by
    have h : {i | v ∈ ((D.bag i).finite_toSet.preimage' fun w _ ↦ hf w).toFinset} =
        {i | f v ∈ D.bag i} := by ext; simp
    rw [h]
    exact D.connected_induce_setOf_mem_bag (f v)

variable {hf : ∀ w, (f ⁻¹' {w}).Finite}
  {hadj : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)}

@[simp]
theorem tree_blowUp (D : H.TreeDecomposition ι) : (D.blowUp f hf hadj).tree = D.tree := (rfl)

@[simp]
theorem mem_bag_blowUp (D : H.TreeDecomposition ι) {i : ι} {v : V} :
    v ∈ (D.blowUp f hf hadj).bag i ↔ f v ∈ D.bag i := by
  simp [blowUp]

/-- If the fibres over the vertices of a bag have at most `q` elements, blowing up multiplies the
size of this bag by at most `q`. -/
theorem card_bag_blowUp_le (D : H.TreeDecomposition ι) {q : ℕ} {i : ι}
    (hq : ∀ w ∈ D.bag i, (f ⁻¹' {w}).encard ≤ q) :
    ((D.blowUp f hf hadj).bag i).card ≤ (D.bag i).card * q := by
  classical
  rw [mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (fun v hv ↦ D.mem_bag_blowUp.1 hv) q
    fun w hw ↦ ?_
  rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
  exact (Set.encard_le_encard fun v hv ↦ by simp_all).trans (hq w hw)

end BlowUp

/-- A tree decomposition of `G` restricts along a copy of `H` in `G`, on the same tree: the bags
are the sets of vertices of `H` that the copy sends into the bags of `G`. -/
noncomputable def comap (D : G.TreeDecomposition ι) (f : Copy H G) : H.TreeDecomposition ι :=
  D.blowUp f (fun _ ↦ (Set.finite_singleton _).preimage f.injective.injOn)
    fun _ _ h ↦ .inr (f.toHom.map_adj h)

@[simp]
theorem tree_comap (D : G.TreeDecomposition ι) (f : Copy H G) : (D.comap f).tree = D.tree := (rfl)

@[simp]
theorem mem_bag_comap (D : G.TreeDecomposition ι) (f : Copy H G) {i : ι} {w : W} :
    w ∈ (D.comap f).bag i ↔ f w ∈ D.bag i := by
  simp [comap]

/-- Restriction along a copy does not enlarge the bags. -/
theorem card_bag_comap_le (D : G.TreeDecomposition ι) (f : Copy H G) (i : ι) :
    ((D.comap f).bag i).card ≤ (D.bag i).card :=
  Finset.card_le_card_of_injOn f (fun _ hw ↦ (D.mem_bag_comap f).1 hw) f.injective.injOn

section Glue

variable {s t : Set V}

/-- The nodes of `Sum.elim B₁ B₂` whose bags contain `v`, for bags pushed forward from the induced
subgraphs on `s` and `t`. -/
private theorem setOf_mem_elim_map_eq (B₁ : ι → Finset s) (B₂ : κ → Finset t) (v : V) :
    {x : ι ⊕ κ | v ∈ Sum.elim (fun a ↦ (B₁ a).map (.subtype _))
        (fun b ↦ (B₂ b).map (.subtype _)) x} =
      Sum.inl '' {a | ∃ h : v ∈ s, ⟨v, h⟩ ∈ B₁ a} ∪
        Sum.inr '' {b | ∃ h : v ∈ t, ⟨v, h⟩ ∈ B₂ b} := by
  ext (a | b) <;> simp

/-- **Gluing tree decompositions.** Let every vertex of `G` lie in `s` or in `t`, and every edge
within `s` or within `t`. Decompositions of the subgraphs induced on `s` and on `t`, with nodes `i`
and `j` whose bags contain `s ∩ t`, give a decomposition of `G`: join the two trees by the edge
from `i` to `j` and keep all bags. -/
def glue (D₁ : (G.induce s).TreeDecomposition ι) (D₂ : (G.induce t).TreeDecomposition κ)
    (hst : s ∪ t = Set.univ) (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ s ∧ v ∈ s ∨ u ∈ t ∧ v ∈ t)
    (i : ι) (j : κ) (hi : ∀ v (hs : v ∈ s), v ∈ t → ⟨v, hs⟩ ∈ D₁.bag i)
    (hj : ∀ v (ht : v ∈ t), v ∈ s → ⟨v, ht⟩ ∈ D₂.bag j) : G.TreeDecomposition (ι ⊕ κ) where
  tree := (D₁.tree ⊕g D₂.tree) ⊔ edge (.inl i) (.inr j)
  bag := Sum.elim (fun a ↦ (D₁.bag a).map (.subtype _)) (fun b ↦ (D₂.bag b).map (.subtype _))
  isTree_tree := D₁.isTree_tree.sum_sup_edge D₂.isTree_tree
  exists_mem_bag_of_adj {u v} h := by
    obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ := hG h
    · obtain ⟨a, ha⟩ := D₁.exists_mem_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h
      exact ⟨.inl a, by simpa [hu, hv] using ha⟩
    · obtain ⟨b, hb⟩ := D₂.exists_mem_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h
      exact ⟨.inr b, by simpa [hu, hv] using hb⟩
  connected_induce_setOf_mem_bag v := by
    rw [setOf_mem_elim_map_eq]
    set T := (D₁.tree ⊕g D₂.tree) ⊔ edge (.inl i) (.inr j) with hT
    -- The nodes on each side whose bags contain `v` are connected in the joined tree.
    have h₁ (hs : v ∈ s) : (T.induce (Sum.inl '' {a | ∃ h : v ∈ s, ⟨v, h⟩ ∈ D₁.bag a})).Connected :=
      (D₁.connected_induce_setOf_mem_bag ⟨v, hs⟩).map
        (induceHom ((Hom.ofLE le_sup_left).comp Embedding.sumInl.toHom)
          fun a ha ↦ Set.mem_image_of_mem _ ⟨hs, ha⟩)
        (by rintro ⟨_, a, ⟨-, ha⟩, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)
    have h₂ (ht : v ∈ t) : (T.induce (Sum.inr '' {b | ∃ h : v ∈ t, ⟨v, h⟩ ∈ D₂.bag b})).Connected :=
      (D₂.connected_induce_setOf_mem_bag ⟨v, ht⟩).map
        (induceHom ((Hom.ofLE le_sup_left).comp Embedding.sumInr.toHom)
          fun b hb ↦ Set.mem_image_of_mem _ ⟨ht, hb⟩)
        (by rintro ⟨_, b, ⟨-, hb⟩, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩)
    by_cases hs : v ∈ s <;> by_cases ht : v ∈ t
    · -- A common vertex lies in the bags of `i` and `j`, which are adjacent.
      exact connected_induce_union (h₁ hs).preconnected (h₂ ht).preconnected
        (Set.mem_image_of_mem _ ⟨hs, hi v hs ht⟩) (Set.mem_image_of_mem _ ⟨ht, hj v ht hs⟩)
        (by simp [hT, edge_adj])
    · have he : {b | ∃ h : v ∈ t, ⟨v, h⟩ ∈ D₂.bag b} = ∅ := by ext; simp [ht]
      rw [he, Set.image_empty, Set.union_empty]
      exact h₁ hs
    · have he : {a | ∃ h : v ∈ s, ⟨v, h⟩ ∈ D₁.bag a} = ∅ := by ext; simp [hs]
      rw [he, Set.image_empty, Set.empty_union]
      exact h₂ ht
    · exact absurd (hst.ge (Set.mem_univ v)) (by simp [hs, ht])

variable {D₁ : (G.induce s).TreeDecomposition ι} {D₂ : (G.induce t).TreeDecomposition κ}
  {hst : s ∪ t = Set.univ} {hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ s ∧ v ∈ s ∨ u ∈ t ∧ v ∈ t}
  {i : ι} {j : κ} {hi : ∀ v (hs : v ∈ s), v ∈ t → ⟨v, hs⟩ ∈ D₁.bag i}
  {hj : ∀ v (ht : v ∈ t), v ∈ s → ⟨v, ht⟩ ∈ D₂.bag j}

@[simp]
theorem tree_glue : (glue D₁ D₂ hst hG i j hi hj).tree =
    (D₁.tree ⊕g D₂.tree) ⊔ edge (.inl i) (.inr j) := (rfl)

@[simp]
theorem bag_glue_inl (a : ι) : (glue D₁ D₂ hst hG i j hi hj).bag (.inl a) =
    (D₁.bag a).map (.subtype _) := (rfl)

@[simp]
theorem bag_glue_inr (b : κ) : (glue D₁ D₂ hst hG i j hi hj).bag (.inr b) =
    (D₂.bag b).map (.subtype _) := (rfl)

end Glue

end TreeDecomposition

end SimpleGraph
