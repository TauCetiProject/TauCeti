/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Dynamics.ForwardOrbit

/-!
# Forgetting the directions of an arborescence

The graph `TauCeti.parentGraph r p` has the unordered edges `{v, p v}` for `v ≠ r`.
If `p` is an arborescence converging to `r`, this graph is a tree. Conversely, every tree
has exactly one parent-function arborescence converging to a specified root whose arcs
are edges of the tree. Thus forgetting directions gives a bijection between these
arborescences and trees on the same vertex type.

The nonroot vertices also biject with the edges of the resulting tree. Consequently,
the product of symmetric arc weights agrees with the product of the unordered edge
weights. These correspondences explain the relation between directed and undirected
weighted spanning-tree enumerations.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of 1 February 2013,
  Example 10.6, p. 194.
-/

public section

namespace TauCeti

variable {V : Type*} {r : V} {p q : V → V}

/-- The undirected graph of the parent arcs away from the root. Loops are discarded. -/
def parentGraph (r : V) (p : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b ↦ a ≠ r ∧ p a = b

/-- An edge of the parent graph is a parent arc in either direction, with distinct ends. -/
@[simp]
theorem parentGraph_adj {a b : V} :
    (parentGraph r p).Adj a b ↔ a ≠ b ∧ ((a ≠ r ∧ p a = b) ∨ (b ≠ r ∧ p b = a)) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Every nonroot vertex of an arborescence is adjacent to its parent. -/
theorem IsArborescence.adj_parentGraph (hp : IsArborescence r p) {v : V} (hv : v ≠ r) :
    (parentGraph r p).Adj v (p v) :=
  parentGraph_adj.mpr ⟨hp.ne_apply hv, .inl ⟨hv, rfl⟩⟩

/-- Forgetting the directions of an arborescence gives a tree, even on an infinite vertex type. -/
theorem IsArborescence.isTree_parentGraph (hp : IsArborescence r p) :
    (parentGraph r p).IsTree := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  let Q : _root_.Quiver V := ⟨fun a b ↦ PLift (a ≠ r ∧ p a = b)⟩
  have hgraph : @Quiver.underlyingGraph V Q = parentGraph r p := by
    ext a b
    simp [Quiver.underlyingGraph_adj, parentGraph_adj, Quiver.Hom, Q]
  refine ⟨(parentGraph r p).connected_iff_exists_forall_reachable.mpr ⟨r, fun v ↦ ?_⟩, ?_⟩
  · exact ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr
      (hp.reflTransGen (fun _ hv ↦ hp.adj_parentGraph hv) v)).symm
  · rw [← hgraph]
    exact @Quiver.isAcyclic_underlyingGraph_of_lt V Q ℕ _ _ d
      (fun _ _ e _ ↦ e.down.2 ▸ hd _ e.down.1)
      (fun _ _ _ e f _ _ ↦ e.down.2.symm.trans f.down.2)

/-- The unordered parent edges of an arborescence are indexed without repetition by its
nonroot vertices. -/
noncomputable def IsArborescence.parentEdgeEquiv (hp : IsArborescence r p) :
    {v : V // v ≠ r} ≃ (parentGraph r p).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.val, p v.val), hp.adj_parentGraph v.property⟩) <| by
    constructor
    · intro a b h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
      · exact Subtype.ext h.1
      · obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
        have ha := hd a.val a.property
        have hb := hd b.val b.property
        rw [h.2] at ha
        rw [← h.1] at hb
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases parentGraph_adj.mp he with ⟨_, ⟨ha, hab⟩ | ⟨hb, hba⟩⟩
        · exact ⟨⟨a, ha⟩, Subtype.ext (by simp [hab])⟩
        · exact ⟨⟨b, hb⟩, Subtype.ext (by simp [hba, Sym2.eq_swap])⟩

/-- The edge corresponding to a nonroot vertex is its unordered parent arc. -/
@[simp]
theorem IsArborescence.parentEdgeEquiv_apply (hp : IsArborescence r p) (v : {v : V // v ≠ r}) :
    (hp.parentEdgeEquiv v).val = s(v.val, p v.val) := (rfl)

/-- Among parent maps fixing the root, the graph of an arborescence determines the parent map.
In fact, inclusion of the arborescence's graph already suffices. -/
theorem IsArborescence.eq_of_parentGraph_le (hp : IsArborescence r p) (hq : q r = r)
    (hle : parentGraph r p ≤ parentGraph r q) : p = q := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  funext v
  induction hv : d v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hvr : v = r
    · simp [hvr, hp.apply_root, hq]
    · have hlt := hd v hvr
      rcases (parentGraph_adj.mp (hle (hp.adj_parentGraph hvr))).2 with h | h
      · exact h.2.symm
      · have heq := ih (d (p v)) (by omega) (p v) rfl
        have hlt' := hd (p v) h.1
        rw [heq, h.2] at hlt'
        omega

/-- A tree has a unique arborescence converging to any chosen root and using its edges. -/
theorem _root_.SimpleGraph.IsTree.existsUnique_isArborescence {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    ∃! p : V → V, IsArborescence r p ∧ parentGraph r p = G := by
  obtain ⟨p, hp, hsub⟩ := exists_isArborescence_of_reflTransGen
    (fun v ↦ (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hG.connected v r))
  have hle : parentGraph r p ≤ G := by
    intro a b hab
    rcases (parentGraph_adj.mp hab).2 with ⟨ha, rfl⟩ | ⟨hb, hba⟩
    · exact hsub a ha
    · exact hba ▸ (hsub b hb).symm
  have heq : parentGraph r p = G :=
    ((SimpleGraph.isTree_iff_maximal_isAcyclic.mp hp.isTree_parentGraph).2.eq_of_le
      hG.isAcyclic hle)
  refine ⟨p, ⟨hp, heq⟩, fun q ⟨hq, hqG⟩ ↦ ?_⟩
  exact hq.eq_of_parentGraph_le hp.apply_root (by rw [heq, hqG])

/-- Forgetting directions bijects arborescences rooted at `r` with undirected trees on `V`. -/
noncomputable def arborescenceEquivTree (r : V) :
    {p : V → V // IsArborescence r p} ≃ {G : SimpleGraph V // G.IsTree} :=
  Equiv.ofBijective (fun p ↦ ⟨parentGraph r p.val, p.property.isTree_parentGraph⟩) <| by
    constructor
    · intro p q h
      exact Subtype.ext (p.property.eq_of_parentGraph_le q.property.apply_root
        (le_of_eq (congrArg Subtype.val h)))
    · rintro ⟨G, hG⟩
      obtain ⟨p, ⟨hp, hpG⟩, _⟩ := hG.existsUnique_isArborescence r
      exact ⟨⟨p, hp⟩, Subtype.ext hpG⟩

/-- The tree assigned to an arborescence consists of its unordered parent edges. -/
@[simp]
theorem arborescenceEquivTree_apply (r : V) (p : {p : V → V // IsArborescence r p}) :
    (arborescenceEquivTree r p).val = parentGraph r p.val := (rfl)

/-- Orienting a tree towards its root recovers precisely the original undirected graph. -/
@[simp]
theorem parentGraph_arborescenceEquivTree_symm (r : V)
    (G : {G : SimpleGraph V // G.IsTree}) :
    parentGraph r ((arborescenceEquivTree r).symm G).val = G.val :=
  congrArg Subtype.val ((arborescenceEquivTree r).apply_symm_apply G)

section Finite

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The finite form of the tree correspondence, using the edge-set representation of
spanning trees of the complete graph. -/
noncomputable def arborescenceEquivSpanningTree (r : V) :
    {p : V → V // IsArborescence r p} ≃
      {F : Finset (Sym2 V) // F ∈ (⊤ : SimpleGraph V).spanningTrees} :=
  Equiv.ofBijective (fun p ↦ ⟨(parentGraph r p.val).edgeFinset,
    p.property.isTree_parentGraph.edgeFinset_mem_spanningTrees le_top⟩) <| by
    constructor
    · intro p q h
      apply (arborescenceEquivTree r).injective
      exact Subtype.ext (SimpleGraph.edgeFinset_inj.mp (congrArg Subtype.val h))
    · rintro ⟨F, hF⟩
      obtain ⟨hsub, htree⟩ := SimpleGraph.mem_spanningTrees.mp hF
      refine ⟨(arborescenceEquivTree r).symm ⟨_, htree⟩, Subtype.ext ?_⟩
      dsimp only
      rw [parentGraph_arborescenceEquivTree_symm]
      apply Finset.coe_injective
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet_of_subset]
      exact fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hsub he)

open Classical in
/-- The spanning tree assigned to an arborescence is its set of unordered parent edges. -/
@[simp]
theorem arborescenceEquivSpanningTree_apply (r : V)
    (p : {p : V → V // IsArborescence r p}) :
    (arborescenceEquivSpanningTree r p).val = (parentGraph r p.val).edgeFinset := (rfl)

open Classical in
/-- Orienting a spanning tree towards its root recovers its edge set. -/
@[simp]
theorem edgeFinset_parentGraph_arborescenceEquivSpanningTree_symm (r : V)
    (F : {F : Finset (Sym2 V) // F ∈ (⊤ : SimpleGraph V).spanningTrees}) :
    (parentGraph r ((arborescenceEquivSpanningTree r).symm F).val).edgeFinset = F.val :=
  congrArg Subtype.val ((arborescenceEquivSpanningTree r).apply_symm_apply F)

open Classical in
/-- The product of weights on the unordered edges of an arborescence's tree equals the
product on its parent arcs. -/
theorem IsArborescence.prod_edgeFinset_parentGraph {M : Type*} [CommMonoid M]
    (hp : IsArborescence r p) (w : Sym2 V → M) :
    ∏ e ∈ (parentGraph r p).edgeFinset, w e = ∏ v ∈ Finset.univ.erase r, w s(v, p v) := by
  classical
  calc
    _ = ∏ e : (parentGraph r p).edgeSet, w e.val :=
      Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _
    _ = ∏ v : {v : V // v ≠ r}, w s(v.val, p v.val) :=
      (Fintype.prod_equiv hp.parentEdgeEquiv _ _ (by simp)).symm
    _ = _ := (Finset.prod_subtype (Finset.univ.erase r) (by simp) (fun v ↦ w s(v, p v))).symm

open Classical in
/-- Symmetric arc weights give the same product before and after forgetting directions. -/
theorem IsArborescence.prod_symmetric_parentGraph {M : Type*} [CommMonoid M]
    (hp : IsArborescence r p) (w : V → V → M) (hw : ∀ a b, w a b = w b a) :
    ∏ e ∈ (parentGraph r p).edgeFinset, Sym2.lift ⟨w, hw⟩ e =
      ∏ v ∈ Finset.univ.erase r, w v (p v) := by
  rw [hp.prod_edgeFinset_parentGraph]
  simp

end Finite

end TauCeti
