/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import Mathlib.Logic.Equiv.Option

/-!
# Components left by deleting a vertex

The vertices of a graph split into a chosen vertex and the vertices of the components left
after deleting it. In a tree, there is one such component for each neighbour of the vertex.
When every vertex of the complement has degree at most two there, the resulting components are
paths.  This is the graph-theoretic extraction step behind the `D` and `E` branches of the
finite-type Dynkin-diagram classification.

## Main results

* `SimpleGraph.deleteVertexEquiv`: the vertex equivalence for deleting a vertex from any graph.
* `TauCeti.IsTree.neighborSetEquivConnectedComponentCompl`: the neighbours of a vertex index the
  connected components left after deleting that vertex from a tree.
* `TauCeti.IsTree.exists_equiv_pathGraph_components`: deleting a vertex of degree `n` from a finite
  tree leaves `n` components, each a path when the complement has degree at most two.

## References

See J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Section 11.4, for
the corresponding extraction in the classification of Dynkin diagrams.
-/

public section

namespace SimpleGraph

variable {U : Type*}

/-- The vertices of a graph consist of a vertex x together with the vertices of the connected
components left after deleting x. -/
noncomputable def deleteVertexEquiv (H : SimpleGraph U) (x : U) :
    Option (Σ c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent, c) ≃ U :=
  letI := Classical.decEq U
  (Equiv.optionCongr (H.induce ({x}ᶜ : Set U)).verticesEquivSigmaConnectedComponent.symm).trans
    (Equiv.optionSubtypeNe x)

/-- The vertex equivalence sends none to the deleted vertex. -/
@[simp]
theorem deleteVertexEquiv_none (H : SimpleGraph U) (x : U) :
    deleteVertexEquiv H x none = x := by
  classical
  unfold deleteVertexEquiv
  exact Equiv.optionSubtypeNe_none x

/-- The vertex equivalence sends a vertex of a remaining component to itself. -/
@[simp]
theorem deleteVertexEquiv_some (H : SimpleGraph U) (x : U)
    (c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent) (v : c) :
    deleteVertexEquiv H x (some ⟨c, v⟩) = v.val.val := by
  classical
  unfold deleteVertexEquiv
  refine (Equiv.optionSubtypeNe_some x
    ((H.induce ({x}ᶜ : Set U)).verticesEquivSigmaConnectedComponent.symm ⟨c, v⟩)).trans ?_
  simp only [verticesEquivSigmaConnectedComponent_symm_apply]
  exact congrArg Subtype.val
    (Equiv.sigmaFiberEquiv_apply (H.induce ({x}ᶜ : Set U)).connectedComponentMk
      ⟨c, ⟨v.val, (ConnectedComponent.mem_supp_iff c v.val).1 v.property⟩⟩)

end SimpleGraph

namespace TauCeti

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Distinct neighbours of `c` lie in distinct components of `G ∖ {c}`, whenever `G` is acyclic.

Only acyclicity is used; connectedness plays no part. -/
private theorem connectedComponentMk_neighborSet_injective (hG : G.IsAcyclic) (c : V) :
    Function.Injective fun x : ↥(G.neighborSet c) =>
      (G.induce ({c}ᶜ : Set V)).connectedComponentMk
        ⟨(x : V), Set.mem_compl_singleton_iff.mpr (G.ne_of_adj x.property).symm⟩ := by
  classical
  -- A path outside `c` between two different neighbours, together with the two edges through
  -- `c`, would give two paths between the same endpoints.
  intro x y hxy
  let H : SimpleGraph ↥({c}ᶜ : Set V) := G.induce ({c}ᶜ : Set V)
  let toCompl : ↥(G.neighborSet c) -> ↥({c}ᶜ : Set V) := fun x =>
    ⟨x, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj x.property).symm⟩
  have hreach : H.Reachable (toCompl x) (toCompl y) := ConnectedComponent.exact hxy
  let q : H.Path (toCompl x) (toCompl y) := hreach.some.toPath
  let qG : G.Path x y := q.map (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom
    (Embedding.induce (G := G) ({c}ᶜ : Set V)).injective
  have hcq : c ∉ qG.val.support := by
    intro hc
    -- Unfold the mapped path while retaining its coerced endpoints, so the walk-level
    -- `support_map` lemma applies.
    change c ∈ (q.val.map (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom).support at hc
    rw [Walk.support_map] at hc
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hc
    exact z.property (by simpa using hz)
  have hxadj : G.Adj c x := x.property
  have hyadj : G.Adj c y := y.property
  have hxc : (x : V) ≠ c := (G.ne_of_adj hxadj).symm
  by_contra hne
  have hxyv : (x : V) ≠ y := fun h => hne (Subtype.ext h)
  have hyc : c ≠ (y : V) := G.ne_of_adj hyadj
  let r : G.Walk x y := .cons hxadj.symm (.cons hyadj .nil)
  have hr : r.IsPath := by
    apply Walk.IsPath.mk'
    simp [r, hxc, hxyv, hyc]
  have heq := hG.subsingleton_path x y |>.elim qG ⟨r, hr⟩
  have hsupp := congrArg (fun p : G.Path x y => p.val.support) heq
  exact hcq (by rw [hsupp]; simp [r])

/-- Every component of `G ∖ {c}` contains a neighbour of `c`, whenever `G` is preconnected.

Only preconnectedness is used; acyclicity plays no part. -/
private theorem connectedComponentMk_neighborSet_surjective (hG : G.Preconnected) (c : V) :
    Function.Surjective fun x : ↥(G.neighborSet c) =>
      (G.induce ({c}ᶜ : Set V)).connectedComponentMk
        ⟨(x : V), Set.mem_compl_singleton_iff.mpr (G.ne_of_adj x.property).symm⟩ := by
  classical
  intro C
  obtain ⟨⟨a, z⟩, haC, hzc, haz⟩ :=
    ComponentCompl.exists_adj_boundary_pair (G := G) (K := {c})
      hG (Set.singleton_nonempty c) C
  have hzc' : z = c := Set.mem_singleton_iff.mp hzc
  subst z
  refine ⟨⟨a, haz.symm⟩, ?_⟩
  rw [← haC.choose_spec]

/-- **The components of a tree with one vertex deleted are indexed by its neighbours.**

The forward map sends a neighbour of `c` to the component of the graph induced on `{c}ᶜ` that
contains it; the inverse sends a component to the unique neighbour of `c` that it contains. -/
noncomputable def IsTree.neighborSetEquivConnectedComponentCompl (hG : G.IsTree) (c : V) :
    ↥(G.neighborSet c) ≃ (G.induce ({c}ᶜ : Set V)).ConnectedComponent :=
  Equiv.ofBijective _
    ⟨connectedComponentMk_neighborSet_injective hG.isAcyclic c,
      connectedComponentMk_neighborSet_surjective hG.connected.preconnected c⟩

/-- The equivalence sends a neighbour to the connected component containing that neighbour. -/
@[simp] theorem IsTree.neighborSetEquivConnectedComponentCompl_apply (hG : G.IsTree) (c : V)
    (x : ↥(G.neighborSet c)) :
    TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hG c x =
      (G.induce ({c}ᶜ : Set V)).connectedComponentMk
        ⟨x, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj x.property).symm⟩ := by
  rfl

/-- After deleting a vertex `r` of a tree, each remaining connected component contains a unique
neighbour of `r`. This is that neighbour, obtained as the inverse image of the component. -/
noncomputable def _root_.SimpleGraph.IsTree.cutRoot (hG : G.IsTree) (r : V)
    (c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent) : c :=
  let E := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hG r
  ⟨⟨(E.symm c).val, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj (E.symm c).property).symm⟩,
    by
    apply (ConnectedComponent.mem_supp_iff c _).2
    exact (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hG r _).symm.trans
      (E.apply_symm_apply c)⟩

/-- The root of each component left after deleting a vertex is adjacent to the deleted vertex. -/
@[simp]
theorem _root_.SimpleGraph.IsTree.cutRoot_adj (hG : G.IsTree) (r : V)
    (c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent) :
    G.Adj r (SimpleGraph.IsTree.cutRoot hG r c).val.val :=
  ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hG r).symm c).property

/-- The only neighbour of a deleted vertex of a tree in a remaining component is the root of that
component. -/
theorem _root_.SimpleGraph.IsTree.cutRoot_unique (hG : G.IsTree) (r : V)
    (c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent) (v : c) (hv : G.Adj r v.val.val) :
    v = SimpleGraph.IsTree.cutRoot hG r c := by
  let E := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hG r
  let a : G.neighborSet r := ⟨v.val.val, hv⟩
  have ha : a = E.symm c := by
    rw [E.eq_symm_apply]
    dsimp only [E]
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    exact (ConnectedComponent.mem_supp_iff c _).1 v.property
  exact Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet r ↦ x.val) ha))


/-- **Deleting a vertex of degree `n` from a finite tree leaves `n` components, and they are paths
as soon as the complement has degree at most two.**

The equivalence `e` records which component begins at each neighbour of `c`.  The second conclusion
is deliberately componentwise: each component carries its own natural path length, which is the arm
length used in the subsequent reindexing onto a star. -/
theorem IsTree.exists_equiv_pathGraph_components [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsTree) (c : V) {n : ℕ} (hc : G.degree c = n)
    (hdeg : ∀ v, (G.induce ({c}ᶜ : Set V)).degree v ≤ 2) :
    ∃ e : Fin n ≃ (G.induce ({c}ᶜ : Set V)).ConnectedComponent,
      ∀ i, Nonempty ((e i).toSimpleGraph ≃g
        pathGraph (Nat.card ↥(ConnectedComponent.supp (e i)))) := by
  let H : SimpleGraph ↥({c}ᶜ : Set V) := G.induce ({c}ᶜ : Set V)
  have hcard : Fintype.card ↥(G.neighborSet c) = n := by
    rw [card_neighborSet_eq_degree, hc]
  let e := (Fintype.equivFinOfCardEq hcard).symm.trans
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hG c)
  refine ⟨e, fun i => ?_⟩
  let _ : Fintype ↥(ConnectedComponent.supp (e i)) := Fintype.ofFinite _
  let _ : DecidableRel (e i).toSimpleGraph.Adj := Classical.decRel _
  have hH : H.IsAcyclic := hG.isAcyclic.comap
    (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom
    (Embedding.induce (G := G) ({c}ᶜ : Set V)).injective
  have hdegree (v : ↥(ConnectedComponent.supp (e i))) : (e i).toSimpleGraph.degree v ≤ 2 :=
    le_trans (((e i).toSimpleGraph_hom.toCopy Subtype.val_injective).degree_le v) (hdeg v.val)
  rw [Nat.card_eq_fintype_card]
  exact (hH.isTree_connectedComponent (e i)).nonempty_iso_pathGraph_of_degree_le_two hdegree

end TauCeti
