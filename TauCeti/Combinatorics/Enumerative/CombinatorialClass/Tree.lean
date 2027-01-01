/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Dissymmetry
import TauCeti.Data.Sigma.Basic

/-!
# Unlabelled trees and the dissymmetry theorem

This file defines the combinatorial classes of unlabelled trees with a distinguished vertex, with
nothing distinguished, with a distinguished edge and with a distinguished oriented edge. The objects
of size `n` are the trees on `Fin n` with the distinguished element, up to the isomorphisms of trees
that preserve it.

The **dissymmetry theorem** relates their numbers: for every `n`, the rooted and the edge-rooted
trees of size `n` together are as many as the free and the arc-rooted trees of size `n`. For a
single tree, `SimpleGraph.IsTree.dissymmetryEquiv` is a bijection between the oriented edges
together with one more element, which stands for the tree itself, and the vertices and edges. It
commutes with isomorphisms, so it passes to the isomorphism classes.

## Main definitions

* `TauCeti.CombinatorialClass.rootedTrees`: trees with a distinguished vertex, the root.
* `TauCeti.CombinatorialClass.freeTrees`: trees.
* `TauCeti.CombinatorialClass.edgeRootedTrees`: trees with a distinguished edge.
* `TauCeti.CombinatorialClass.arcRootedTrees`: trees with a distinguished oriented edge.
* `TauCeti.CombinatorialClass.mkRootedTree`, `TauCeti.CombinatorialClass.mkFreeTree`,
  `TauCeti.CombinatorialClass.mkEdgeRootedTree` and `TauCeti.CombinatorialClass.mkArcRootedTree`:
  the object given by a tree on any finite type with a distinguished vertex, with nothing
  distinguished, with a distinguished edge or with a distinguished oriented edge.

## Main results

* `TauCeti.CombinatorialClass.finiteSizes_rootedTrees` and its three analogues: each of the four
  classes has finitely many objects of each size.
* `TauCeti.CombinatorialClass.mkRootedTree_eq_iff` and its analogues for `mkFreeTree`,
  `mkEdgeRootedTree` and `mkArcRootedTree`: two trees give the same object exactly when they are
  isomorphic by a map that takes one distinguished element, if there is one, to the other.
* `TauCeti.CombinatorialClass.mk_eq_mkRootedTree_iff` and its three analogues: the same criterion
  for the class of a tree on `Fin n`, written as an element of the sigma type, and the object given
  by a tree on any finite type.
* `TauCeti.CombinatorialClass.count_rootedTrees_add_count_edgeRootedTrees`: the dissymmetry theorem.
* `TauCeti.CombinatorialClass.ogf_rootedTrees_add_ogf_edgeRootedTrees`: the dissymmetry theorem for
  the ordinary generating functions.

## References

* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, Theorem 1, (7), p. 280.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VII.26, (59), pp. 481–482.
-/

public section

open SimpleGraph

namespace TauCeti

namespace CombinatorialClass

/-! ### The four classes -/

/-- Two trees on `Fin n` with a root are related when an isomorphism takes root to root. -/
def RootedTreeRel (n : ℕ) (p q : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) : Prop :=
  ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2 = q.val.2

/-- Two trees on `Fin n` are related when they are isomorphic. -/
def FreeTreeRel (n : ℕ) (G H : {G : SimpleGraph (Fin n) // G.IsTree}) : Prop :=
  Nonempty (G.val ≃g H.val)

/-- Two trees on `Fin n` with a distinguished edge are related when an isomorphism takes one
distinguished edge to the other. -/
def EdgeRootedTreeRel (n : ℕ)
    (p q : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet}) : Prop :=
  ∃ φ : p.val.1 ≃g q.val.1, Sym2.map φ p.val.2 = q.val.2

/-- Two trees on `Fin n` with a distinguished oriented edge are related when an isomorphism takes
the source to the source and the target to the target. -/
def ArcRootedTreeRel (n : ℕ)
    (p q : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}) :
    Prop :=
  ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2.1 = q.val.2.1 ∧ φ p.val.2.2 = q.val.2.2

variable {n : ℕ}

/-- Unfolding `RootedTreeRel`. -/
theorem rootedTreeRel_iff {p q : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}} :
    RootedTreeRel n p q ↔ ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2 = q.val.2 :=
  Iff.rfl

/-- Unfolding `FreeTreeRel`. -/
theorem freeTreeRel_iff {G H : {G : SimpleGraph (Fin n) // G.IsTree}} :
    FreeTreeRel n G H ↔ Nonempty (G.val ≃g H.val) :=
  Iff.rfl

/-- Unfolding `EdgeRootedTreeRel`. -/
theorem edgeRootedTreeRel_iff
    {p q : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet}} :
    EdgeRootedTreeRel n p q ↔ ∃ φ : p.val.1 ≃g q.val.1, Sym2.map φ p.val.2 = q.val.2 :=
  Iff.rfl

/-- Unfolding `ArcRootedTreeRel`. -/
theorem arcRootedTreeRel_iff
    {p q : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}} :
    ArcRootedTreeRel n p q ↔
      ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2.1 = q.val.2.1 ∧ φ p.val.2.2 = q.val.2.2 :=
  Iff.rfl

/-- `RootedTreeRel n` is an equivalence relation. -/
theorem equivalence_rootedTreeRel (n : ℕ) : Equivalence (RootedTreeRel n) where
  refl _ := ⟨Iso.refl, rfl⟩
  symm := fun ⟨φ, h⟩ ↦ ⟨φ.symm, φ.symm_apply_eq.2 h.symm⟩
  trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ ↦ ⟨φ.trans ψ, by simp [h, h']⟩

/-- `FreeTreeRel n` is an equivalence relation. -/
theorem equivalence_freeTreeRel (n : ℕ) : Equivalence (FreeTreeRel n) where
  refl _ := ⟨Iso.refl⟩
  symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
  trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩

/-- `EdgeRootedTreeRel n` is an equivalence relation. -/
theorem equivalence_edgeRootedTreeRel (n : ℕ) : Equivalence (EdgeRootedTreeRel n) where
  refl _ := ⟨Iso.refl, congrFun Sym2.map_id _⟩
  symm := fun ⟨φ, h⟩ ↦ ⟨φ.symm, by simp [← h, Sym2.map_map]⟩
  trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ ↦ ⟨φ.trans ψ, by simp [← h', ← h, Sym2.map_map]⟩

/-- `ArcRootedTreeRel n` is an equivalence relation. -/
theorem equivalence_arcRootedTreeRel (n : ℕ) : Equivalence (ArcRootedTreeRel n) where
  refl _ := ⟨Iso.refl, rfl, rfl⟩
  symm := fun ⟨φ, h₁, h₂⟩ ↦ ⟨φ.symm, φ.symm_apply_eq.2 h₁.symm, φ.symm_apply_eq.2 h₂.symm⟩
  trans := fun ⟨φ, h₁, h₂⟩ ⟨ψ, h₁', h₂'⟩ ↦ ⟨φ.trans ψ, by simp [h₁, h₁'], by simp [h₂, h₂']⟩

/-- The class of **rooted trees**: trees on `Fin n` with a distinguished vertex, up to isomorphisms
that preserve it. -/
@[expose] def rootedTrees : CombinatorialClass :=
  sigma fun n ↦ Quot (RootedTreeRel n)

/-- The class of **free trees**: trees on `Fin n` up to isomorphism. -/
@[expose] def freeTrees : CombinatorialClass :=
  sigma fun n ↦ Quot (FreeTreeRel n)

/-- The class of **edge-rooted trees**: trees on `Fin n` with a distinguished edge, up to
isomorphisms that preserve it. -/
@[expose] def edgeRootedTrees : CombinatorialClass :=
  sigma fun n ↦ Quot (EdgeRootedTreeRel n)

/-- The class of **arc-rooted trees**: trees on `Fin n` with a distinguished oriented edge, up to
isomorphisms that preserve the edge and its orientation. -/
@[expose] def arcRootedTrees : CombinatorialClass :=
  sigma fun n ↦ Quot (ArcRootedTreeRel n)

/-! ### Sizes, counts and finiteness -/

/-- The size of a rooted tree is its number of vertices. -/
@[simp]
theorem size_rootedTrees (t : Σ n : ℕ, Quot (RootedTreeRel n)) : rootedTrees.size t = t.1 :=
  rfl

/-- The size of a free tree is its number of vertices. -/
@[simp]
theorem size_freeTrees (t : Σ n : ℕ, Quot (FreeTreeRel n)) : freeTrees.size t = t.1 :=
  rfl

/-- The size of an edge-rooted tree is its number of vertices. -/
@[simp]
theorem size_edgeRootedTrees (t : Σ n : ℕ, Quot (EdgeRootedTreeRel n)) :
    edgeRootedTrees.size t = t.1 :=
  rfl

/-- The size of an arc-rooted tree is its number of vertices. -/
@[simp]
theorem size_arcRootedTrees (t : Σ n : ℕ, Quot (ArcRootedTreeRel n)) :
    arcRootedTrees.size t = t.1 :=
  rfl

/-- The number of rooted trees of size `n` is the number of isomorphism classes of trees on `Fin n`
with a root. -/
theorem count_rootedTrees (n : ℕ) : rootedTrees.count n = Nat.card (Quot (RootedTreeRel n)) :=
  count_sigma _ n

/-- The number of free trees of size `n` is the number of isomorphism classes of trees on
`Fin n`. -/
theorem count_freeTrees (n : ℕ) : freeTrees.count n = Nat.card (Quot (FreeTreeRel n)) :=
  count_sigma _ n

/-- The number of edge-rooted trees of size `n` is the number of isomorphism classes of trees on
`Fin n` with a distinguished edge. -/
theorem count_edgeRootedTrees (n : ℕ) :
    edgeRootedTrees.count n = Nat.card (Quot (EdgeRootedTreeRel n)) :=
  count_sigma _ n

/-- The number of arc-rooted trees of size `n` is the number of isomorphism classes of trees on
`Fin n` with a distinguished oriented edge. -/
theorem count_arcRootedTrees (n : ℕ) :
    arcRootedTrees.count n = Nat.card (Quot (ArcRootedTreeRel n)) :=
  count_sigma _ n

/-- There are finitely many rooted trees of each size. -/
theorem finiteSizes_rootedTrees : rootedTrees.FiniteSizes :=
  finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many free trees of each size. -/
theorem finiteSizes_freeTrees : freeTrees.FiniteSizes :=
  finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many edge-rooted trees of each size. -/
theorem finiteSizes_edgeRootedTrees : edgeRootedTrees.FiniteSizes :=
  finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many arc-rooted trees of each size. -/
theorem finiteSizes_arcRootedTrees : arcRootedTrees.FiniteSizes :=
  finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- No rooted tree has size `0`. -/
@[simp]
theorem count_rootedTrees_zero : rootedTrees.count 0 = 0 := by
  have : IsEmpty (Quot (RootedTreeRel 0)) := ⟨Quot.ind fun p ↦ p.val.2.elim0⟩
  rw [count_rootedTrees, Nat.card_of_isEmpty]

/-- No free tree has size `0`: a tree has a vertex. -/
@[simp]
theorem count_freeTrees_zero : freeTrees.count 0 = 0 := by
  have : IsEmpty (Quot (FreeTreeRel 0)) :=
    ⟨Quot.ind fun G ↦ G.property.connected.nonempty.elim fun v ↦ v.elim0⟩
  rw [count_freeTrees, Nat.card_of_isEmpty]

/-- No edge-rooted tree has size `0`. -/
@[simp]
theorem count_edgeRootedTrees_zero : edgeRootedTrees.count 0 = 0 := by
  have : IsEmpty (Quot (EdgeRootedTreeRel 0)) :=
    ⟨Quot.ind fun p ↦ p.property.1.connected.nonempty.elim fun v ↦ v.elim0⟩
  rw [count_edgeRootedTrees, Nat.card_of_isEmpty]

/-- No arc-rooted tree has size `0`. -/
@[simp]
theorem count_arcRootedTrees_zero : arcRootedTrees.count 0 = 0 := by
  have : IsEmpty (Quot (ArcRootedTreeRel 0)) := ⟨Quot.ind fun p ↦ p.val.2.1.elim0⟩
  rw [count_arcRootedTrees, Nat.card_of_isEmpty]

/-! ### The class of a tree on a finite type -/

section OfTree

variable {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The rooted tree given by a tree `G` on any finite type and a vertex `v` as its root: the
isomorphism class of a copy of `G` on `Fin n`, for `n` the number of vertices. -/
noncomputable def mkRootedTree (G : SimpleGraph V) (hG : G.IsTree) (v : V) :
    rootedTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _ ⟨(G.map (Finite.equivFin V), Finite.equivFin V v),
    (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG⟩⟩

/-- The size of `mkRootedTree G hG v` is the number of vertices of `G`. -/
@[simp]
theorem size_mkRootedTree (hG : G.IsTree) (v : V) :
    rootedTrees.size (mkRootedTree G hG v) = Nat.card V :=
  (rfl)

/-- The isomorphism class of a tree `K` on `Fin n` with root `k` is the rooted tree given by `G` and
`v` exactly when an isomorphism takes `k` to `v`. -/
theorem mk_eq_mkRootedTree_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    (k : Fin n) (hG : G.IsTree) (v : V) :
    (⟨n, Quot.mk _ ⟨(K, k), hK⟩⟩ : rootedTrees.Carrier) = mkRootedTree G hG v ↔
      ∃ φ : K ≃g G, φ k = v := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkRootedTree`, and
  -- `RootedTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_rootedTreeRel).trans ⟨?_, fun ⟨φ, h⟩ ↦ ?_⟩
  · rintro ⟨rfl, φ, h⟩
    exact ⟨φ.trans e.symm, by simp [e, h]⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, φ.trans e, by simp [e, h]⟩

/-- Every rooted tree is given by a tree on some `Fin n` and a vertex. -/
theorem exists_mkRootedTree_eq (t : rootedTrees.Carrier) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree) (v : Fin n), mkRootedTree G hG v = t := by
  obtain ⟨n, ⟨⟨⟨G, v⟩, hG⟩⟩⟩ := t
  exact ⟨n, G, hG, v, ((mk_eq_mkRootedTree_iff hG v hG v).2 ⟨Iso.refl, rfl⟩).symm⟩

/-- Two trees with a root give the same rooted tree exactly when an isomorphism takes root to
root. -/
theorem mkRootedTree_eq_iff {hG : G.IsTree} {hH : H.IsTree} {v : V} {w : W} :
    mkRootedTree G hG v = mkRootedTree H hH w ↔ ∃ φ : G ≃g H, φ v = w := by
  let e := Iso.map (Finite.equivFin V) G
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkRootedTree`
  exact (mk_eq_mkRootedTree_iff _ _ hH w).trans
    ((RelIso.relIsoCongr e.symm (.refl _)).exists_congr fun φ ↦ by simp [e])

/-- The free tree given by a tree `G` on any finite type: the isomorphism class of a copy of `G` on
`Fin n`, for `n` the number of vertices. -/
noncomputable def mkFreeTree (G : SimpleGraph V) (hG : G.IsTree) : freeTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _ ⟨G.map (Finite.equivFin V),
    (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG⟩⟩

/-- The size of `mkFreeTree G hG` is the number of vertices of `G`. -/
@[simp]
theorem size_mkFreeTree (hG : G.IsTree) : freeTrees.size (mkFreeTree G hG) = Nat.card V :=
  (rfl)

/-- The isomorphism class of a tree `K` on `Fin n` is the free tree given by `G` exactly when `K`
and `G` are isomorphic. -/
theorem mk_eq_mkFreeTree_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree) (hG : G.IsTree) :
    (⟨n, Quot.mk _ ⟨K, hK⟩⟩ : freeTrees.Carrier) = mkFreeTree G hG ↔ Nonempty (K ≃g G) := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkFreeTree`, and
  -- `FreeTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_freeTreeRel).trans ⟨?_, fun ⟨φ⟩ ↦ ?_⟩
  · rintro ⟨rfl, ⟨φ⟩⟩
    exact ⟨φ.trans e.symm⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, ⟨φ.trans e⟩⟩

/-- Every free tree is given by a tree on some `Fin n`. -/
theorem exists_mkFreeTree_eq (t : freeTrees.Carrier) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree), mkFreeTree G hG = t := by
  obtain ⟨n, ⟨⟨G, hG⟩⟩⟩ := t
  exact ⟨n, G, hG, ((mk_eq_mkFreeTree_iff hG hG).2 ⟨Iso.refl⟩).symm⟩

/-- Two trees give the same free tree exactly when they are isomorphic. -/
theorem mkFreeTree_eq_iff {hG : G.IsTree} {hH : H.IsTree} :
    mkFreeTree G hG = mkFreeTree H hH ↔ Nonempty (G ≃g H) :=
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkFreeTree`
  (mk_eq_mkFreeTree_iff _ hH).trans
    (RelIso.relIsoCongr (Iso.map (Finite.equivFin V) G).symm (.refl _)).nonempty_congr

/-- The edge-rooted tree given by a tree `G` on any finite type and an edge `x` of `G`: the
isomorphism class of a copy of `G` on `Fin n`, for `n` the number of vertices. -/
noncomputable def mkEdgeRootedTree (G : SimpleGraph V) (hG : G.IsTree) (x : Sym2 V)
    (hx : x ∈ G.edgeSet) : edgeRootedTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _ ⟨(G.map (Finite.equivFin V), x.map (Finite.equivFin V)),
    (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG,
    (Iso.map (Finite.equivFin V) G).map_mem_edgeSet_iff.2 hx⟩⟩

/-- The size of `mkEdgeRootedTree G hG x hx` is the number of vertices of `G`. -/
@[simp]
theorem size_mkEdgeRootedTree (hG : G.IsTree) {x : Sym2 V} (hx : x ∈ G.edgeSet) :
    edgeRootedTrees.size (mkEdgeRootedTree G hG x hx) = Nat.card V :=
  (rfl)

/-- The isomorphism class of a tree `K` on `Fin n` with distinguished edge `k` is the edge-rooted
tree given by `G` and `x` exactly when an isomorphism takes `k` to `x`. -/
theorem mk_eq_mkEdgeRootedTree_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    {k : Sym2 (Fin n)} (hk : k ∈ K.edgeSet) (hG : G.IsTree) {x : Sym2 V} (hx : x ∈ G.edgeSet) :
    (⟨n, Quot.mk _ ⟨(K, k), hK, hk⟩⟩ : edgeRootedTrees.Carrier) = mkEdgeRootedTree G hG x hx ↔
      ∃ φ : K ≃g G, k.map φ = x := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkEdgeRootedTree`, and
  -- `EdgeRootedTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_edgeRootedTreeRel).trans ⟨?_, fun ⟨φ, h⟩ ↦ ?_⟩
  · rintro ⟨rfl, φ, h⟩
    exact ⟨φ.trans e.symm, by
      simpa [e, Sym2.map_map, Function.comp_def] using congrArg (Sym2.map e.symm) h⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, φ.trans e, by simp [e, ← h, Sym2.map_map, Function.comp_def]⟩

/-- Every edge-rooted tree is given by a tree on some `Fin n` and an edge. -/
theorem exists_mkEdgeRootedTree_eq (t : edgeRootedTrees.Carrier) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree) (x : Sym2 (Fin n)) (hx : x ∈ G.edgeSet),
      mkEdgeRootedTree G hG x hx = t := by
  obtain ⟨n, ⟨⟨⟨G, x⟩, hG, hx⟩⟩⟩ := t
  exact ⟨n, G, hG, x, hx,
    ((mk_eq_mkEdgeRootedTree_iff hG hx hG hx).2 ⟨Iso.refl, congrFun Sym2.map_id _⟩).symm⟩

/-- Two trees with a distinguished edge give the same edge-rooted tree exactly when an isomorphism
takes one edge to the other. -/
theorem mkEdgeRootedTree_eq_iff {hG : G.IsTree} {hH : H.IsTree} {x : Sym2 V} {y : Sym2 W}
    {hx : x ∈ G.edgeSet} {hy : y ∈ H.edgeSet} :
    mkEdgeRootedTree G hG x hx = mkEdgeRootedTree H hH y hy ↔ ∃ φ : G ≃g H, x.map φ = y := by
  let e := Iso.map (Finite.equivFin V) G
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkEdgeRootedTree`
  exact (mk_eq_mkEdgeRootedTree_iff (e.isTree_iff.1 hG) (e.map_mem_edgeSet_iff.2 hx) hH hy).trans
    ((RelIso.relIsoCongr e.symm (.refl _)).exists_congr fun φ ↦ by
      simp [e, Sym2.map_map, Function.comp_def])

/-- The arc-rooted tree given by a tree `G` on any finite type and an edge of `G`, oriented from `a`
to `b`: the isomorphism class of a copy of `G` on `Fin n`, for `n` the number of vertices. -/
noncomputable def mkArcRootedTree (G : SimpleGraph V) (hG : G.IsTree) (a b : V)
    (hab : G.Adj a b) : arcRootedTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _
    ⟨(G.map (Finite.equivFin V), Finite.equivFin V a, Finite.equivFin V b),
      (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG,
      (Iso.map (Finite.equivFin V) G).map_adj_iff.2 hab⟩⟩

/-- The size of `mkArcRootedTree G hG a b hab` is the number of vertices of `G`. -/
@[simp]
theorem size_mkArcRootedTree (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    arcRootedTrees.size (mkArcRootedTree G hG a b hab) = Nat.card V :=
  (rfl)

/-- The isomorphism class of a tree `K` on `Fin n` with an edge oriented from `k` to `l` is the
arc-rooted tree given by `G` and its edge from `a` to `b` exactly when an isomorphism takes `k` to
`a` and `l` to `b`. -/
theorem mk_eq_mkArcRootedTree_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    {k l : Fin n} (hkl : K.Adj k l) (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    (⟨n, Quot.mk _ ⟨(K, k, l), hK, hkl⟩⟩ : arcRootedTrees.Carrier) =
      mkArcRootedTree G hG a b hab ↔ ∃ φ : K ≃g G, φ k = a ∧ φ l = b := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkArcRootedTree`, and
  -- `ArcRootedTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_arcRootedTreeRel).trans ⟨?_, fun ⟨φ, h, h'⟩ ↦ ?_⟩
  · rintro ⟨rfl, φ, h, h'⟩
    exact ⟨φ.trans e.symm, by simp [e, h], by simp [e, h']⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, φ.trans e, by simp [e, h], by simp [e, h']⟩

/-- Every arc-rooted tree is given by a tree on some `Fin n` and an oriented edge. -/
theorem exists_mkArcRootedTree_eq (t : arcRootedTrees.Carrier) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree) (a b : Fin n) (hab : G.Adj a b),
      mkArcRootedTree G hG a b hab = t := by
  obtain ⟨n, ⟨⟨⟨G, a, b⟩, hG, hab⟩⟩⟩ := t
  exact ⟨n, G, hG, a, b, hab,
    ((mk_eq_mkArcRootedTree_iff hG hab hG hab).2 ⟨Iso.refl, rfl, rfl⟩).symm⟩

/-- Two trees with a distinguished oriented edge give the same arc-rooted tree exactly when an
isomorphism takes source to source and target to target. -/
theorem mkArcRootedTree_eq_iff {hG : G.IsTree} {hH : H.IsTree} {a b : V} {c d : W}
    {hab : G.Adj a b} {hcd : H.Adj c d} :
    mkArcRootedTree G hG a b hab = mkArcRootedTree H hH c d hcd ↔
      ∃ φ : G ≃g H, φ a = c ∧ φ b = d := by
  let e := Iso.map (Finite.equivFin V) G
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `mkArcRootedTree`
  exact (mk_eq_mkArcRootedTree_iff (e.isTree_iff.1 hG) (e.map_adj_iff.2 hab) hH hcd).trans
    ((RelIso.relIsoCongr e.symm (.refl _)).exists_congr fun φ ↦ by simp [e])

/-- Two trees with distinguished edges `ab` and `cd` give the same edge-rooted tree exactly when the
arc-rooted tree with the edge oriented from `a` to `b` is that with the edge oriented from `c` to
`d` or that with the edge oriented from `d` to `c`. -/
theorem mkEdgeRootedTree_eq_iff_mkArcRootedTree_eq {hG : G.IsTree} {hH : H.IsTree} {a b : V}
    {c d : W} (hab : G.Adj a b) (hcd : H.Adj c d) :
    mkEdgeRootedTree G hG s(a, b) (G.mem_edgeSet.2 hab) =
        mkEdgeRootedTree H hH s(c, d) (H.mem_edgeSet.2 hcd) ↔
      mkArcRootedTree G hG a b hab = mkArcRootedTree H hH c d hcd ∨
        mkArcRootedTree G hG a b hab = mkArcRootedTree H hH d c hcd.symm := by
  simp only [mkEdgeRootedTree_eq_iff, mkArcRootedTree_eq_iff, Sym2.map_mk, Sym2.eq_iff, exists_or]

end OfTree

/-! ### The dissymmetry theorem -/

/-- The free or arc-rooted tree given by a tree on `Fin n` and either nothing or an oriented
edge. -/
private def freeOrArcRooted (n : ℕ) :
    (Σ T : {G : SimpleGraph (Fin n) // G.IsTree}, Option T.val.Dart) →
      Quot (FreeTreeRel n) ⊕ Quot (ArcRootedTreeRel n)
  | ⟨T, none⟩ => .inl (Quot.mk _ T)
  | ⟨T, some d⟩ => .inr (Quot.mk _ ⟨(T.val, d.toProd), T.property, d.adj⟩)

/-- The rooted or edge-rooted tree given by a tree on `Fin n` and either a vertex or an edge. -/
private def rootedOrEdgeRooted (n : ℕ) :
    (Σ T : {G : SimpleGraph (Fin n) // G.IsTree}, Fin n ⊕ T.val.edgeSet) →
      Quot (RootedTreeRel n) ⊕ Quot (EdgeRootedTreeRel n)
  | ⟨T, .inl v⟩ => .inl (Quot.mk _ ⟨(T.val, v), T.property⟩)
  | ⟨T, .inr e⟩ => .inr (Quot.mk _ ⟨(T.val, e), T.property, e.property⟩)

private theorem freeOrArcRooted_surjective (n : ℕ) : Function.Surjective (freeOrArcRooted n) := by
  rintro (⟨⟨T⟩⟩ | ⟨⟨⟨⟨G, a⟩, hG, ha⟩⟩⟩)
  · exact ⟨⟨T, none⟩, rfl⟩
  · exact ⟨⟨⟨G, hG⟩, some ⟨a, ha⟩⟩, rfl⟩

private theorem rootedOrEdgeRooted_surjective (n : ℕ) :
    Function.Surjective (rootedOrEdgeRooted n) := by
  rintro (⟨⟨⟨⟨G, v⟩, hG⟩⟩⟩ | ⟨⟨⟨⟨G, e⟩, hG, he⟩⟩⟩)
  · exact ⟨⟨⟨G, hG⟩, .inl v⟩, rfl⟩
  · exact ⟨⟨⟨G, hG⟩, .inr ⟨e, he⟩⟩, rfl⟩

private theorem freeOrArcRooted_eq_iff {T T' : {G : SimpleGraph (Fin n) // G.IsTree}}
    {o : Option T.val.Dart} {o' : Option T'.val.Dart} :
    freeOrArcRooted n ⟨T, o⟩ = freeOrArcRooted n ⟨T', o'⟩ ↔
      ∃ φ : T.val ≃g T'.val, o.map φ.toHom.mapDart = o' := by
  rcases o with _ | d <;> rcases o' with _ | d'
  · simp [freeOrArcRooted, (equivalence_freeTreeRel n).quot_mk_eq_iff, freeTreeRel_iff]
  · simp [freeOrArcRooted]
  · simp [freeOrArcRooted]
  · simp [freeOrArcRooted, (equivalence_arcRootedTreeRel n).quot_mk_eq_iff, arcRootedTreeRel_iff,
      SimpleGraph.Dart.ext_iff, Prod.ext_iff]

private theorem rootedOrEdgeRooted_eq_iff {T T' : {G : SimpleGraph (Fin n) // G.IsTree}}
    {x : Fin n ⊕ T.val.edgeSet} {x' : Fin n ⊕ T'.val.edgeSet} :
    rootedOrEdgeRooted n ⟨T, x⟩ = rootedOrEdgeRooted n ⟨T', x'⟩ ↔
      ∃ φ : T.val ≃g T'.val, Sum.map φ φ.mapEdgeSet x = x' := by
  rcases x with v | e <;> rcases x' with v' | e'
  · simp [rootedOrEdgeRooted, (equivalence_rootedTreeRel n).quot_mk_eq_iff, rootedTreeRel_iff]
  · simp [rootedOrEdgeRooted]
  · simp [rootedOrEdgeRooted]
  · simp [rootedOrEdgeRooted, (equivalence_edgeRootedTreeRel n).quot_mk_eq_iff,
      edgeRootedTreeRel_iff, Subtype.ext_iff]

/-- The dissymmetry bijection on isomorphism classes. -/
private noncomputable def dissymmetryQuotEquiv (n : ℕ) :
    Quot (FreeTreeRel n) ⊕ Quot (ArcRootedTreeRel n) ≃
      Quot (RootedTreeRel n) ⊕ Quot (EdgeRootedTreeRel n) :=
  let e := Equiv.sigmaCongrRight fun T : {G : SimpleGraph (Fin n) // G.IsTree} ↦
    T.property.dissymmetryEquiv
  have hker : Setoid.ker (freeOrArcRooted n) = Setoid.ker (rootedOrEdgeRooted n ∘ e) := by
    ext ⟨T, o⟩ ⟨T', o'⟩
    simp only [Setoid.ker_def, Function.comp_apply, e, Equiv.sigmaCongrRight_apply,
      freeOrArcRooted_eq_iff, rootedOrEdgeRooted_eq_iff,
      T.property.map_dissymmetryEquiv T'.property,
      EmbeddingLike.apply_eq_iff_eq]
  (Setoid.quotientKerEquivOfSurjective _ (freeOrArcRooted_surjective n)).symm.trans <|
    (Quotient.congrRight fun _ _ ↦ by rw [hker]).trans <|
      Setoid.quotientKerEquivOfSurjective _ ((rootedOrEdgeRooted_surjective n).comp e.surjective)

/-- The **dissymmetry theorem** for trees: the rooted and the edge-rooted trees of size `n` together
are as many as the free and the arc-rooted trees of size `n`. -/
theorem count_rootedTrees_add_count_edgeRootedTrees (n : ℕ) :
    rootedTrees.count n + edgeRootedTrees.count n = freeTrees.count n + arcRootedTrees.count n := by
  rw [count_rootedTrees, count_edgeRootedTrees, count_freeTrees, count_arcRootedTrees,
    ← Nat.card_sum, ← Nat.card_sum, Nat.card_congr (dissymmetryQuotEquiv n)]

/-- The **dissymmetry theorem** for the ordinary generating functions of the four classes of trees,
over any semiring. -/
theorem ogf_rootedTrees_add_ogf_edgeRootedTrees (R : Type*) [Semiring R] :
    rootedTrees.ogf R + edgeRootedTrees.ogf R = freeTrees.ogf R + arcRootedTrees.ogf R := by
  ext n
  simpa using congrArg (Nat.cast (R := R)) (count_rootedTrees_add_count_edgeRootedTrees n)

end CombinatorialClass

end TauCeti
