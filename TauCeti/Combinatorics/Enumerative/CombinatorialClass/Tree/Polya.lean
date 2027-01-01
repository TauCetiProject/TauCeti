/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Multiset
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
public import TauCeti.Combinatorics.SimpleGraph.Acyclic.CommonRoot
import TauCeti.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Basic
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Pólya's equation for unlabelled rooted trees

Deleting the root of a rooted tree leaves a forest whose components are rooted at the neighbours
of the deleted root. Up to isomorphism, this gives a bijection between rooted trees with `n + 1`
vertices and multisets of rooted trees with total size `n`. The ordinary generating functions
therefore satisfy `T = X · MSET(T)` and Pólya's equation in exponential form. The product form
`T = X ∏ₙ (1 - Xⁿ)^(-Tₙ)` follows from `T = X · MSET(T)` and `hasProd_ogf_mset`; it is not
restated here.

## Main definitions

* `TauCeti.CombinatorialClass.rootedTreeChildren`: the multiset of subtrees below the root.
* `TauCeti.CombinatorialClass.msetRootedTreesEquivRootedTrees`: the equivalence that attaches a
  new common root to a multiset of rooted trees.

## Main results

* `TauCeti.CombinatorialClass.rootedTreeChildren_mk`: the subtrees below the root of a concrete
  finite rooted tree.
* `TauCeti.CombinatorialClass.rootedTreeChildren_bijective`: deleting the root gives a bijection.
* `TauCeti.CombinatorialClass.ogf_rootedTrees_eq_X_mul`: over any semiring, the generating
  function is the generating function of multisets of rooted trees multiplied by the new root.
* `TauCeti.CombinatorialClass.ogf_rootedTrees`: Pólya's equation in exponential form over a
  commutative `ℚ`-algebra.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  (73), p. 71.
* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, (3b), p. 278.
-/

public section

open SimpleGraph

namespace TauCeti.CombinatorialClass
/-! ### Deleting the root -/

-- The classes of the components left after deleting the root of a finite rooted tree, each
-- rooted at the neighbour of the deleted root that it contains.
private noncomputable def childrenMk {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : Multiset rootedTrees.Carrier :=
  letI := Fintype.ofFinite (G.induce ({r}ᶜ : Set V)).ConnectedComponent
  Finset.univ.val.map fun c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent ↦
    rootedTrees.mk c.toSimpleGraph (hG.cutRoot r c)
      ((hG.isAcyclic.induce _).isTree_connectedComponent c)

private theorem childrenMk_attachRoot {U : Type*} [Finite U] {H : SimpleGraph U} {x : U}
    (hH : H.IsTree) {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)} {r : ∀ i, V i} (hG : ∀ i, (G i).IsTree)
    (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    childrenMk H x hH = Finset.univ.val.map (fun i ↦ rootedTrees.mk (G i) (r i) (hG i)) := by
  let := Fintype.ofFinite (H.induce ({x}ᶜ : Set U)).ConnectedComponent
  obtain ⟨E, hE⟩ :=
    exists_equiv_components_of_attachRoot_iso hH (fun i ↦ (hG i).connected.preconnected) φ hφ
  symm
  apply Multiset.map_univ_val_eq_of_equiv E
  intro i
  obtain ⟨ψ, hψ⟩ := hE i
  exact rootedTrees.mk_eq_mk_iff.2 ⟨ψ, hψ⟩

private theorem childrenMk_eq_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {r : V} {s : W} {hG : G.IsTree} {hH : H.IsTree} (φ : G ≃g H)
    (hφ : φ r = s) : childrenMk G r hG = childrenMk H s hH := by
  let := Fintype.ofFinite (G.induce ({r}ᶜ : Set V)).ConnectedComponent
  obtain ⟨α, hα⟩ := hG.exists_attachRoot_iso r
  have hp := childrenMk_attachRoot hG
    (fun c ↦ (hG.isAcyclic.induce _).isTree_connectedComponent c) α hα
  have hq := childrenMk_attachRoot hH
    (fun c ↦ (hG.isAcyclic.induce _).isTree_connectedComponent c) (α.trans φ)
    (by rw [RelIso.trans_apply, hα, hφ])
  exact hp.trans hq.symm

/-- The multiset of isomorphism classes of the rooted subtrees obtained by deleting the root of
t. Each subtree is rooted at the neighbour of the deleted root that belongs to it. -/
noncomputable def rootedTreeChildren (t : rootedTrees.Carrier) : Multiset rootedTrees.Carrier :=
  childrenMk (rootedTrees.exists_mk_eq t).choose_spec.choose.val.1
    (rootedTrees.exists_mk_eq t).choose_spec.choose.val.2
    (rootedTrees.exists_mk_eq t).choose_spec.choose.property

private theorem rootedTreeChildren_mk_eq_childrenMk {V : Type*} [Finite V] (G : SimpleGraph V)
    (r : V) (hG : G.IsTree) :
    rootedTreeChildren (rootedTrees.mk G r hG) = childrenMk G r hG := by
  obtain ⟨φ, hφ⟩ := rootedTrees.mk_eq_mk_iff.1
    (rootedTrees.exists_mk_eq (rootedTrees.mk G r hG)).choose_spec.choose_spec
  exact childrenMk_eq_of_iso φ hφ

/-- Deleting the root r of a finite rooted tree G gives one child for each connected component
of the graph induced on the remaining vertices. Each child is that component, rooted at the
unique neighbour of r that it contains. -/
@[simp]
theorem rootedTreeChildren_mk {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) [Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent] :
    rootedTreeChildren (rootedTrees.mk G r hG) =
      Finset.univ.val.map fun c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent ↦
        rootedTrees.mk c.toSimpleGraph (hG.cutRoot r c)
          ((hG.isAcyclic.induce _).isTree_connectedComponent c) := by
  rw [rootedTreeChildren_mk_eq_childrenMk]
  simp only [childrenMk]
  convert rfl

/-- Deleting the common root of a finite family of finite rooted trees, attached to their
roots, gives back the classes of the members. -/
theorem rootedTreeChildren_mk_attachRoot {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (hG : ∀ i, (G i).IsTree) :
    rootedTreeChildren (rootedTrees.mk (attachRoot G r) none (attachRoot_isTree G r hG)) =
      Finset.univ.val.map fun i ↦ rootedTrees.mk (G i) (r i) (hG i) := by
  rw [rootedTreeChildren_mk_eq_childrenMk]
  exact childrenMk_attachRoot _ hG Iso.refl rfl

private theorem size_childrenMk {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : rootedTrees.mset.size (childrenMk G r hG) + 1 = Nat.card V := by
  let := Fintype.ofFinite (G.induce ({r}ᶜ : Set V)).ConnectedComponent
  rw [size_mset, childrenMk, Multiset.map_map]
  -- Sum the cardinalities of the components and add back the deleted vertex.
  have hs : (Multiset.map (rootedTrees.size ∘
      fun c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent ↦ rootedTrees.mk c.toSimpleGraph
        (hG.cutRoot r c) ((hG.isAcyclic.induce _).isTree_connectedComponent c))
      Finset.univ.val).sum = Nat.card ↥({r}ᶜ : Set V) := by
    rw [Finset.sum_map_val]
    calc
      _ = ∑ c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent, (c.supp).ncard := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Function.comp_apply, rootedTrees.size_mk, ConnectedComponent.ncard_supp]
      _ = _ := (G.induce ({r}ᶜ : Set V)).sum_connectedComponent_ncard_supp
  rw [hs]
  have hcard := Nat.card_congr (deleteVertexEquiv G r)
  rw [Finite.card_option,
    ← Nat.card_congr (G.induce ({r}ᶜ : Set V)).verticesEquivSigmaConnectedComponent] at hcard
  exact hcard

/-- Deleting the root removes exactly one vertex, so the subtrees below the root of a tree on
n vertices have total size one less than n. -/
theorem size_rootedTreeChildren (t : rootedTrees.Carrier) :
    rootedTrees.mset.size (rootedTreeChildren t) + 1 = rootedTrees.size t := by
  obtain ⟨n, p, rfl⟩ := rootedTrees.exists_mk_eq t
  rw [rootedTreeChildren_mk_eq_childrenMk, size_childrenMk, rootedTrees.size_mk]

/-- Every multiset of rooted trees arises by deleting the root of some rooted tree: attach all
members of the multiset to a new common root. -/
theorem rootedTreeChildren_surjective : Function.Surjective rootedTreeChildren := by
  classical
  intro s
  obtain ⟨b, hb⟩ := Multiset.exists_fin_univ_val_map_eq (s := s) rfl
  choose n p hp using fun i ↦ rootedTrees.exists_mk_eq (b i)
  refine ⟨rootedTrees.mk (attachRoot (fun i ↦ (p i).val.1) (fun i ↦ (p i).val.2)) none
    (attachRoot_isTree _ _ fun i ↦ (p i).property), ?_⟩
  rw [rootedTreeChildren_mk_attachRoot]
  exact (congrArg (fun f ↦ Multiset.map f Finset.univ.val) (funext hp)).trans hb

/-- A rooted tree is determined up to isomorphism by the multiset of rooted subtrees obtained
by deleting its root. -/
theorem rootedTreeChildren_injective : Function.Injective rootedTreeChildren := by
  classical
  intro t u h
  obtain ⟨n, p, rfl⟩ := rootedTrees.exists_mk_eq t
  obtain ⟨m, q, rfl⟩ := rootedTrees.exists_mk_eq u
  let := Fintype.ofFinite (p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))).ConnectedComponent
  let := Fintype.ofFinite (q.val.1.induce ({q.val.2}ᶜ : Set (Fin m))).ConnectedComponent
  -- Match the components according to the equality of the multisets of their classes.
  rw [rootedTreeChildren_mk, rootedTreeChildren_mk] at h
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq h
  have each : ∀ c : (p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))).ConnectedComponent,
      ∃ ψ : c.toSimpleGraph ≃g (σ c).toSimpleGraph,
        ψ (p.property.cutRoot p.val.2 c) = q.property.cutRoot q.val.2 (σ c) := by
    intro c
    have hc := (congrFun hσ c).symm
    exact (rootedTrees.mk_eq_mk_iff (H := (σ c).toSimpleGraph)
      (s := q.property.cutRoot q.val.2 (σ c))
      (hH := (q.property.isAcyclic.induce _).isTree_connectedComponent (σ c))).1 hc
  choose ψ hψ using each
  -- Combine the matched components into a rooted isomorphism of the original trees.
  obtain ⟨α, hα⟩ := p.property.exists_attachRoot_iso p.val.2
  obtain ⟨β, hβ⟩ := q.property.exists_attachRoot_iso q.val.2
  refine rootedTrees.mk_eq_mk_iff.2 ⟨(α.symm.trans (attachRootCongr σ ψ hψ)).trans β, ?_⟩
  have hα' : α.symm p.val.2 = none := α.symm_apply_eq.2 hα.symm
  simpa [hα'] using hβ

/-- Deleting the root gives a bijection between rooted trees and finite multisets of rooted
trees, with multiplicities recording repeated isomorphic subtrees. -/
theorem rootedTreeChildren_bijective : Function.Bijective rootedTreeChildren :=
  ⟨rootedTreeChildren_injective, rootedTreeChildren_surjective⟩

/-- The equivalence attaching a new common root to a multiset of rooted trees. Its inverse
deletes the root. -/
noncomputable def msetRootedTreesEquivRootedTrees :
    rootedTrees.mset.Carrier ≃ rootedTrees.Carrier :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm

/-- Deleting the root of the tree obtained by attaching a new common root to a multiset of
rooted trees gives back that multiset. -/
@[simp]
theorem rootedTreeChildren_msetRootedTreesEquivRootedTrees (s : rootedTrees.mset.Carrier) :
    rootedTreeChildren (msetRootedTreesEquivRootedTrees s) = s :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).apply_symm_apply s

/-- The inverse of attaching a new common root deletes the root. -/
@[simp]
theorem msetRootedTreesEquivRootedTrees_symm_apply (t : rootedTrees.Carrier) :
    msetRootedTreesEquivRootedTrees.symm t = rootedTreeChildren t :=
  (rfl)

/-- Attaching a new common root to the subtrees below the root of a rooted tree recovers that
tree. -/
@[simp]
theorem msetRootedTreesEquivRootedTrees_rootedTreeChildren (t : rootedTrees.Carrier) :
    msetRootedTreesEquivRootedTrees (rootedTreeChildren t) = t :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm_apply_apply t

/-- Attaching a new common root to the classes of a finite family of finite rooted trees gives
the class of the tree obtained by attaching a common root to their roots. -/
theorem msetRootedTreesEquivRootedTrees_map_mk {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (hG : ∀ i, (G i).IsTree) :
    msetRootedTreesEquivRootedTrees
        (Finset.univ.val.map fun i ↦ rootedTrees.mk (G i) (r i) (hG i)) =
      rootedTrees.mk (attachRoot G r) none (attachRoot_isTree G r hG) := by
  have h : msetRootedTreesEquivRootedTrees.symm
      (rootedTrees.mk (attachRoot G r) none (attachRoot_isTree G r hG)) =
      Finset.univ.val.map fun i ↦ rootedTrees.mk (G i) (r i) (hG i) := by
    rw [msetRootedTreesEquivRootedTrees_symm_apply]
    exact rootedTreeChildren_mk_attachRoot G r hG
  exact ((Equiv.symm_apply_eq _).1 h).symm

/-- Attaching a new common root to a multiset of rooted trees adds one vertex. -/
@[simp]
theorem size_msetRootedTreesEquivRootedTrees (s : rootedTrees.mset.Carrier) :
    rootedTrees.size (msetRootedTreesEquivRootedTrees s) = rootedTrees.mset.size s + 1 := by
  have hs := size_rootedTreeChildren (msetRootedTreesEquivRootedTrees s)
  rw [rootedTreeChildren_msetRootedTreesEquivRootedTrees] at hs
  exact hs.symm

/-- Over any semiring, the ordinary generating function of rooted trees is the generating
function of finite multisets of rooted trees, multiplied by the new root. -/
theorem ogf_rootedTrees_eq_X_mul (R : Type*) [Semiring R] :
    rootedTrees.ogf R = PowerSeries.X * rootedTrees.mset.ogf R := by
  have h := ogf_eq_X_pow_mul msetRootedTreesEquivRootedTrees 1
    (size_msetRootedTreesEquivRootedTrees) R
  simpa using h

/-- **Pólya's equation**: rooted trees have finite sizes, and over every commutative
`ℚ`-algebra `R`, their ordinary generating function satisfies
`T(x) = x exp (∑_{k ≥ 1} T(xᵏ)/k)`. -/
theorem ogf_rootedTrees (R : Type*) [CommRing R] [Algebra ℚ R] :
    rootedTrees.FiniteSizes ∧
      rootedTrees.ogf R = PowerSeries.X *
        (PowerSeries.exp R).subst (PowerSeries.polyaExponent (rootedTrees.ogf R)) := by
  refine ⟨finiteSizes_rootedTrees, ?_⟩
  exact (ogf_rootedTrees_eq_X_mul R).trans
    (congrArg (PowerSeries.X * ·)
      (ogf_mset R finiteSizes_rootedTrees count_rootedTrees_zero))

end TauCeti.CombinatorialClass
