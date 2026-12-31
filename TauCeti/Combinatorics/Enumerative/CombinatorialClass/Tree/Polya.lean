/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Multiset
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
import all TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
public import TauCeti.Combinatorics.SimpleGraph.Acyclic.CommonRoot
import TauCeti.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Basic
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Pólya's equation for unlabelled rooted trees

Deleting the root of a rooted tree leaves a forest whose components are rooted at the neighbours
of the deleted root. Up to isomorphism, this gives a bijection between rooted trees with `n + 1`
vertices and multisets of rooted trees with total size `n`. The ordinary generating functions
therefore satisfy Pólya's equation, both in exponential and in product form.

## Main definitions

* `TauCeti.CombinatorialClass.rootedTreeChildren`: the multiset of subtrees below the root.

## Main results

* `TauCeti.CombinatorialClass.rootedTreeChildren_bijective`: deleting the root gives a bijection.
* `TauCeti.CombinatorialClass.ogf_rootedTrees`: Pólya's equation over a commutative `ℚ`-algebra.
* `TauCeti.CombinatorialClass.ogf_rootedTrees_eq_X_mul`: over any semiring, the generating
  function is the generating function of multisets of rooted trees multiplied by the new root.
  Combining this with the multiset product formula gives the product form.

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

private abbrev Cut {n : ℕ} (p : RT n) := ↥({p.val.2}ᶜ : Set (Fin n))

private abbrev cutGraph {n : ℕ} (p : RT n) : SimpleGraph (Cut p) :=
  p.val.1.induce ({p.val.2}ᶜ : Set (Fin n))

private noncomputable def childrenOf {n : ℕ} (p : RT n) : Multiset rootedTrees.Carrier :=
  letI := Fintype.ofFinite (cutGraph p).ConnectedComponent
  Finset.univ.val.map fun c : (cutGraph p).ConnectedComponent ↦
    rootedTrees.mk c.toSimpleGraph (p.property.cutRoot p.val.2 c)
      (p.property.induce_compl_connectedComponent_isTree p.val.2 c)

/-! ### Recognizing the components of a common-root construction -/

private theorem childrenOf_cone {n : ℕ} (p : RT n) {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    (hG : ∀ i, (G i).IsTree) (φ : cone G r ≃g p.val.1) (hφ : φ none = p.val.2) :
    childrenOf p = Finset.univ.val.map (fun i ↦ rootedTrees.mk (G i) (r i) (hG i)) := by
  let := Fintype.ofFinite (cutGraph p).ConnectedComponent
  obtain ⟨E, hE⟩ := exists_equiv_components_of_cone_iso p.property hG φ hφ
  symm
  apply Multiset.map_univ_val_eq_of_equiv E
  intro i
  obtain ⟨ψ, hψ⟩ := hE i
  exact rootedTrees.mk_eq_mk_iff.2 ⟨ψ, hψ⟩

private theorem childrenOf_eq_of_iso {n : ℕ} {p q : RT n}
    (h : RootedTreeRel n p q) : childrenOf p = childrenOf q := by
  let := Fintype.ofFinite (cutGraph p).ConnectedComponent
  obtain ⟨φ, hφ⟩ := rootedTreeRel_iff.1 h
  obtain ⟨α, hα⟩ := p.property.exists_cone_iso p.val.2
  have hp := childrenOf_cone p _ _ (p.property.induce_compl_connectedComponent_isTree _) α hα
  have hq := childrenOf_cone q _ _ (p.property.induce_compl_connectedComponent_isTree _)
    (α.trans φ) (by rw [RelIso.trans_apply, hα, hφ])
  exact hp.trans hq.symm

/-- The multiset of isomorphism classes of the rooted subtrees obtained by deleting the root of
t. Each subtree is rooted at the neighbour of the deleted root that belongs to it. -/
noncomputable def rootedTreeChildren (t : rootedTrees.Carrier) : Multiset rootedTrees.Carrier :=
  Quot.lift childrenOf (fun _ _ h ↦ childrenOf_eq_of_iso h) t.2

private theorem rootedTreeChildren_pack {n : ℕ} (p : RT n) :
    rootedTreeChildren (pack p) = childrenOf p := by
  -- Unfold the carrier synonym to reduce the quotient lift on a representative.
  exact (Quot.lift_mk childrenOf (fun _ _ h ↦ childrenOf_eq_of_iso h) p)

/-- Deleting the root r of a finite rooted tree G gives one child for each connected component
of the graph induced on the remaining vertices. Each child is that component, rooted at the
unique neighbour of r that it contains. -/
@[simp]
theorem rootedTreeChildren_apply {V : Type} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) [Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent] :
    rootedTreeChildren (rootedTrees.mk G r hG) =
      Finset.univ.val.map fun c : (G.induce ({r}ᶜ : Set V)).ConnectedComponent ↦
        rootedTrees.mk c.toSimpleGraph (hG.cutRoot r c)
          (hG.induce_compl_connectedComponent_isTree r c) := by
  -- Realize G as the cone on its components, and transport this realization to a representative.
  obtain ⟨φ, hφ⟩ := hG.exists_cone_iso r
  let t := rootedTrees.mk G r hG
  obtain ⟨ψ, hψ⟩ := realizes_rootedClass (r := r) hG
  rw [← pack_rep (rootedTrees.mk G r hG), rootedTreeChildren_pack]
  exact childrenOf_cone (rep t) _ _ (hG.induce_compl_connectedComponent_isTree r)
    (φ.trans ψ) (by rw [RelIso.trans_apply, hφ, hψ])

/-- Deleting the root removes exactly one vertex, so the subtrees below the root of a tree on
n vertices have total size one less than n. -/
theorem size_rootedTreeChildren (t : rootedTrees.Carrier) :
    rootedTrees.mset.size (rootedTreeChildren t) + 1 = rootedTrees.size t := by
  let := Fintype.ofFinite (cutGraph (rep t)).ConnectedComponent
  let p := rep t
  rw [← pack_rep t, rootedTreeChildren_pack, size_mset, childrenOf, Multiset.map_map]
  -- Sum the cardinalities of the components and add back the deleted vertex.
  have hs : (Multiset.map (rootedTrees.size ∘ fun c : (cutGraph p).ConnectedComponent ↦
        rootedTrees.mk c.toSimpleGraph (p.property.cutRoot p.val.2 c)
          (p.property.induce_compl_connectedComponent_isTree p.val.2 c))
        Finset.univ.val).sum = Nat.card (Cut p) := by
    rw [Finset.sum_map_val]
    calc
      _ = ∑ c : (cutGraph p).ConnectedComponent, (c.supp).ncard := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Function.comp_apply, rootedTrees.size_mk, ConnectedComponent.ncard_supp]
      _ = _ := (cutGraph p).sum_connectedComponent_ncard_supp
  rw [hs]
  have hcard := Nat.card_congr (deleteVertexEquiv p.val.1 p.val.2)
  rw [Finite.card_option,
    ← Nat.card_congr (cutGraph p).verticesEquivSigmaConnectedComponent] at hcard
  have hsize : rootedTrees.size (pack (rep t)) = t.1 := size_rootedTrees (pack (rep t))
  rw [hsize]
  simpa [p] using hcard

/-- Every multiset of rooted trees arises by deleting the root of some rooted tree: attach all
members of the multiset to a new common root. -/
theorem rootedTreeChildren_surjective : Function.Surjective rootedTreeChildren := by
  classical
  intro s
  obtain ⟨b, hb⟩ := Multiset.exists_fin_univ_val_map_eq (s := s) rfl
  let ι := Fin s.card
  let G : ∀ i : ι, SimpleGraph (Fin (b i).1) := fun i ↦ (rep (b i)).val.1
  let r : ∀ i : ι, Fin (b i).1 := fun i ↦ (rep (b i)).val.2
  have hG : ∀ i, (G i).IsTree := fun i ↦ (rep (b i)).property
  let t := rootedTrees.mk (cone G r) none (cone_isTree G r hG)
  obtain ⟨φ, hφ⟩ := realizes_rootedClass (G := cone G r) (r := none) (cone_isTree G r hG)
  refine ⟨t, ?_⟩
  rw [← pack_rep t, rootedTreeChildren_pack]
  rw [childrenOf_cone (rep t) G r hG φ hφ]
  calc
    Finset.univ.val.map (fun i ↦ rootedTrees.mk (G i) (r i) (hG i)) =
        Finset.univ.val.map b := by
      congr 1
      funext i
      exact rootedClass_rep (b i)
    _ = s := hb

/-- A rooted tree is determined up to isomorphism by the multiset of rooted subtrees obtained
by deleting its root. -/
theorem rootedTreeChildren_injective : Function.Injective rootedTreeChildren := by
  classical
  intro t u h
  let p := rep t
  let q := rep u
  let := Fintype.ofFinite (cutGraph p).ConnectedComponent
  let := Fintype.ofFinite (cutGraph q).ConnectedComponent
  -- Match the components according to the equality of the multisets of their classes.
  rw [← pack_rep t, ← pack_rep u, rootedTreeChildren_pack, rootedTreeChildren_pack] at h
  unfold childrenOf at h
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq h
  have each : ∀ c : (cutGraph p).ConnectedComponent,
      ∃ ψ : c.toSimpleGraph ≃g (σ c).toSimpleGraph,
        ψ (p.property.cutRoot p.val.2 c) = q.property.cutRoot q.val.2 (σ c) := by
    intro c
    have hc := (congrFun hσ c).symm
    exact (rootedTrees.mk_eq_mk_iff (H := (σ c).toSimpleGraph)
      (s := q.property.cutRoot q.val.2 (σ c))
      (hH := q.property.induce_compl_connectedComponent_isTree q.val.2 (σ c))).1 hc
  choose ψ hψ using each
  -- Combine the matched components into a rooted isomorphism of the original trees.
  obtain ⟨α, hα⟩ := p.property.exists_cone_iso p.val.2
  obtain ⟨β, hβ⟩ := q.property.exists_cone_iso q.val.2
  have hpq : pack p = pack q := by
    refine pack_eq_of_iso ((α.symm.trans (coneCongr σ ψ hψ)).trans β) ?_
    have hα' : α.symm p.val.2 = none := α.symm_apply_eq.2 hα.symm
    simpa [hα'] using hβ
  simpa [p, q, pack_rep] using hpq

/-- Deleting the root gives a bijection between rooted trees and finite multisets of rooted
trees, with multiplicities recording repeated isomorphic subtrees. -/
theorem rootedTreeChildren_bijective : Function.Bijective rootedTreeChildren :=
  ⟨rootedTreeChildren_injective, rootedTreeChildren_surjective⟩

/-- The equivalence attaching a new common root to a multiset of rooted trees. Its inverse
deletes the root. -/
@[expose]
noncomputable def msetRootedTreesEquivRootedTrees :
    rootedTrees.mset.Carrier ≃ rootedTrees.Carrier :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm

@[simp]
theorem rootedTreeChildren_msetRootedTreesEquivRootedTrees (s : rootedTrees.mset.Carrier) :
    rootedTreeChildren (msetRootedTreesEquivRootedTrees s) = s :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).apply_symm_apply s

/-- The inverse of attaching a new common root deletes the root. -/
@[simp]
theorem msetRootedTreesEquivRootedTrees_symm_apply (t : rootedTrees.Carrier) :
    msetRootedTreesEquivRootedTrees.symm t = rootedTreeChildren t :=
  rfl

/-- Attaching a new common root to the subtrees below the root of a rooted tree recovers that
tree. -/
@[simp]
theorem msetRootedTreesEquivRootedTrees_rootedTreeChildren (t : rootedTrees.Carrier) :
    msetRootedTreesEquivRootedTrees (rootedTreeChildren t) = t :=
  (Equiv.ofBijective rootedTreeChildren rootedTreeChildren_bijective).symm_apply_apply t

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
