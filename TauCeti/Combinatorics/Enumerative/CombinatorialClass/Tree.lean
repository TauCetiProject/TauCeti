/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Dissymmetry
import TauCeti.Combinatorics.SimpleGraph.Maps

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

## Main results

* `TauCeti.CombinatorialClass.finiteSizes_rootedTrees` and its three analogues: each of the four
  classes has finitely many objects of each size.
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
  ⟨Σ n : ℕ, Quot (RootedTreeRel n), fun t => t.1⟩

/-- The class of **free trees**: trees on `Fin n` up to isomorphism. -/
@[expose] def freeTrees : CombinatorialClass :=
  ⟨Σ n : ℕ, Quot (FreeTreeRel n), fun t => t.1⟩

/-- The class of **edge-rooted trees**: trees on `Fin n` with a distinguished edge, up to
isomorphisms that preserve it. -/
@[expose] def edgeRootedTrees : CombinatorialClass :=
  ⟨Σ n : ℕ, Quot (EdgeRootedTreeRel n), fun t => t.1⟩

/-- The class of **arc-rooted trees**: trees on `Fin n` with a distinguished oriented edge, up to
isomorphisms that preserve the edge and its orientation. -/
@[expose] def arcRootedTrees : CombinatorialClass :=
  ⟨Σ n : ℕ, Quot (ArcRootedTreeRel n), fun t => t.1⟩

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
  finiteSizes_sigma fun n ↦ Quot (RootedTreeRel n)

/-- There are finitely many free trees of each size. -/
theorem finiteSizes_freeTrees : freeTrees.FiniteSizes :=
  finiteSizes_sigma fun n ↦ Quot (FreeTreeRel n)

/-- There are finitely many edge-rooted trees of each size. -/
theorem finiteSizes_edgeRootedTrees : edgeRootedTrees.FiniteSizes :=
  finiteSizes_sigma fun n ↦ Quot (EdgeRootedTreeRel n)

/-- There are finitely many arc-rooted trees of each size. -/
theorem finiteSizes_arcRootedTrees : arcRootedTrees.FiniteSizes :=
  finiteSizes_sigma fun n ↦ Quot (ArcRootedTreeRel n)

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
