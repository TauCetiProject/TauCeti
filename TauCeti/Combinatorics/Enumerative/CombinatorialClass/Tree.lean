/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
public import TauCeti.Combinatorics.SimpleGraph.IsoSetoid
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Dissymmetry

/-!
# Classes of unlabelled trees and the dissymmetry theorem

An unlabelled tree is an isomorphism class of trees. This file defines four combinatorial classes
of unlabelled trees, sized by the number of vertices: rooted trees, free trees (with nothing
distinguished), trees with a distinguished edge and trees with a distinguished oriented edge. An
isomorphism has to preserve the distinguished element. The objects of size `n` are the classes of
trees with vertex set `Fin n`; there is no tree of size `0`.

The dissymmetry theorem says that in every size the rooted and the edge-rooted trees together are as
many as the free and the arc-rooted trees. It expresses the number of free trees by the numbers of
trees with a distinguished vertex, edge or oriented edge, which can be cut into smaller rooted
trees.

## Main definitions

* `TauCeti.RootedTreeRel`, `TauCeti.FreeTreeRel`, `TauCeti.EdgeRootedTreeRel`,
  `TauCeti.ArcRootedTreeRel`: isomorphism of trees on `Fin n` with a distinguished vertex, nothing,
  a distinguished edge or a distinguished oriented edge.
* `TauCeti.rootedTrees`, `TauCeti.freeTrees`, `TauCeti.edgeRootedTrees`, `TauCeti.arcRootedTrees`:
  the corresponding combinatorial classes.

## Main results

* `TauCeti.count_rootedTrees_add_count_edgeRootedTrees`: the dissymmetry theorem for trees.

## References

* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Encyclopedia
  of Mathematics and its Applications 67, Cambridge University Press, 1998, §4.1, Theorem 1, (7),
  p. 280.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VII.26, (59), pp. 481–482.

Isomorphism of rooted and of free trees is defined in the same way by `COMB.rootedTreeSetoid` and
`COMB.freeTreeSetoid` in B. Braams, `lean-COMB`, `COMB/Catalan/UnlabelledTree.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open SimpleGraph

namespace TauCeti

variable {n : ℕ}

/-! ### Isomorphism of trees with a distinguished element -/

/-- Isomorphism of rooted trees on `Fin n`: an isomorphism of trees that maps the root to the
root. -/
def RootedTreeRel (n : ℕ) (p q : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) : Prop :=
  ∃ e : p.val.1 ≃g q.val.1, e p.val.2 = q.val.2

/-- Isomorphism of trees on `Fin n`. -/
def FreeTreeRel (n : ℕ) (G H : {G : SimpleGraph (Fin n) // G.IsTree}) : Prop :=
  (isoSetoid (Fin n)).r G.val H.val

/-- Isomorphism of trees on `Fin n` with a distinguished edge: an isomorphism of trees that maps the
distinguished edge to the distinguished edge. -/
def EdgeRootedTreeRel (n : ℕ)
    (p q : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet}) : Prop :=
  ∃ e : p.val.1 ≃g q.val.1, p.val.2.map e = q.val.2

/-- Isomorphism of trees on `Fin n` with a distinguished oriented edge: an isomorphism of trees that
maps the source to the source and the target to the target. -/
def ArcRootedTreeRel (n : ℕ)
    (p q : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}) :
    Prop :=
  ∃ e : p.val.1 ≃g q.val.1, e p.val.2.1 = q.val.2.1 ∧ e p.val.2.2 = q.val.2.2

/-- Unfolding `RootedTreeRel`. -/
theorem rootedTreeRel_iff {p q : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}} :
    RootedTreeRel n p q ↔ ∃ e : p.val.1 ≃g q.val.1, e p.val.2 = q.val.2 :=
  Iff.rfl

/-- Unfolding `FreeTreeRel`. -/
theorem freeTreeRel_iff {G H : {G : SimpleGraph (Fin n) // G.IsTree}} :
    FreeTreeRel n G H ↔ Nonempty (G.val ≃g H.val) :=
  isoSetoid_r

/-- Unfolding `EdgeRootedTreeRel`. -/
theorem edgeRootedTreeRel_iff
    {p q : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet}} :
    EdgeRootedTreeRel n p q ↔ ∃ e : p.val.1 ≃g q.val.1, p.val.2.map e = q.val.2 :=
  Iff.rfl

/-- Unfolding `ArcRootedTreeRel`. -/
theorem arcRootedTreeRel_iff
    {p q : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}} :
    ArcRootedTreeRel n p q ↔
      ∃ e : p.val.1 ≃g q.val.1, e p.val.2.1 = q.val.2.1 ∧ e p.val.2.2 = q.val.2.2 :=
  Iff.rfl

/-- Isomorphism of rooted trees is an equivalence relation. -/
theorem equivalence_rootedTreeRel (n : ℕ) : Equivalence (RootedTreeRel n) where
  refl _ := ⟨.refl, rfl⟩
  symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by simp [← h]⟩
  trans := fun ⟨e, h⟩ ⟨f, h'⟩ ↦ ⟨e.trans f, by simp [h, h']⟩

/-- Isomorphism of trees is an equivalence relation. -/
theorem equivalence_freeTreeRel (n : ℕ) : Equivalence (FreeTreeRel n) :=
  (isoSetoid (Fin n)).iseqv.comap Subtype.val

/-- Isomorphism of trees with a distinguished edge is an equivalence relation. -/
theorem equivalence_edgeRootedTreeRel (n : ℕ) : Equivalence (EdgeRootedTreeRel n) where
  refl _ := ⟨.refl, by simp⟩
  symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by simp [← h, Sym2.map_map]⟩
  trans := fun ⟨e, h⟩ ⟨f, h'⟩ ↦ ⟨e.trans f, by simp [← h', ← h, Sym2.map_map]⟩

/-- Isomorphism of trees with a distinguished oriented edge is an equivalence relation. -/
theorem equivalence_arcRootedTreeRel (n : ℕ) : Equivalence (ArcRootedTreeRel n) where
  refl _ := ⟨.refl, rfl, rfl⟩
  symm := fun ⟨e, h₁, h₂⟩ ↦ ⟨e.symm, by simp [← h₁], by simp [← h₂]⟩
  trans := fun ⟨e, h₁, h₂⟩ ⟨f, h₁', h₂'⟩ ↦ ⟨e.trans f, by simp [h₁, h₁'], by simp [h₂, h₂']⟩

/-! ### The classes -/

/-- The class of unlabelled **rooted trees**, sized by the number of vertices. -/
@[expose] def rootedTrees : CombinatorialClass :=
  .sigma fun n ↦ Quot (RootedTreeRel n)

/-- The class of unlabelled **free trees**, sized by the number of vertices. -/
@[expose] def freeTrees : CombinatorialClass :=
  .sigma fun n ↦ Quot (FreeTreeRel n)

/-- The class of unlabelled trees with a distinguished edge, sized by the number of vertices. -/
@[expose] def edgeRootedTrees : CombinatorialClass :=
  .sigma fun n ↦ Quot (EdgeRootedTreeRel n)

/-- The class of unlabelled trees with a distinguished oriented edge, sized by the number of
vertices. -/
@[expose] def arcRootedTrees : CombinatorialClass :=
  .sigma fun n ↦ Quot (ArcRootedTreeRel n)

/-- The size of an unlabelled rooted tree is its number of vertices. -/
@[simp]
theorem size_rootedTrees (t : Σ n, Quot (RootedTreeRel n)) : rootedTrees.size t = t.1 :=
  rfl

/-- The size of an unlabelled free tree is its number of vertices. -/
@[simp]
theorem size_freeTrees (t : Σ n, Quot (FreeTreeRel n)) : freeTrees.size t = t.1 :=
  rfl

/-- The size of an unlabelled tree with a distinguished edge is its number of vertices. -/
@[simp]
theorem size_edgeRootedTrees (t : Σ n, Quot (EdgeRootedTreeRel n)) : edgeRootedTrees.size t = t.1 :=
  rfl

/-- The size of an unlabelled tree with a distinguished oriented edge is its number of vertices. -/
@[simp]
theorem size_arcRootedTrees (t : Σ n, Quot (ArcRootedTreeRel n)) : arcRootedTrees.size t = t.1 :=
  rfl

/-- The number of unlabelled rooted trees with `n` vertices is the number of isomorphism classes of
rooted trees on `Fin n`. -/
theorem count_rootedTrees (n : ℕ) : rootedTrees.count n = Nat.card (Quot (RootedTreeRel n)) :=
  CombinatorialClass.count_sigma _ n

/-- The number of unlabelled free trees with `n` vertices is the number of isomorphism classes of
trees on `Fin n`. -/
theorem count_freeTrees (n : ℕ) : freeTrees.count n = Nat.card (Quot (FreeTreeRel n)) :=
  CombinatorialClass.count_sigma _ n

/-- The number of unlabelled edge-rooted trees with `n` vertices is the number of isomorphism
classes of trees on `Fin n` with a distinguished edge. -/
theorem count_edgeRootedTrees (n : ℕ) :
    edgeRootedTrees.count n = Nat.card (Quot (EdgeRootedTreeRel n)) :=
  CombinatorialClass.count_sigma _ n

/-- The number of unlabelled arc-rooted trees with `n` vertices is the number of isomorphism classes
of trees on `Fin n` with a distinguished oriented edge. -/
theorem count_arcRootedTrees (n : ℕ) :
    arcRootedTrees.count n = Nat.card (Quot (ArcRootedTreeRel n)) :=
  CombinatorialClass.count_sigma _ n

/-- There are finitely many unlabelled rooted trees of each size. -/
theorem finiteSizes_rootedTrees : rootedTrees.FiniteSizes :=
  CombinatorialClass.finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many unlabelled free trees of each size. -/
theorem finiteSizes_freeTrees : freeTrees.FiniteSizes :=
  CombinatorialClass.finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many unlabelled edge-rooted trees of each size. -/
theorem finiteSizes_edgeRootedTrees : edgeRootedTrees.FiniteSizes :=
  CombinatorialClass.finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There are finitely many unlabelled arc-rooted trees of each size. -/
theorem finiteSizes_arcRootedTrees : arcRootedTrees.FiniteSizes :=
  CombinatorialClass.finiteSizes_sigma_iff.2 fun _ ↦ inferInstance

/-- There is no rooted tree without vertices. -/
@[simp]
theorem count_rootedTrees_zero : rootedTrees.count 0 = 0 := by
  simp [count_rootedTrees]

/-- There is no free tree without vertices. -/
@[simp]
theorem count_freeTrees_zero : freeTrees.count 0 = 0 := by
  have : IsEmpty {G : SimpleGraph (Fin 0) // G.IsTree} :=
    ⟨fun G ↦ G.property.connected.nonempty.elim Fin.elim0⟩
  simp [count_freeTrees]

/-- There is no edge-rooted tree without vertices. -/
@[simp]
theorem count_edgeRootedTrees_zero : edgeRootedTrees.count 0 = 0 := by
  simp [count_edgeRootedTrees]

/-- There is no arc-rooted tree without vertices. -/
@[simp]
theorem count_arcRootedTrees_zero : arcRootedTrees.count 0 = 0 := by
  simp [count_arcRootedTrees]

/-! ### The dissymmetry theorem -/

variable {T T' : {G : SimpleGraph (Fin n) // G.IsTree}}

/-- The isomorphism class of a tree with a distinguished vertex or edge. -/
private def mkVertexOrEdge (T : {G : SimpleGraph (Fin n) // G.IsTree}) :
    Fin n ⊕ T.val.edgeSet → Quot (RootedTreeRel n) ⊕ Quot (EdgeRootedTreeRel n) :=
  Sum.map (fun v ↦ .mk _ ⟨(T.val, v), T.property⟩)
    fun e ↦ .mk _ ⟨(T.val, e), T.property, e.property⟩

/-- The isomorphism class of a tree with a distinguished oriented edge, or with nothing
distinguished. -/
private def mkOptionDart (T : {G : SimpleGraph (Fin n) // G.IsTree}) :
    Option T.val.Dart → Quot (FreeTreeRel n) ⊕ Quot (ArcRootedTreeRel n)
  | none => .inl (.mk _ T)
  | some d => .inr (.mk _ ⟨(T.val, d.toProd), T.property, d.adj⟩)

private theorem mkVertexOrEdge_eq_iff {x : Fin n ⊕ T.val.edgeSet} {y : Fin n ⊕ T'.val.edgeSet} :
    mkVertexOrEdge T x = mkVertexOrEdge T' y ↔
      ∃ e : T.val ≃g T'.val, x.map e e.mapEdgeSet = y := by
  rcases x with v | a <;> rcases y with w | b <;>
    simp [mkVertexOrEdge, (equivalence_rootedTreeRel n).quot_mk_eq_iff, rootedTreeRel_iff,
      (equivalence_edgeRootedTreeRel n).quot_mk_eq_iff, edgeRootedTreeRel_iff, Subtype.ext_iff]

private theorem mkOptionDart_eq_iff {x : Option T.val.Dart} {y : Option T'.val.Dart} :
    mkOptionDart T x = mkOptionDart T' y ↔
      ∃ e : T.val ≃g T'.val, x.map e.toHom.mapDart = y := by
  rcases x with _ | c <;> rcases y with _ | d <;>
    simp [mkOptionDart, (equivalence_freeTreeRel n).quot_mk_eq_iff, freeTreeRel_iff,
      (equivalence_arcRootedTreeRel n).quot_mk_eq_iff, arcRootedTreeRel_iff, Dart.ext_iff,
      Prod.ext_iff, exists_true_iff_nonempty]

/-- The **dissymmetry theorem for trees**: in every size, the rooted and the edge-rooted trees
together are as many as the free and the arc-rooted trees. -/
theorem count_rootedTrees_add_count_edgeRootedTrees (n : ℕ) :
    rootedTrees.count n + edgeRootedTrees.count n = freeTrees.count n + arcRootedTrees.count n := by
  rw [count_rootedTrees, count_edgeRootedTrees, count_freeTrees, count_arcRootedTrees,
    ← Nat.card_sum, ← Nat.card_sum]
  -- Both sides are quotients of the trees with a distinguished oriented edge or nothing
  -- distinguished, and the dissymmetry equivalence identifies the two equivalence relations.
  let a (t : Σ T : {G : SimpleGraph (Fin n) // G.IsTree}, Option T.val.Dart) :=
    mkVertexOrEdge t.1 (t.1.property.dissymmetryEquiv t.2)
  let b (t : Σ T : {G : SimpleGraph (Fin n) // G.IsTree}, Option T.val.Dart) :=
    mkOptionDart t.1 t.2
  have ha : Function.Surjective a := by
    have h (T) (x) : ∃ t, a t = mkVertexOrEdge T x :=
      ⟨⟨T, T.property.dissymmetryEquiv.symm x⟩, by simp [a]⟩
    rintro (⟨⟨⟨G, v⟩, hG⟩⟩ | ⟨⟨⟨G, e⟩, hG, he⟩⟩)
    · exact h ⟨G, hG⟩ (.inl v)
    · exact h ⟨G, hG⟩ (.inr ⟨e, he⟩)
  have hb : Function.Surjective b := by
    rintro (⟨⟨G, hG⟩⟩ | ⟨⟨⟨G, d⟩, hG, hd⟩⟩)
    · exact ⟨⟨⟨G, hG⟩, none⟩, rfl⟩
    · exact ⟨⟨⟨G, hG⟩, some ⟨d, hd⟩⟩, rfl⟩
  have hab (s t) : a s = a t ↔ b s = b t := by
    simp only [a, b, mkVertexOrEdge_eq_iff, mkOptionDart_eq_iff,
      ← s.1.property.dissymmetryEquiv_map t.1.property, EmbeddingLike.apply_eq_iff_eq]
  exact Nat.card_congr ((Setoid.quotientKerEquivOfSurjective a ha).symm.trans
    ((Quotient.congrRight hab).trans (Setoid.quotientKerEquivOfSurjective b hb)))

end TauCeti
