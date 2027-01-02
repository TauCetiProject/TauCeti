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
* `TauCeti.CombinatorialClass.rootedTrees.mk`: the class of a finite rooted tree on any vertex
  type, characterized by `rootedTrees.mk_eq_mk_iff` and `rootedTrees.size_mk`; every class is of
  this form by `rootedTrees.exists_mk_eq`.
* `TauCeti.CombinatorialClass.freeTrees.mk`, `TauCeti.CombinatorialClass.edgeRootedTrees.mk` and
  `TauCeti.CombinatorialClass.arcRootedTrees.mk`: the same for a finite tree with nothing
  distinguished, with a distinguished edge and with a distinguished oriented edge.

## Main results

* `TauCeti.CombinatorialClass.finiteSizes_rootedTrees` and its three analogues: each of the four
  classes has finitely many objects of each size.
* `TauCeti.CombinatorialClass.rootedTrees.mk_eq_mk_iff` and its analogues for `freeTrees`,
  `edgeRootedTrees` and `arcRootedTrees`: two trees give the same class exactly when they are
  isomorphic by a map that takes one distinguished element, if there is one, to the other.
* `TauCeti.CombinatorialClass.rootedTrees.mk_eq_mk_quot` and its three analogues: the class of a
  tree on `Fin n`, written as an element of the sigma type.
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

/-! ### The class of a rooted tree on an arbitrary finite type -/

private abbrev RT (n : ℕ) := {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}

private def pack {n : ℕ} (p : RT n) : rootedTrees.Carrier := ⟨n, Quot.mk _ p⟩

private noncomputable def rep (t : rootedTrees.Carrier) : RT t.1 := t.2.out

private theorem pack_rep (t : rootedTrees.Carrier) : pack (rep t) = t := by
  rcases t with ⟨n, t⟩
  -- The carrier of rooted trees is the sigma type of the quotients at each size.
  exact congrArg (fun x : Quot (RootedTreeRel n) ↦ (⟨n, x⟩ : rootedTrees.Carrier))
    (Quot.out_eq t)

private theorem pack_eq_of_iso {n m : ℕ} {p : RT n} {q : RT m}
    (φ : p.val.1 ≃g q.val.1) (hφ : φ p.val.2 = q.val.2) : pack p = pack q := by
  have h : n = m := by simpa using Nat.card_congr φ.toEquiv
  subst h
  exact congrArg (fun x : Quot (RootedTreeRel n) ↦ (⟨n, x⟩ : rootedTrees.Carrier))
    (Quot.sound (rootedTreeRel_iff.2 ⟨φ, hφ⟩))

private theorem iso_of_pack_eq {n m : ℕ} {p : RT n} {q : RT m} (h : pack p = pack q) :
    ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2 = q.val.2 := by
  have hn : n = m := by
    simpa only [pack, size_rootedTrees] using congrArg rootedTrees.size h
  subst hn
  unfold pack at h
  have hq : Quot.mk (RootedTreeRel n) p = Quot.mk _ q :=
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact rootedTreeRel_iff.1 (((equivalence_rootedTreeRel n).quot_mk_eq_iff p q).1 hq)

/-- The class `t` is realized by the rooted graph `(G, r)`. -/
private def Realizes (t : rootedTrees.Carrier) {V : Type*} (G : SimpleGraph V) (r : V) : Prop :=
  ∃ φ : G ≃g (rep t).val.1, φ r = (rep t).val.2

private theorem Realizes.iso {t u : rootedTrees.Carrier} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t G r) (hu : Realizes u H s) (h : t = u) :
    ∃ φ : G ≃g H, φ r = s := by
  subst h
  obtain ⟨φ, hφ⟩ := ht
  obtain ⟨ψ, hψ⟩ := hu
  exact ⟨φ.trans ψ.symm, by simp [hφ, ← hψ]⟩

private theorem Realizes.unique {t u : rootedTrees.Carrier} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t G r) (hu : Realizes u H s) (φ : G ≃g H) (hφ : φ r = s) : t = u := by
  obtain ⟨α, hα⟩ := ht
  obtain ⟨β, hβ⟩ := hu
  rw [← pack_rep t, ← pack_rep u]
  refine pack_eq_of_iso ((α.symm.trans φ).trans β) ?_
  simp [← hα, hφ, hβ]

private theorem Realizes.card {t : rootedTrees.Carrier} {V : Type*}
    {G : SimpleGraph V} {r : V} (ht : Realizes t G r) : rootedTrees.size t = Nat.card V := by
  obtain ⟨φ, _⟩ := ht
  have h : Nat.card V = t.1 := by simpa using Nat.card_congr φ.toEquiv
  have hs : rootedTrees.size t = t.1 := size_rootedTrees t
  exact hs.trans h.symm

private theorem Realizes.trans {t : rootedTrees.Carrier} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (ht : Realizes t H s) (φ : G ≃g H) (hφ : φ r = s) : Realizes t G r := by
  obtain ⟨ψ, hψ⟩ := ht
  exact ⟨φ.trans ψ, by simp [hφ, hψ]⟩

private theorem realizes_pack {n : ℕ} (p : RT n) : Realizes (pack p) p.val.1 p.val.2 :=
  iso_of_pack_eq (pack_rep (pack p)).symm

private theorem exists_realizes {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : ∃ t, Realizes t G r := by
  let e := Finite.equivFin V
  let p : RT (Nat.card V) :=
    ⟨(G.comap e.symm, e r), (Iso.comap e.symm G).isTree_iff.mpr hG⟩
  refine ⟨pack p, (realizes_pack p).trans (Iso.comap e.symm G).symm ?_⟩
  simp [p]

/-- The isomorphism class of a finite tree G with distinguished root r. -/
noncomputable def rootedTrees.mk {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : rootedTrees.Carrier := (exists_realizes hG r).choose

private theorem realizes_rootedClass {V : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    (hG : G.IsTree) : Realizes (rootedTrees.mk G r hG) G r :=
  (exists_realizes hG r).choose_spec

private theorem rootedClass_eq {V W : Type*} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} {hG : G.IsTree} {t : rootedTrees.Carrier}
    (ht : Realizes t H s) (φ : G ≃g H) (hφ : φ r = s) : rootedTrees.mk G r hG = t :=
  (realizes_rootedClass hG).unique ht φ hφ

/-- Two finite rooted trees determine the same isomorphism class exactly when there is a graph
isomorphism between them that sends root to root. -/
theorem rootedTrees.mk_eq_mk_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    {hG : G.IsTree} {hH : H.IsTree} :
    rootedTrees.mk G r hG = rootedTrees.mk H s hH ↔ ∃ φ : G ≃g H, φ r = s := by
  constructor
  · exact (realizes_rootedClass hG).iso (realizes_rootedClass hH)
  · rintro ⟨φ, hφ⟩
    exact (realizes_rootedClass hG).unique (realizes_rootedClass hH) φ hφ

/-- The size of the class of a finite rooted tree is the number of its vertices. -/
@[simp]
theorem rootedTrees.size_mk {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : rootedTrees.size (rootedTrees.mk G r hG) = Nat.card V :=
  (realizes_rootedClass hG).card

/-- The class of a rooted tree on `Fin n` is the class of that representative. -/
theorem rootedTrees.mk_eq_mk_quot {n : ℕ} (p : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) :
    rootedTrees.mk p.val.1 p.val.2 p.property = ⟨n, Quot.mk _ p⟩ :=
  rootedClass_eq (realizes_pack p) Iso.refl rfl

private theorem rootedClass_rep (t : rootedTrees.Carrier) :
    rootedTrees.mk (rep t).val.1 (rep t).val.2 (rep t).property = t :=
  (rootedTrees.mk_eq_mk_quot _).trans (pack_rep t)

/-- Every class of rooted trees is the class of a rooted tree on `Fin n` for some `n`. -/
theorem rootedTrees.exists_mk_eq (t : rootedTrees.Carrier) :
    ∃ n, ∃ p : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree},
      rootedTrees.mk p.val.1 p.val.2 p.property = t :=
  ⟨_, rep t, rootedClass_rep t⟩

/-! ### The class of a free, edge-rooted or arc-rooted tree on an arbitrary finite type -/

section OfTree

variable {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The isomorphism class of a finite tree `G`. -/
noncomputable def freeTrees.mk (G : SimpleGraph V) (hG : G.IsTree) : freeTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _ ⟨G.map (Finite.equivFin V),
    (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG⟩⟩

/-- The size of the class of a finite tree is the number of its vertices. -/
@[simp]
theorem freeTrees.size_mk (G : SimpleGraph V) (hG : G.IsTree) :
    freeTrees.size (freeTrees.mk G hG) = Nat.card V :=
  (rfl)

private theorem quot_eq_freeTrees_mk_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    (hG : G.IsTree) :
    (⟨n, Quot.mk _ ⟨K, hK⟩⟩ : freeTrees.Carrier) = freeTrees.mk G hG ↔ Nonempty (K ≃g G) := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `freeTrees.mk`, and
  -- `FreeTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_freeTreeRel).trans ⟨?_, fun ⟨φ⟩ ↦ ?_⟩
  · rintro ⟨rfl, ⟨φ⟩⟩
    exact ⟨φ.trans e.symm⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, ⟨φ.trans e⟩⟩

/-- Two finite trees determine the same isomorphism class exactly when they are isomorphic. -/
theorem freeTrees.mk_eq_mk_iff {hG : G.IsTree} {hH : H.IsTree} :
    freeTrees.mk G hG = freeTrees.mk H hH ↔ Nonempty (G ≃g H) :=
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `freeTrees.mk`
  (quot_eq_freeTrees_mk_iff _ hH).trans
    (RelIso.relIsoCongr (Iso.map (Finite.equivFin V) G).symm (.refl _)).nonempty_congr

/-- The class of a tree on `Fin n` is the class of that representative. -/
theorem freeTrees.mk_eq_mk_quot {n : ℕ} (p : {G : SimpleGraph (Fin n) // G.IsTree}) :
    freeTrees.mk p.val p.property = ⟨n, Quot.mk _ p⟩ :=
  ((quot_eq_freeTrees_mk_iff p.property p.property).2 ⟨Iso.refl⟩).symm

/-- Every class of trees is the class of a tree on `Fin n` for some `n`. -/
theorem freeTrees.exists_mk_eq (t : freeTrees.Carrier) :
    ∃ n, ∃ p : {G : SimpleGraph (Fin n) // G.IsTree}, freeTrees.mk p.val p.property = t := by
  obtain ⟨n, ⟨p⟩⟩ := t
  exact ⟨n, p, freeTrees.mk_eq_mk_quot p⟩

/-- The isomorphism class of a finite tree `G` with distinguished edge `x`. -/
noncomputable def edgeRootedTrees.mk (G : SimpleGraph V) (x : Sym2 V) (hG : G.IsTree)
    (hx : x ∈ G.edgeSet) : edgeRootedTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _ ⟨(G.map (Finite.equivFin V), x.map (Finite.equivFin V)),
    (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG,
    (Iso.map (Finite.equivFin V) G).map_mem_edgeSet_iff.2 hx⟩⟩

/-- The size of the class of a finite tree with a distinguished edge is the number of its
vertices. -/
@[simp]
theorem edgeRootedTrees.size_mk (G : SimpleGraph V) (x : Sym2 V) (hG : G.IsTree)
    (hx : x ∈ G.edgeSet) : edgeRootedTrees.size (edgeRootedTrees.mk G x hG hx) = Nat.card V :=
  (rfl)

private theorem quot_eq_edgeRootedTrees_mk_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    {k : Sym2 (Fin n)} (hk : k ∈ K.edgeSet) (hG : G.IsTree) {x : Sym2 V} (hx : x ∈ G.edgeSet) :
    (⟨n, Quot.mk _ ⟨(K, k), hK, hk⟩⟩ : edgeRootedTrees.Carrier) = edgeRootedTrees.mk G x hG hx ↔
      ∃ φ : K ≃g G, k.map φ = x := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `edgeRootedTrees.mk`,
  -- and `EdgeRootedTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_edgeRootedTreeRel).trans ⟨?_, fun ⟨φ, h⟩ ↦ ?_⟩
  · rintro ⟨rfl, φ, h⟩
    exact ⟨φ.trans e.symm, by
      simpa [e, Sym2.map_map, Function.comp_def] using congrArg (Sym2.map e.symm) h⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, φ.trans e, by simp [e, ← h, Sym2.map_map, Function.comp_def]⟩

/-- Two finite trees with a distinguished edge determine the same isomorphism class exactly when
there is a graph isomorphism between them that sends one edge to the other. -/
theorem edgeRootedTrees.mk_eq_mk_iff {x : Sym2 V} {y : Sym2 W} {hG : G.IsTree} {hH : H.IsTree}
    {hx : x ∈ G.edgeSet} {hy : y ∈ H.edgeSet} :
    edgeRootedTrees.mk G x hG hx = edgeRootedTrees.mk H y hH hy ↔ ∃ φ : G ≃g H, x.map φ = y := by
  let e := Iso.map (Finite.equivFin V) G
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `edgeRootedTrees.mk`
  exact (quot_eq_edgeRootedTrees_mk_iff (e.isTree_iff.1 hG) (e.map_mem_edgeSet_iff.2 hx) hH
    hy).trans ((RelIso.relIsoCongr e.symm (.refl _)).exists_congr fun φ ↦ by
      simp [e, Sym2.map_map, Function.comp_def])

/-- The class of a tree on `Fin n` with a distinguished edge is the class of that
representative. -/
theorem edgeRootedTrees.mk_eq_mk_quot {n : ℕ}
    (p : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet}) :
    edgeRootedTrees.mk p.val.1 p.val.2 p.property.1 p.property.2 = ⟨n, Quot.mk _ p⟩ :=
  ((quot_eq_edgeRootedTrees_mk_iff p.property.1 p.property.2 p.property.1 p.property.2).2
    ⟨Iso.refl, congrFun Sym2.map_id _⟩).symm

/-- Every class of edge-rooted trees is the class of a tree on `Fin n` with a distinguished edge for
some `n`. -/
theorem edgeRootedTrees.exists_mk_eq (t : edgeRootedTrees.Carrier) :
    ∃ n, ∃ p : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet},
      edgeRootedTrees.mk p.val.1 p.val.2 p.property.1 p.property.2 = t := by
  obtain ⟨n, ⟨p⟩⟩ := t
  exact ⟨n, p, edgeRootedTrees.mk_eq_mk_quot p⟩

/-- The isomorphism class of a finite tree `G` with a distinguished edge, oriented from `a` to
`b`. -/
noncomputable def arcRootedTrees.mk (G : SimpleGraph V) (a b : V) (hG : G.IsTree)
    (hab : G.Adj a b) : arcRootedTrees.Carrier :=
  ⟨Nat.card V, Quot.mk _
    ⟨(G.map (Finite.equivFin V), Finite.equivFin V a, Finite.equivFin V b),
      (Iso.map (Finite.equivFin V) G).isTree_iff.1 hG,
      (Iso.map (Finite.equivFin V) G).map_adj_iff.2 hab⟩⟩

/-- The size of the class of a finite tree with a distinguished oriented edge is the number of its
vertices. -/
@[simp]
theorem arcRootedTrees.size_mk (G : SimpleGraph V) (a b : V) (hG : G.IsTree) (hab : G.Adj a b) :
    arcRootedTrees.size (arcRootedTrees.mk G a b hG hab) = Nat.card V :=
  (rfl)

private theorem quot_eq_arcRootedTrees_mk_iff {n : ℕ} {K : SimpleGraph (Fin n)} (hK : K.IsTree)
    {k l : Fin n} (hkl : K.Adj k l) (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    (⟨n, Quot.mk _ ⟨(K, k, l), hK, hkl⟩⟩ : arcRootedTrees.Carrier) =
      arcRootedTrees.mk G a b hG hab ↔ ∃ φ : K ≃g G, φ k = a ∧ φ l = b := by
  let e := Iso.map (Finite.equivFin V) G
  -- the right-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `arcRootedTrees.mk`,
  -- and `ArcRootedTreeRel` is by definition the existence of an isomorphism
  refine (sigmaMk_quotMk_eq_iff equivalence_arcRootedTreeRel).trans ⟨?_, fun ⟨φ, h, h'⟩ ↦ ?_⟩
  · rintro ⟨rfl, φ, h, h'⟩
    exact ⟨φ.trans e.symm, by simp [e, h], by simp [e, h']⟩
  · obtain rfl : n = Nat.card V := by simpa using Nat.card_congr φ.toEquiv
    exact ⟨rfl, φ.trans e, by simp [e, h], by simp [e, h']⟩

/-- Two finite trees with a distinguished oriented edge determine the same isomorphism class exactly
when there is a graph isomorphism between them that sends source to source and target to target. -/
theorem arcRootedTrees.mk_eq_mk_iff {a b : V} {c d : W} {hG : G.IsTree} {hH : H.IsTree}
    {hab : G.Adj a b} {hcd : H.Adj c d} :
    arcRootedTrees.mk G a b hG hab = arcRootedTrees.mk H c d hH hcd ↔
      ∃ φ : G ≃g H, φ a = c ∧ φ b = d := by
  let e := Iso.map (Finite.equivFin V) G
  -- the left-hand side is `⟨Nat.card V, Quot.mk _ _⟩` by the definition of `arcRootedTrees.mk`
  exact (quot_eq_arcRootedTrees_mk_iff (e.isTree_iff.1 hG) (e.map_adj_iff.2 hab) hH hcd).trans
    ((RelIso.relIsoCongr e.symm (.refl _)).exists_congr fun φ ↦ by simp [e])

/-- The class of a tree on `Fin n` with a distinguished oriented edge is the class of that
representative. -/
theorem arcRootedTrees.mk_eq_mk_quot {n : ℕ}
    (p : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}) :
    arcRootedTrees.mk p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2 = ⟨n, Quot.mk _ p⟩ :=
  ((quot_eq_arcRootedTrees_mk_iff p.property.1 p.property.2 p.property.1 p.property.2).2
    ⟨Iso.refl, rfl, rfl⟩).symm

/-- Every class of arc-rooted trees is the class of a tree on `Fin n` with a distinguished oriented
edge for some `n`. -/
theorem arcRootedTrees.exists_mk_eq (t : arcRootedTrees.Carrier) :
    ∃ n, ∃ p : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2},
      arcRootedTrees.mk p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2 = t := by
  obtain ⟨n, ⟨p⟩⟩ := t
  exact ⟨n, p, arcRootedTrees.mk_eq_mk_quot p⟩

/-- Two trees with distinguished edges `ab` and `cd` give the same edge-rooted tree exactly when the
arc-rooted tree with the edge oriented from `a` to `b` is that with the edge oriented from `c` to
`d` or that with the edge oriented from `d` to `c`. -/
theorem edgeRootedTrees.mk_eq_mk_iff_arcRootedTrees_mk_eq {hG : G.IsTree} {hH : H.IsTree} {a b : V}
    {c d : W} (hab : G.Adj a b) (hcd : H.Adj c d) :
    edgeRootedTrees.mk G s(a, b) hG (G.mem_edgeSet.2 hab) =
        edgeRootedTrees.mk H s(c, d) hH (H.mem_edgeSet.2 hcd) ↔
      arcRootedTrees.mk G a b hG hab = arcRootedTrees.mk H c d hH hcd ∨
        arcRootedTrees.mk G a b hG hab = arcRootedTrees.mk H d c hH hcd.symm := by
  simp only [edgeRootedTrees.mk_eq_mk_iff, arcRootedTrees.mk_eq_mk_iff, Sym2.map_mk, Sym2.eq_iff,
    exists_or]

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
