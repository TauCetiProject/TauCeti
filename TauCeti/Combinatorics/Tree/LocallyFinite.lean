/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Combinatorics.Tree.Address
import Mathlib.Data.ENat.BigOperators
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.List.Forall2
import TauCeti.Data.Set.Card
import TauCeti.Order.KonigLemma
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.List

/-!
# Locally finite plane trees

A locally finite plane tree is described in the Ulam–Harris way by its degree function
`d : List ℕ → ℕ`. Vertices are words of positive integers: the root is `[]` and the children of
the vertex `u` are `u ++ [j]` for `1 ≤ j ≤ d u`. The degree function is *canonical*
(`TauCeti.IsCanonical`) when `d (u ++ [j]) = 0` unless `1 ≤ j ≤ d u`; the canonical degree
functions are the type `TauCeti.LocallyFiniteTree`. This is the encoding of Neveu (1986, §2)
and of Janson (2012, (6.5)), restricted to finite degrees.

These trees, with the topology of pointwise convergence of degrees, are the state space of the
Bienaymé–Galton–Watson tree: an independent number of children at every address, pruned to the
vertices that are actually reached, is a random locally finite tree.

The rules for addresses and pruning are those of `TauCeti.Combinatorics.Tree.Address`, where degrees
may be infinite, read through the inclusion of `ℕ` in `ℕ∞` (`TauCeti.isExtendedAddress_natCast`,
`TauCeti.isExtendedCanonical_natCast`, `TauCeti.val_extendedPrune_natCast`).

## Main definitions

* `TauCeti.IsAddress d u`: every letter `j` of `u` lies between `1` and the degree of the prefix
  before it.
* `TauCeti.prune d`: the canonical degree function that agrees with `d` on the addresses of `d`
  and vanishes elsewhere (Neveu's map from offspring fields to trees).
* `TauCeti.LocallyFiniteTree.IsVertex`, `rootDegree`, `child`, `vertexCount`, `IsFinite` and
  `generationSize`.

## Main statements

* `TauCeti.isAddress_append`: the vertex set is prefix-closed, and `u ++ [j]` is a vertex exactly
  when `u` is one and `1 ≤ j ≤ d u` (`TauCeti.isAddress_append_singleton`).
* `TauCeti.isAddress_iff_of_forall_prefix_eq`: whether `u` is an address is determined by the
  degrees at the addresses among its proper prefixes.
* `TauCeti.isAddress_prune` and `TauCeti.prune_eq_self`: `prune` preserves addresses and is the
  identity on canonical degree functions.
* `TauCeti.prune_eq_prune_iff`: two degree functions have the same pruning exactly when they agree
  on the addresses of the first one.
* `TauCeti.LocallyFiniteTree.val_foldl_child_apply` and
  `TauCeti.LocallyFiniteTree.isVertex_append_iff_foldl_child`: the degrees and the vertices of the
  subtree `u.foldl child T` at the address `u`.
* `TauCeti.LocallyFiniteTree.exists_eq_append_singleton_iff`: a vertex `y` other than the root is a
  child of its parent `y.dropLast` and of no other vertex.
* `TauCeti.LocallyFiniteTree.rootDegree_eq_and_forall_child_mem_iff`: the root has `r` children
  with subtrees in given sets exactly when the list of these subtrees is entrywise in the list of
  the sets.
* `TauCeti.LocallyFiniteTree.finsum_ite_exists_eq_append_singleton` and
  `TauCeti.LocallyFiniteTree.tsum_tsum_ite_exists_eq_append_singleton`: sums over the children of
  one vertex, and over all pairs of a vertex and a child.
* `TauCeti.LocallyFiniteTree.val_eq_of_forall_prefix_val_eq`: the degree at an address is
  determined by the degrees at the vertices among its prefixes.
* `TauCeti.LocallyFiniteTree.finite_setOf_isVertex_length`: every generation is finite.
* `TauCeti.LocallyFiniteTree.generationSize_succ`: the generation sizes satisfy the branching
  recursion over the children of the root.
* `TauCeti.LocallyFiniteTree.generationSize_succ_eq_sum_val`: the size of generation `n + 1` is
  the sum of the degrees of the vertices of generation `n`.
* `TauCeti.LocallyFiniteTree.generationSize_prune_comp_length`: the generation sizes of a tree whose
  degrees depend only on the depth are the products of these degrees.
* `TauCeti.LocallyFiniteTree.isFinite_iff_exists_generationSize_eq_zero`: a tree is finite
  exactly when some generation is empty.
* `TauCeti.LocallyFiniteTree.vertexCount_eq_tsum_generationSize`: the number of vertices is the
  sum of the generation sizes.
* The space of locally finite plane trees is Polish (Abraham–Delmas, Lemma 2.1).
* `TauCeti.LocallyFiniteTree.tendsto_nhds_iff_val`: convergence along an arbitrary filter is
  coordinatewise eventual agreement of the degree functions. The degree at a fixed address, the
  number of children of the root and the subtree at a fixed address are continuous functions of the
  tree (`List.continuous_val_apply`, `TauCeti.LocallyFiniteTree.continuous_rootDegree`,
  `TauCeti.LocallyFiniteTree.continuous_child`, `List.continuous_foldl_child`).
* `TauCeti.LocallyFiniteTree.noncompactSpace`: the space of locally finite plane trees is not
  compact, since the number of children of the root is unbounded.
* `TauCeti.measurable_prune`: for the σ-algebras induced by the product σ-algebra on
  `List ℕ → ℕ`, pruning is measurable, since whether `u` is an address of `d` depends only on the
  values of `d` at the strict prefixes of `u` (`TauCeti.measurableSet_setOf_isAddress`); the
  number of children of the root and the subtrees at the children of the root are measurable
  (`TauCeti.LocallyFiniteTree.measurable_rootDegree`, `TauCeti.LocallyFiniteTree.measurable_child`).

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), 103–252.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.1: Lemma 2.1, and the sentence before it for the non-compactness.
* I. Kortchemski, *random-trees-lean* v1.0.1, `BGW/LocallyFinite/Topology.lean`, for the reduction
  of convergence in the subtype topology to coordinatewise convergence, and for the continuity of
  the degree at a fixed address, of the root degree and of the subtrees at the children of the root.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- A degree function `d : List ℕ → ℕ` is canonical when a word that is not a child of a vertex
has no children: `d (u ++ [j]) = 0` unless `1 ≤ j ≤ d u`. -/
def IsCanonical (d : List ℕ → ℕ) : Prop :=
  ∀ (u : List ℕ) (j : ℕ), ¬(1 ≤ j ∧ j ≤ d u) → d (u ++ [j]) = 0

/-- Unfolding `TauCeti.IsCanonical`. -/
theorem isCanonical_iff {d : List ℕ → ℕ} :
    IsCanonical d ↔ ∀ (u : List ℕ) (j : ℕ), ¬(1 ≤ j ∧ j ≤ d u) → d (u ++ [j]) = 0 := by
  rw [IsCanonical]

/-- A natural-valued degree function is canonical as one with values in `ℕ∞` exactly when it is
canonical. -/
@[simp] theorem isExtendedCanonical_natCast {d : List ℕ → ℕ} :
    IsExtendedCanonical (fun v ↦ (d v : ℕ∞)) ↔ IsCanonical d := by
  simp [isExtendedCanonical_iff, isCanonical_iff]

/-- Locally finite plane trees, as canonical Ulam–Harris degree functions. The vertex `u` has the
children `u ++ [j]`, `1 ≤ j ≤ d u`, and `d` vanishes off the vertices. The topology is that of
pointwise convergence of degrees, each `ℕ` being discrete (the local topology). -/
abbrev LocallyFiniteTree : Type := {d : List ℕ → ℕ // IsCanonical d}

/-- `u` is the address of a vertex for the degree function `d`: every letter `j` of `u` lies
between `1` and the degree of the prefix before it. -/
def IsAddress (d : List ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ d [] ∧ IsAddress (fun v ↦ d (j :: v)) u

/-- The root `[]` is an address of every degree function. -/
@[simp] theorem isAddress_nil (d : List ℕ → ℕ) : IsAddress d [] := by
  rw [IsAddress]
  trivial

/-- `j :: u` is an address of `d` when `1 ≤ j ≤ d []` and `u` is an address of the degree
function of the subtree at `[j]`. -/
@[simp] theorem isAddress_cons (d : List ℕ → ℕ) (j : ℕ) (u : List ℕ) :
    IsAddress d (j :: u) ↔ 1 ≤ j ∧ j ≤ d [] ∧ IsAddress (fun v ↦ d (j :: v)) u := by
  rw [IsAddress]

/-- A natural-valued degree function has the same addresses as the one with values in `ℕ∞` obtained
by casting. -/
@[simp] theorem isExtendedAddress_natCast {d : List ℕ → ℕ} {u : List ℕ} :
    IsExtendedAddress (fun v ↦ (d v : ℕ∞)) u ↔ IsAddress d u := by
  induction u generalizing d with
  | nil => simp
  | cons j u ih => simp only [isExtendedAddress_cons, isAddress_cons, Nat.cast_le, ih]

instance (d : List ℕ → ℕ) (u : List ℕ) : Decidable (IsAddress d u) :=
  decidable_of_iff _ isExtendedAddress_natCast

/-- `u ++ v` is an address of `d` exactly when `u` is an address of `d` and `v` is an address of
the degree function of the subtree at `u`. -/
theorem isAddress_append (d : List ℕ → ℕ) (u v : List ℕ) :
    IsAddress d (u ++ v) ↔ IsAddress d u ∧ IsAddress (fun w ↦ d (u ++ w)) v := by
  simpa only [isExtendedAddress_natCast] using
    isExtendedAddress_append (fun w ↦ (d w : ℕ∞)) u v

/-- The addresses of a degree function are closed under taking prefixes. -/
theorem IsAddress.of_append {d : List ℕ → ℕ} {u v : List ℕ} (h : IsAddress d (u ++ v)) :
    IsAddress d u :=
  ((isAddress_append d u v).1 h).1

/-- `u ++ [j]` is an address of `d` exactly when `u` is one and `1 ≤ j ≤ d u`: the last letter is
checked against the degree of the prefix before it. -/
@[simp] theorem isAddress_append_singleton (d : List ℕ → ℕ) (u : List ℕ) (j : ℕ) :
    IsAddress d (u ++ [j]) ↔ IsAddress d u ∧ 1 ≤ j ∧ j ≤ d u := by
  simp [isAddress_append]

/-- The addresses of the constant degree function `b` are the words with letters in `1, …, b`. -/
@[simp] theorem isAddress_const {b : ℕ} {u : List ℕ} :
    IsAddress (fun _ ↦ b) u ↔ ∀ j ∈ u, 1 ≤ j ∧ j ≤ b := by
  induction u with
  | nil => simp
  | cons j u ih => simp [ih, and_assoc]

/-- If `d` has the value of `d'` at every address of `d'` that is a proper prefix of `u`, then `u`
is an address of both degree functions or of neither. -/
theorem isAddress_iff_of_forall_prefix_eq {d d' : List ℕ → ℕ} {u : List ℕ}
    (h : ∀ v, v <+: u → v ≠ u → IsAddress d' v → d v = d' v) : IsAddress d u ↔ IsAddress d' u := by
  simpa only [isExtendedAddress_natCast] using
    isExtendedAddress_iff_of_forall_prefix_eq (d := fun v ↦ (d v : ℕ∞)) (d' := fun v ↦ (d' v : ℕ∞))
      fun v hv hne hd ↦ congrArg _ (h v hv hne (isExtendedAddress_natCast.1 hd))

/-- A canonical degree function vanishes off its addresses. -/
theorem IsCanonical.eq_zero_of_not_isAddress {d : List ℕ → ℕ} (hd : IsCanonical d) {u : List ℕ}
    (hu : ¬IsAddress d u) : d u = 0 := by
  exact_mod_cast (isExtendedCanonical_natCast.2 hd).eq_zero_of_not_isExtendedAddress
    (mt isExtendedAddress_natCast.1 hu)

/-- Keeping the values of `d` on its addresses and setting it to `0` elsewhere gives a canonical
degree function. -/
theorem isCanonical_ite_isAddress (d : List ℕ → ℕ) :
    IsCanonical (fun u ↦ if IsAddress d u then d u else 0) := by
  rw [← isExtendedCanonical_natCast]
  simpa only [isExtendedAddress_natCast, Nat.cast_ite, Nat.cast_zero] using
    isExtendedCanonical_ite_isExtendedAddress fun u ↦ (d u : ℕ∞)

/-- The tree of the addresses of `d`, with the degrees that `d` gives them: the canonical degree
function that agrees with `d` on the addresses of `d` and vanishes elsewhere. Applied to an
independent offspring number at every address, this is Neveu's construction of the
Bienaymé–Galton–Watson tree. -/
def prune (d : List ℕ → ℕ) : LocallyFiniteTree :=
  ⟨fun u ↦ if IsAddress d u then d u else 0, isCanonical_ite_isAddress d⟩

/-- The degrees of `prune d` are those of `d` on the addresses of `d`, and `0` elsewhere. -/
@[simp] theorem val_prune_apply (d : List ℕ → ℕ) (u : List ℕ) :
    (prune d).val u = if IsAddress d u then d u else 0 := by
  rw [prune]

/-- Pruning a natural-valued degree function as one with values in `ℕ∞` gives the degrees of
`prune d`. -/
theorem val_extendedPrune_natCast (d : List ℕ → ℕ) :
    (extendedPrune fun u ↦ (d u : ℕ∞)).val = fun u ↦ ((prune d).val u : ℕ∞) := by
  funext u
  simp only [val_extendedPrune_apply, val_prune_apply, isExtendedAddress_natCast, Nat.cast_ite,
    Nat.cast_zero]

/-- `prune d` has the same addresses as `d`. -/
@[simp] theorem isAddress_prune (d : List ℕ → ℕ) (u : List ℕ) :
    IsAddress (prune d).val u ↔ IsAddress d u := by
  rw [← isExtendedAddress_natCast, ← val_extendedPrune_natCast, isExtendedAddress_extendedPrune,
    isExtendedAddress_natCast]

/-- `prune` is the identity on canonical degree functions. -/
@[simp] theorem IsCanonical.val_prune {d : List ℕ → ℕ} (hd : IsCanonical d) :
    (prune d).val = d := by
  funext u
  simpa only [val_extendedPrune_natCast, Nat.cast_inj] using
    congrFun (isExtendedCanonical_natCast.2 hd).val_extendedPrune u

/-- Pruning a locally finite tree gives it back. -/
@[simp] theorem prune_eq_self (T : LocallyFiniteTree) : prune T.val = T :=
  Subtype.ext T.property.val_prune

/-- Two degree functions give the same tree exactly when they agree on the addresses of the first
one. They then have the same addresses. -/
theorem prune_eq_prune_iff {d d' : List ℕ → ℕ} :
    prune d = prune d' ↔ ∀ u, IsAddress d u → d u = d' u := by
  have h := extendedPrune_eq_extendedPrune_iff (d := fun u ↦ (d u : ℕ∞)) (d' := fun u ↦ (d' u : ℕ∞))
  simpa only [Subtype.ext_iff, val_extendedPrune_natCast, funext_iff, isExtendedAddress_natCast,
    Nat.cast_inj] using h

/-- Being an address of `d` is a measurable condition on `d`: it constrains only the values of `d`
at the strict prefixes of the address. -/
theorem measurableSet_setOf_isAddress (u : List ℕ) :
    MeasurableSet {d : List ℕ → ℕ | IsAddress d u} := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih =>
    simp only [isAddress_append_singleton]
    exact ih.inter (measurableSet_setOfPred.2
      ((measurable_from_top (f := fun k : ℕ ↦ 1 ≤ j ∧ j ≤ k)).comp (measurable_pi_apply u)))

/-- Pruning a degree function to the tree of its addresses is measurable. -/
@[fun_prop]
theorem measurable_prune : Measurable prune := by
  have hval : (fun d ↦ (prune d).val) = fun d u ↦ if IsAddress d u then d u else 0 :=
    funext fun d ↦ funext (val_prune_apply d)
  have h : Measurable fun d ↦ (prune d).val := by
    rw [hval]
    exact measurable_pi_iff.2 fun u ↦
      (measurable_pi_apply u).ite (measurableSet_setOf_isAddress u) measurable_const
  exact h.subtype_mk

/-- The set of canonical degree functions is closed for the topology of pointwise convergence:
each condition `d (u ++ [j]) = 0` for `j ∉ [1, d u]` involves two coordinates only. -/
theorem isClosed_setOf_isCanonical : IsClosed {d : List ℕ → ℕ | IsCanonical d} := by
  simp only [isCanonical_iff, Set.ofPred_forall]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun j ↦
    IsClosed.preimage (f := fun d : List ℕ → ℕ ↦ (d u, d (u ++ [j])))
      (t := {p : ℕ × ℕ | ¬(1 ≤ j ∧ j ≤ p.1) → p.2 = 0}) (by fun_prop) (isClosed_discrete _)

namespace LocallyFiniteTree

/-- The space of locally finite plane trees with the local topology is Polish: it is a closed
subset of the countable product `List ℕ → ℕ` of discrete spaces. -/
instance polishSpace : PolishSpace LocallyFiniteTree :=
  isClosed_setOf_isCanonical.polishSpace

/-- The degree at a fixed address is a continuous function of the tree. -/
@[continuity, fun_prop]
theorem _root_.List.continuous_val_apply (u : List ℕ) :
    Continuous fun T : LocallyFiniteTree ↦ T.val u :=
  (continuous_apply u).comp continuous_subtypeVal

open Filter in
open scoped Topology in
/-- Convergence for the local topology is coordinatewise eventual agreement of the degree
functions. -/
theorem tendsto_nhds_iff_val {ι : Type*} {l : Filter ι} {T : ι → LocallyFiniteTree}
    {S : LocallyFiniteTree} :
    Tendsto T l (𝓝 S) ↔ ∀ u, ∀ᶠ i in l, (T i).val u = S.val u := by
  simp only [tendsto_subtype_rng, tendsto_pi_nhds, nhds_discrete, tendsto_pure]

variable (T : LocallyFiniteTree)

/-- The vertices of a locally finite tree: the addresses of its degree function. -/
def IsVertex (u : List ℕ) : Prop := IsAddress T.val u

instance (u : List ℕ) : Decidable (T.IsVertex u) :=
  inferInstanceAs (Decidable (IsAddress T.val u))

/-- The number of children of the root. -/
def rootDegree : ℕ := T.val []

/-- The subtree rooted at the child `[j]` of the root; its degree function is zero when `[j]` is
not a vertex, so that it is then the one-vertex tree. -/
def child (j : ℕ) : LocallyFiniteTree :=
  ⟨fun u ↦ T.val (j :: u), fun u k hk ↦ T.property (j :: u) k hk⟩

/-- The number of vertices, in `ℕ∞`. -/
noncomputable def vertexCount : ℕ∞ := {u : List ℕ | T.IsVertex u}.encard

/-- The tree has finitely many vertices. -/
def IsFinite : Prop := {u : List ℕ | T.IsVertex u}.Finite

/-- The number of vertices at depth `n`. -/
noncomputable def generationSize (n : ℕ) : ℕ :=
  {u : List ℕ | T.IsVertex u ∧ u.length = n}.ncard

variable {T}

/-- Unfolding `TauCeti.LocallyFiniteTree.IsVertex`. -/
theorem isVertex_iff {u : List ℕ} : T.IsVertex u ↔ IsAddress T.val u := by
  rw [IsVertex]

/-- Unfolding `TauCeti.LocallyFiniteTree.vertexCount`. -/
theorem vertexCount_eq_encard : T.vertexCount = {u : List ℕ | T.IsVertex u}.encard := by
  rw [vertexCount]

/-- Unfolding `TauCeti.LocallyFiniteTree.IsFinite`. -/
theorem isFinite_iff : T.IsFinite ↔ {u : List ℕ | T.IsVertex u}.Finite := by
  rw [IsFinite]

/-- Unfolding `TauCeti.LocallyFiniteTree.generationSize`. -/
theorem generationSize_eq_ncard (n : ℕ) :
    T.generationSize n = {u : List ℕ | T.IsVertex u ∧ u.length = n}.ncard := by
  rw [generationSize]

/-- The degree of the root is the value of the degree function at `[]`. -/
theorem rootDegree_eq : T.rootDegree = T.val [] := by
  rw [rootDegree]

/-- The number of children of the root is a continuous function of the tree. -/
@[continuity, fun_prop]
theorem continuous_rootDegree : Continuous rootDegree :=
  (List.continuous_val_apply []).congr fun _ ↦ rootDegree_eq.symm

/-- The number of children of the root is a measurable function of the tree. -/
@[fun_prop]
theorem measurable_rootDegree : Measurable rootDegree := by
  have h : rootDegree = fun T : LocallyFiniteTree ↦ T.val [] := funext fun T ↦ T.rootDegree_eq
  rw [h]
  exact (measurable_pi_apply []).comp measurable_subtypeVal

/-- The degree function of the subtree at `[j]` is that of the tree on the words beginning with
`j`. -/
@[simp] theorem val_child_apply (j : ℕ) (u : List ℕ) : (T.child j).val u = T.val (j :: u) := by
  rw [child]

/-- The root degree of the subtree at `[j]` is the degree of the vertex `[j]`. -/
@[simp] theorem rootDegree_child (j : ℕ) : (T.child j).rootDegree = T.val [j] := by
  rw [rootDegree_eq, val_child_apply]

/-- The root of `T` has `r` children whose subtrees lie in the sets `S 0, …, S (r - 1)` exactly when
the list of these subtrees is entrywise in the list of the sets. -/
theorem rootDegree_eq_and_forall_child_mem_iff {r : ℕ} {S : Fin r → Set LocallyFiniteTree} :
    (T.rootDegree = r ∧ ∀ l : Fin r, T.child ((l : ℕ) + 1) ∈ S l) ↔
      List.Forall₂ (· ∈ ·) (List.ofFn fun l : Fin T.rootDegree ↦ T.child ((l : ℕ) + 1))
        (List.ofFn S) := by
  constructor
  · rintro ⟨rfl, h⟩
    exact List.forall₂_ofFn_left_iff.2 ⟨S, h, rfl⟩
  · intro h
    obtain rfl : T.rootDegree = r := by simpa using h.length_eq
    obtain ⟨g, hg, hSg⟩ := List.forall₂_ofFn_left_iff.1 h
    exact ⟨rfl, List.ofFn_injective hSg ▸ hg⟩

/-- The subtree at `[j]` is a continuous function of the tree, for the local topology on both sides.
When `[j]` is not a vertex, it is the one-vertex tree. -/
@[continuity, fun_prop]
theorem continuous_child (j : ℕ) : Continuous fun T : LocallyFiniteTree ↦ T.child j := by
  refine continuous_induced_rng.2 (continuous_pi fun u ↦ ?_)
  simpa using (j :: u).continuous_val_apply

/-- The subtree at a fixed child `[j]` of the root is a measurable function of the tree: its
degree at `u` is the degree of the tree at `j :: u`. -/
@[fun_prop]
theorem measurable_child (j : ℕ) : Measurable fun T : LocallyFiniteTree ↦ T.child j := by
  refine Measurable.subtype_mk (f := fun T : LocallyFiniteTree ↦ fun u ↦ T.val (j :: u)) ?_
  exact Measurable.of_eval fun u ↦ (measurable_pi_apply (j :: u)).comp measurable_subtypeVal

/-- The root is a vertex. -/
@[simp] theorem isVertex_nil : T.IsVertex [] := by
  simp [isVertex_iff]

/-- The vertex set is prefix-closed. -/
theorem IsVertex.of_append {u v : List ℕ} (h : T.IsVertex (u ++ v)) : T.IsVertex u :=
  IsAddress.of_append (isVertex_iff.1 h)

/-- A prefix of a vertex is a vertex. -/
theorem IsVertex.of_prefix {u v : List ℕ} (huv : u <+: v) (hv : T.IsVertex v) : T.IsVertex u := by
  obtain ⟨w, rfl⟩ := huv
  exact hv.of_append

/-- The parent `u.dropLast` of a vertex `u` is a vertex; for the root, `[].dropLast = []`. -/
theorem IsVertex.dropLast {u : List ℕ} (hu : T.IsVertex u) : T.IsVertex u.dropLast :=
  hu.of_prefix (List.dropLast_prefix u)

/-- A vertex `y` other than the root is a child of exactly one vertex, its parent `y.dropLast`. -/
theorem exists_eq_append_singleton_iff {x y : {u // T.IsVertex u}} (hy : y.val ≠ []) :
    (∃ j, y.val = x.val ++ [j]) ↔ x = ⟨y.val.dropLast, y.property.dropLast⟩ := by
  simp only [Subtype.ext_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ by rw [hj, List.dropLast_concat], fun h ↦ ⟨y.val.getLast hy, ?_⟩⟩
  rw [h, List.dropLast_append_getLast hy]

/-- `u ++ [j]` is a vertex exactly when `u` is one and `1 ≤ j ≤ T.val u`. -/
@[simp] theorem isVertex_append_singleton {u : List ℕ} {j : ℕ} :
    T.IsVertex (u ++ [j]) ↔ T.IsVertex u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  simp only [isVertex_iff, isAddress_append_singleton]

/-- `j :: u` is a vertex exactly when `[j]` is a child of the root and `u` is a vertex of the
subtree at `[j]`. -/
@[simp] theorem isVertex_cons {j : ℕ} {u : List ℕ} :
    T.IsVertex (j :: u) ↔ 1 ≤ j ∧ j ≤ T.rootDegree ∧ (T.child j).IsVertex u := by
  have h : (T.child j).val = fun v ↦ T.val (j :: v) := funext (val_child_apply j)
  rw [isVertex_iff, isAddress_cons, rootDegree_eq, isVertex_iff, h]

/-- `[j]` is a vertex exactly when it is a child of the root: `1 ≤ j ≤ T.rootDegree`. -/
theorem isVertex_singleton {j : ℕ} : T.IsVertex [j] ↔ 1 ≤ j ∧ j ≤ T.rootDegree := by
  simp

/-- The degree function vanishes off the vertices. -/
theorem val_eq_zero_of_not_isVertex {u : List ℕ} (hu : ¬T.IsVertex u) : T.val u = 0 :=
  T.property.eq_zero_of_not_isAddress hu

/-- A word with a positive degree is a vertex. -/
theorem isVertex_of_val_ne_zero {u : List ℕ} (hu : T.val u ≠ 0) : T.IsVertex u :=
  not_not.1 fun h ↦ hu (val_eq_zero_of_not_isVertex h)

/-- The index `0` is never a child: `u ++ [0]` is not a vertex. -/
theorem not_isVertex_append_zero (u : List ℕ) : ¬T.IsVertex (u ++ [0]) := by
  simp

/-- The vertices of `prune d` are the addresses of `d`. -/
@[simp] theorem isVertex_prune {d : List ℕ → ℕ} {u : List ℕ} :
    (prune d).IsVertex u ↔ IsAddress d u := by
  rw [isVertex_iff, isAddress_prune]

/-- The root of `prune d` has the degree `d []`. -/
@[simp] theorem rootDegree_prune (d : List ℕ → ℕ) : (prune d).rootDegree = d [] := by
  simp [rootDegree_eq]

/-- The space of locally finite plane trees is not compact: the number of children of the root is
continuous and takes every value. -/
instance noncompactSpace : NoncompactSpace LocallyFiniteTree :=
  not_compactSpace_iff.1 fun _ ↦ not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℕ)
    (Function.Surjective.compactSpace continuous_rootDegree fun n ↦ ⟨prune fun _ ↦ n, by simp⟩)

/-- The subtree of `prune d` at a child `[j]` of the root is the pruning of the degree function
of the subtree of `d` at `[j]`. -/
theorem child_prune {d : List ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j ∧ j ≤ d []) :
    (prune d).child j = prune fun v ↦ d (j :: v) := by
  ext u
  simp [hj]

/-! ### Subtrees at an address

The subtree of `T` rooted at the address `u` is obtained by descending from the root along the
letters of `u`: it is `u.foldl child T`. -/

/-- The degree function of the subtree at `u` is that of the tree on the words beginning with
`u`. -/
@[simp] theorem val_foldl_child_apply (T : LocallyFiniteTree) (u v : List ℕ) :
    (u.foldl child T).val v = T.val (u ++ v) := by
  induction u generalizing T with
  | nil => simp
  | cons j u ih => simp [ih]

/-- `u ++ v` is a vertex of `T` exactly when `u` is a vertex of `T` and `v` is a vertex of the
subtree at `u`. -/
theorem isVertex_append_iff_foldl_child {u v : List ℕ} :
    T.IsVertex (u ++ v) ↔ T.IsVertex u ∧ (u.foldl child T).IsVertex v := by
  have h : (u.foldl child T).val = fun w ↦ T.val (u ++ w) := funext (val_foldl_child_apply T u)
  rw [isVertex_iff, isVertex_iff, isVertex_iff, isAddress_append, h]

/-- A word has infinitely many descendants in `T` exactly when it is a vertex of `T` and the subtree
at this vertex is infinite. -/
theorem infinite_setOf_isVertex_append_iff {x : List ℕ} :
    {y | T.IsVertex (x ++ y)}.Infinite ↔ T.IsVertex x ∧ ¬(x.foldl child T).IsFinite := by
  rw [isFinite_iff, Set.not_finite]
  by_cases hx : T.IsVertex x <;> simp [isVertex_append_iff_foldl_child, hx]

/-- The subtree of `prune d` at an address `u` of `d` is the pruning of the degree function of the
subtree of `d` at `u`. -/
theorem foldl_child_prune {d : List ℕ → ℕ} {u : List ℕ} (hu : IsAddress d u) :
    u.foldl child (prune d) = prune fun v ↦ d (u ++ v) := by
  refine Subtype.ext (funext fun v ↦ ?_)
  simp [isAddress_append, hu]

/-- At an address that is not a vertex, the subtree has the zero degree function: it is the
one-vertex tree. -/
theorem val_foldl_child_eq_zero_of_not_isVertex {u : List ℕ} (hu : ¬T.IsVertex u) :
    (u.foldl child T).val = 0 := by
  funext v
  rw [val_foldl_child_apply, Pi.zero_apply]
  exact val_eq_zero_of_not_isVertex fun h ↦ hu h.of_append

/-- The subtree at a fixed address is a continuous function of the tree, for the local topology on
both sides. When the address is not a vertex, it is the one-vertex tree. -/
@[continuity, fun_prop]
theorem _root_.List.continuous_foldl_child (u : List ℕ) :
    Continuous fun T : LocallyFiniteTree ↦ u.foldl child T := by
  refine continuous_induced_rng.2 (continuous_pi fun v ↦ ?_)
  simpa using (u ++ v).continuous_val_apply

/-- The subtree at a fixed address is a measurable function of the tree. -/
@[fun_prop]
theorem _root_.List.measurable_foldl_child (u : List ℕ) :
    Measurable fun T : LocallyFiniteTree ↦ u.foldl child T := by
  have h : Measurable fun T : LocallyFiniteTree ↦ (u.foldl child T).val := by
    refine measurable_pi_iff.2 fun v ↦ ?_
    simp only [val_foldl_child_apply]
    exact (measurable_pi_apply (u ++ v)).comp measurable_subtypeVal
  exact h.subtype_mk

/-! ### Trees with the same degrees along an address -/

/-- If `S` has the degree of `T` at every vertex of `T` that is a proper prefix of `u`, then `u` is
a vertex of both trees or of neither. -/
theorem isVertex_iff_of_forall_prefix_val_eq {S : LocallyFiniteTree} {u : List ℕ}
    (h : ∀ v, v <+: u → v ≠ u → T.IsVertex v → S.val v = T.val v) :
    S.IsVertex u ↔ T.IsVertex u := by
  simp only [isVertex_iff] at h ⊢
  exact isAddress_iff_of_forall_prefix_eq h

/-- If `S` has the degree of `T` at every vertex of `T` that is a prefix of `u`, then `S` and `T`
have the same degree at `u`, whether or not `u` is a vertex. -/
theorem val_eq_of_forall_prefix_val_eq {S : LocallyFiniteTree} {u : List ℕ}
    (h : ∀ v, v <+: u → T.IsVertex v → S.val v = T.val v) : S.val u = T.val u := by
  by_cases hT : T.IsVertex u
  · exact h u List.prefix_rfl hT
  · rw [val_eq_zero_of_not_isVertex hT, val_eq_zero_of_not_isVertex
      (mt (isVertex_iff_of_forall_prefix_val_eq fun v hv _ ↦ h v hv).1 hT)]

/-! ### Generations -/

/-- Generations of different depths are disjoint. -/
private theorem pairwiseDisjoint_setOf_isVertex_length (T : LocallyFiniteTree) (s : Set ℕ) :
    s.PairwiseDisjoint fun n ↦ {u : List ℕ | T.IsVertex u ∧ u.length = n} :=
  fun _ _ _ _ hmn ↦ Set.disjoint_left.2 fun _ hu hu' ↦ hmn (hu.2.symm.trans hu'.2)

/-- The only vertex at depth `0` is the root. -/
theorem setOf_isVertex_length_zero : {u : List ℕ | T.IsVertex u ∧ u.length = 0} = {[]} := by
  ext u
  simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro rfl
    exact ⟨isVertex_nil, rfl⟩

/-- The vertices at depth `n + 1` are the vertices at depth `n` of the subtrees of the children
of the root, each prefixed by the index of its child. -/
theorem setOf_isVertex_length_succ (n : ℕ) :
    {u : List ℕ | T.IsVertex u ∧ u.length = n + 1} =
      ⋃ j ∈ Finset.Icc 1 T.rootDegree,
        (j :: ·) '' {v : List ℕ | (T.child j).IsVertex v ∧ v.length = n} := by
  ext u
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨hu, hlen⟩
    obtain ⟨j, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨h1, h2, hv⟩ := isVertex_cons.1 hu
    exact ⟨j, ⟨h1, h2⟩, v, ⟨hv, by simpa using hlen⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, v, ⟨hv, hlen⟩, rfl⟩
    exact ⟨isVertex_cons.2 ⟨h1, h2, hv⟩, by simp [hlen]⟩

/-- Every generation of a locally finite tree is finite. -/
theorem finite_setOf_isVertex_length (T : LocallyFiniteTree) (n : ℕ) :
    {u : List ℕ | T.IsVertex u ∧ u.length = n}.Finite := by
  induction n generalizing T with
  | zero =>
    rw [setOf_isVertex_length_zero]
    exact Set.finite_singleton _
  | succ n ih =>
    rw [setOf_isVertex_length_succ]
    exact (Finset.Icc 1 T.rootDegree).finite_toSet.biUnion fun j _ ↦ (ih (T.child j)).image _

/-- There are finitely many vertices of depth at most `n`. -/
theorem finite_setOf_isVertex_length_le (T : LocallyFiniteTree) (n : ℕ) :
    {u : List ℕ | T.IsVertex u ∧ u.length ≤ n}.Finite :=
  TauCeti.finite_length_le_of_finite_length (U := {u | T.IsVertex u}) fun m _ ↦
    T.finite_setOf_isVertex_length m

/-- The generation size counts the vertices at depth `n`, in `ℕ∞`. -/
theorem natCast_generationSize (n : ℕ) :
    (T.generationSize n : ℕ∞) = {u : List ℕ | T.IsVertex u ∧ u.length = n}.encard := by
  rw [generationSize, (finite_setOf_isVertex_length T n).cast_ncard_eq]

/-- The sum over the generation `n` of a function of the depth is the size of the generation times
the value at `n`. -/
theorem tsum_setOf_isVertex_length_comp_length {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ → M) (n : ℕ) :
    ∑' x : {x | T.IsVertex x ∧ x.length = n}, f (x : List ℕ).length = T.generationSize n • f n := by
  have := (finite_setOf_isVertex_length T n).to_subtype
  exact (tsum_congr fun x ↦ congrArg f x.property.2).trans (tsum_const_of_finite (f n))

/-- The root is the only vertex at depth `0`. -/
@[simp] theorem generationSize_zero : T.generationSize 0 = 1 := by
  rw [generationSize, setOf_isVertex_length_zero, Set.ncard_singleton]

/-- **Branching recursion for generation sizes.** The size of generation `n + 1` is the sum over
the children of the root of the sizes of generation `n` of their subtrees. -/
theorem generationSize_succ (n : ℕ) :
    T.generationSize (n + 1) =
      ∑ j ∈ Finset.Icc 1 T.rootDegree, (T.child j).generationSize n := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [natCast_generationSize, setOf_isVertex_length_succ, Nat.cast_sum, Finset.set_encard_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [natCast_generationSize, List.cons_injective.injOn.encard_image]
  · intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    exact hij (List.cons_eq_cons.1 hw).1.symm

/-- Generation `1` consists of the children of the root. -/
@[simp] theorem generationSize_one : T.generationSize 1 = T.rootDegree := by
  simp [generationSize_succ 0]

/-- A sum over the generation `n + 1` of `T` is the sum over the vertices `u` of the generation
`n` of the sums over the children `u ++ [j]` of `u`. -/
theorem sum_setOf_isVertex_length_succ_eq_sum_append {M : Type*} [AddCommMonoid M]
    (f : List ℕ → M) (n : ℕ) :
    ∑ w ∈ (T.finite_setOf_isVertex_length (n + 1)).toFinset, f w =
      ∑ u ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ j ∈ Finset.Icc 1 (T.val u), f (u ++ [j]) := by
  have h : (T.finite_setOf_isVertex_length (n + 1)).toFinset =
      (T.finite_setOf_isVertex_length n).toFinset.biUnion
        fun u ↦ (Finset.Icc 1 (T.val u)).image fun j ↦ u ++ [j] := by
    ext w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u j _ => simp; tauto
  rw [h, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_image fun i _ j _ hij ↦ by simpa using hij
  · intro u _ v _ huv
    refine Finset.disjoint_left.2 fun w hu hv ↦ huv ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hv
    exact (List.append_inj' hj rfl).1.symm

/-- The size of generation `n + 1` is the total number of children of the vertices of
generation `n`. -/
theorem generationSize_succ_eq_sum_val (n : ℕ) :
    T.generationSize (n + 1) = ∑ u ∈ (T.finite_setOf_isVertex_length n).toFinset, T.val u := by
  rw [generationSize, Set.ncard_eq_toFinset_card _ (T.finite_setOf_isVertex_length (n + 1)),
    Finset.card_eq_sum_ones, sum_setOf_isVertex_length_succ_eq_sum_append]
  simp

/-- A sum over the generation `n + 1` of `T` is the sum over the children `[j]` of the root of the
sums over the generation `n` of their subtrees. -/
theorem tsum_setOf_isVertex_length_succ (f : List ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' x : {x | T.IsVertex x ∧ x.length = n + 1}, f x =
      ∑ j ∈ Finset.Icc 1 T.rootDegree,
        ∑' u : {u | (T.child j).IsVertex u ∧ u.length = n}, f (j :: u) := by
  rw [setOf_isVertex_length_succ, tsum_biUnion_image_cons]

/-- A generation is empty exactly when its size is `0`. -/
theorem generationSize_eq_zero_iff {n : ℕ} :
    T.generationSize n = 0 ↔ ∀ u, T.IsVertex u → u.length ≠ n := by
  rw [generationSize, Set.ncard_eq_zero (finite_setOf_isVertex_length T n),
    Set.eq_empty_iff_forall_notMem]
  simp

/-- Once a generation is empty, every later generation is empty. -/
theorem generationSize_eq_zero_of_le {m n : ℕ} (hmn : m ≤ n) (hm : T.generationSize m = 0) :
    T.generationSize n = 0 := by
  rw [generationSize_eq_zero_iff] at hm ⊢
  intro u hu hlen
  refine hm (u.take m) (IsVertex.of_append (v := u.drop m) ?_) (by simp [hlen, hmn])
  rwa [List.take_append_drop]

/-- Generation `m + n` of a tree is empty exactly when generation `n` is empty in the subtree at
every vertex of depth `m`. -/
theorem generationSize_add_eq_zero_iff {m n : ℕ} :
    T.generationSize (m + n) = 0 ↔
      ∀ u, T.IsVertex u → u.length = m → (u.foldl child T).generationSize n = 0 := by
  simp only [generationSize_eq_zero_iff]
  refine ⟨fun h u hu hum v hv hvn ↦
    h (u ++ v) (isVertex_append_iff_foldl_child.2 ⟨hu, hv⟩) (by simp [hum, hvn]),
    fun h w hw hwl ↦ ?_⟩
  rw [← List.take_append_drop m w, isVertex_append_iff_foldl_child] at hw
  exact h _ hw.1 (by simp [hwl]) _ hw.2 (by simp [hwl])

/-- If generation `n` is empty, every vertex lies in one of the generations before it. -/
private theorem setOf_isVertex_eq_biUnion {n : ℕ} (hn : T.generationSize n = 0) :
    {u : List ℕ | T.IsVertex u} =
      ⋃ m ∈ Finset.range n, {u : List ℕ | T.IsVertex u ∧ u.length = m} := by
  ext u
  simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_iUnion, exists_prop]
  refine ⟨fun hu ↦ ⟨u.length, ?_, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
  by_contra hlt
  exact generationSize_eq_zero_iff.1 (generationSize_eq_zero_of_le (not_lt.1 hlt) hn) u hu rfl

/-- A locally finite tree is finite exactly when some generation is empty. -/
theorem isFinite_iff_exists_generationSize_eq_zero :
    T.IsFinite ↔ ∃ n, T.generationSize n = 0 := by
  constructor
  · intro h
    refine ⟨h.toFinset.sup List.length + 1, generationSize_eq_zero_iff.2 fun u hu hlen ↦ ?_⟩
    have : u.length ≤ h.toFinset.sup List.length :=
      Finset.le_sup (f := List.length) (h.mem_toFinset.2 hu)
    omega
  · rintro ⟨n, hn⟩
    rw [IsFinite, setOf_isVertex_eq_biUnion hn]
    exact (Finset.range n).finite_toSet.biUnion fun m _ ↦ finite_setOf_isVertex_length T m

/-- The number of vertices is finite exactly when the tree is finite. -/
theorem vertexCount_ne_top_iff : T.vertexCount ≠ ⊤ ↔ T.IsFinite := by
  rw [vertexCount, IsFinite, Set.encard_ne_top_iff]

/-- The number of vertices is the sum of the generation sizes. -/
theorem vertexCount_eq_tsum_generationSize :
    T.vertexCount = ∑' n, (T.generationSize n : ℕ∞) := by
  by_cases h : T.IsFinite
  · obtain ⟨N, hN⟩ := isFinite_iff_exists_generationSize_eq_zero.1 h
    rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        simp [generationSize_eq_zero_of_le (by simpa using hn) hN],
      vertexCount, setOf_isVertex_eq_biUnion hN,
      Finset.set_encard_biUnion _ (pairwiseDisjoint_setOf_isVertex_length T _)]
    simp_rw [natCast_generationSize]
  · have hpos : ∀ n, 1 ≤ T.generationSize n := fun n ↦
      Nat.one_le_iff_ne_zero.2 fun hn ↦ h (isFinite_iff_exists_generationSize_eq_zero.2 ⟨n, hn⟩)
    rw [vertexCount, Set.encard_eq_top_iff.2 h, eq_comm, ENat.eq_top_iff_forall_ge]
    intro N
    calc (N : ℕ∞) = ∑ _n ∈ Finset.range N, (1 : ℕ∞) := by simp
      _ ≤ ∑ n ∈ Finset.range N, (T.generationSize n : ℕ∞) :=
        Finset.sum_le_sum fun n _ ↦ Nat.one_le_cast.2 (hpos n)
      _ ≤ ∑' n, (T.generationSize n : ℕ∞) :=
        sum_le_tsum _

/-- A tree that has a vertex at depth `n` has more than `n` vertices. -/
theorem lt_vertexCount_of_generationSize_ne_zero {n : ℕ} (hn : T.generationSize n ≠ 0) :
    (n : ℕ∞) < T.vertexCount := by
  have hpos (m : ℕ) (hm : m ∈ Finset.range (n + 1)) : (1 : ℕ∞) ≤ T.generationSize m :=
    Nat.one_le_cast.2 <| Nat.one_le_iff_ne_zero.2 <|
      mt (generationSize_eq_zero_of_le (Finset.mem_range_succ_iff.1 hm)) hn
  calc (n : ℕ∞) < (n + 1 : ℕ) := Nat.cast_lt.2 n.lt_succ_self
    _ = ∑ _m ∈ Finset.range (n + 1), (1 : ℕ∞) := by simp
    _ ≤ ∑ m ∈ Finset.range (n + 1), (T.generationSize m : ℕ∞) := Finset.sum_le_sum hpos
    _ ≤ T.vertexCount := T.vertexCount_eq_tsum_generationSize ▸ sum_le_tsum _

/-- **Branching recursion for the number of vertices.** A tree has one vertex more than the
subtrees of the children of its root together. -/
theorem vertexCount_eq_one_add_sum :
    T.vertexCount = 1 + ∑ j ∈ Finset.Icc 1 T.rootDegree, (T.child j).vertexCount := by
  simp_rw [vertexCount_eq_tsum_generationSize]
  rw [tsum_eq_zero_add' CompleteLattice.summable, generationSize_zero, Nat.cast_one,
    ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp_rw [generationSize_succ, Nat.cast_sum]

/-- A tree has at least one vertex, its root. -/
theorem one_le_vertexCount : 1 ≤ T.vertexCount := by
  rw [vertexCount_eq_one_add_sum]
  exact le_self_add

/-! ### Sums over the children of a vertex -/

/-- A vertex has finitely many children. -/
theorem finite_setOf_exists_eq_append_singleton (x : {u // T.IsVertex u}) :
    {y : {u // T.IsVertex u} | ∃ j, y.val = x.val ++ [j]}.Finite := by
  refine ((T.finite_setOf_isVertex_length (x.val.length + 1)).preimage
    Subtype.val_injective.injOn).subset fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := hy
  exact ⟨y.property, by simp [hj]⟩

open scoped Classical in
/-- The sum of `f` over the children of a vertex `x` is the sum of `f (x ++ [j])` over
`1 ≤ j ≤ T.val x`. -/
theorem finsum_ite_exists_eq_append_singleton {M : Type*} [AddCommMonoid M] (f : List ℕ → M)
    (x : {u // T.IsVertex u}) :
    ∑ᶠ y : {u // T.IsVertex u}, (if ∃ j, y.val = x.val ++ [j] then f y.val else 0) =
      ∑ j ∈ Finset.Icc 1 (T.val x.val), f (x.val ++ [j]) := by
  let g (j : Finset.Icc 1 (T.val x.val)) : {u // T.IsVertex u} :=
    ⟨x.val ++ [j.val], isVertex_append_singleton.2 ⟨x.property, Finset.mem_Icc.1 j.property⟩⟩
  have hg : Function.Injective g := fun i j h ↦ Subtype.ext (by simpa [g] using h)
  rw [← finsum_comp_eq_of_injective hg, finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (Finset.Icc 1 (T.val x.val))]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
  · refine fun y hy ↦ ite_eq_right ?_
    rintro ⟨j, hj⟩
    have hv := y.property
    rw [hj, isVertex_append_singleton] at hv
    exact hy ⟨⟨j, Finset.mem_Icc.2 hv.2⟩, Subtype.ext hj.symm⟩

open scoped Classical in
/-- The sum of `k y` over all pairs of a vertex `x` and a child `y` of `x` is the sum of `k` over
the vertices other than the root. -/
theorem tsum_tsum_ite_exists_eq_append_singleton (k : List ℕ → ℝ≥0∞) :
    ∑' (x : {u // T.IsVertex u}) (y : {u // T.IsVertex u}),
      (if ∃ j, y.val = x.val ++ [j] then k y.val else 0) =
      ∑' y : {u // T.IsVertex u ∧ u ≠ []}, k y.val := by
  let e (y : {u // T.IsVertex u ∧ u ≠ []}) : {u // T.IsVertex u} := ⟨y.val, y.property.1⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (by simpa [e] using h)
  rw [tsum_comm, ← he.tsum_eq]
  · refine tsum_congr fun y ↦ ?_
    simp only [exists_eq_append_singleton_iff (y := e y) y.property.2, tsum_ite_eq, e]
  · refine fun y hy ↦ ⟨⟨y.val, y.property, fun h ↦ hy ?_⟩, rfl⟩
    simp [h]

/-! ### Trees with degrees depending only on the depth, and complete `b`-ary trees -/

/-- The subtrees of the children of the root of the complete `b`-ary tree `prune fun _ ↦ b` are
complete `b`-ary trees. -/
@[simp] theorem child_prune_const {b j : ℕ} (hj : 1 ≤ j ∧ j ≤ b) :
    (prune fun _ ↦ b).child j = prune fun _ ↦ b :=
  child_prune hj

/-- If every vertex of depth `i` has `f i` children, the generation `n` has `∏ f i` vertices, the
product over `i < n`. -/
theorem generationSize_prune_comp_length (f : ℕ → ℕ) (n : ℕ) :
    (prune fun u ↦ f u.length).generationSize n = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, generationSize_succ_eq_sum_val,
      generationSize_eq_ncard, Set.ncard_eq_toFinset_card _ (finite_setOf_isVertex_length _ n),
      ← smul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun u hu ↦ ?_
    obtain ⟨hv, rfl⟩ := (finite_setOf_isVertex_length _ n).mem_toFinset.1 hu
    simp [isVertex_prune.1 hv]

/-- The complete `b`-ary tree has `b ^ n` vertices in generation `n`. -/
@[simp] theorem generationSize_prune_const (b n : ℕ) :
    (prune fun _ ↦ b).generationSize n = b ^ n := by
  simpa using generationSize_prune_comp_length (fun _ ↦ b) n

/-- The complete `b`-ary tree is finite exactly when `b = 0`; for `b = 1` it is the ray. -/
@[simp] theorem isFinite_prune_const_iff {b : ℕ} : (prune fun _ ↦ b).IsFinite ↔ b = 0 := by
  rw [isFinite_iff_exists_generationSize_eq_zero]
  simp only [generationSize_prune_const]
  exact ⟨fun ⟨_, h⟩ ↦ pow_eq_zero_iff'.1 h |>.1, fun h ↦ ⟨1, by simp [h]⟩⟩

/-- At an address that is not a vertex, the subtree is finite. -/
theorem isFinite_foldl_child_of_not_isVertex {u : List ℕ} (hu : ¬T.IsVertex u) :
    (u.foldl child T).IsFinite := by
  rw [← prune_eq_self (u.foldl child T), val_foldl_child_eq_zero_of_not_isVertex hu]
  exact isFinite_prune_const_iff.2 rfl

/-- The subtree at a child of the root of a finite tree is finite. -/
theorem IsFinite.child (hT : T.IsFinite) (j : ℕ) : (T.child j).IsFinite := by
  by_cases hj : T.IsVertex [j]
  · rw [isVertex_singleton] at hj
    rw [isFinite_iff] at hT ⊢
    exact (hT.preimage List.cons_injective.injOn).subset fun u hu ↦
      isVertex_cons.2 ⟨hj.1, hj.2, hu⟩
  · simpa using isFinite_foldl_child_of_not_isVertex hj

/-- A tree is finite exactly when the subtrees at all the children of its root are finite. -/
theorem isFinite_iff_forall_child :
    T.IsFinite ↔ ∀ j ∈ Finset.Icc 1 T.rootDegree, (T.child j).IsFinite := by
  simp only [← vertexCount_ne_top_iff]
  rw [vertexCount_eq_one_add_sum, ← ENat.sum_ne_top]
  simp

end LocallyFiniteTree

end TauCeti
