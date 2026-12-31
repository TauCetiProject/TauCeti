/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Address
public import TauCeti.Combinatorics.Tree.LocallyFinite
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
public import TauCeti.Topology.Instances.ENat
import Mathlib.Topology.Algebra.Indicator
import TauCeti.Topology.Frontier

/-!
# Plane trees with finite or infinite degrees

A plane tree in which a vertex may have infinitely many children, ordered as `1, 2, 3, …`, is
described in the Ulam–Harris way by its degree function `d : List ℕ → ℕ∞`. Vertices are words of
positive integers: the root is `[]` and the children of the vertex `u` are `u ++ [j]` for the
natural numbers `j` with `1 ≤ j ≤ d u`. The degree function is *canonical*
(`TauCeti.IsExtendedCanonical`) when `d (u ++ [j]) = 0` unless `1 ≤ j ≤ d u`; the canonical degree
functions are the type `TauCeti.ExtendedTree`. This is the encoding of Janson (2012, §6).

With the order topology on `ℕ∞` and pointwise convergence of degrees this space is compact. It
contains the space `TauCeti.LocallyFiniteTree` of trees with finite degrees as a subspace and
provides a state space for local limits in which a vertex can acquire infinitely many children.

The type `TauCeti.ExtendedTree`, the addresses of a degree function and the pruning map
`TauCeti.extendedPrune` are defined in `TauCeti.Combinatorics.Tree.Address`.

## Main definitions

* `TauCeti.ExtendedTree.IsVertex` and `TauCeti.ExtendedTree.subtree`: the vertices of a tree, and
  the subtree at an address.
* `TauCeti.extendLocal`: the inclusion of the locally finite trees.

## Main statements

* `TauCeti.continuous_extendedPrune`: pruning is continuous. The corresponding map
  `TauCeti.prune` on degree functions with values in `ℕ` is its restriction
  (`TauCeti.extendedPrune_natCast`).
* `TauCeti.ExtendedTree.compactSpace` and `TauCeti.ExtendedTree.polishSpace`: the space of extended
  trees is compact and Polish. Its σ-algebra, induced by the product σ-algebra, is the Borel
  σ-algebra; this is found by instance search.
* `TauCeti.ExtendedTree.tendsto_nhds_iff_isVertex`: trees converge exactly when the presence of each
  address is eventually that of the limit.
* `TauCeti.ExtendedTree.subtree_subtree` and `TauCeti.subtree_extendedPrune`: subtrees of subtrees
  and of pruned degree functions.
* `TauCeti.isEmbedding_extendLocal` and `TauCeti.range_extendLocal`: the locally finite trees are
  embedded, as the trees all of whose degrees are finite.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), 103–252, §6.
* I. Kortchemski, *random-trees-lean*, `BGW/LocallyFinite/ExtendedTree.lean`, for another
  formalization of the embedding of trees in a space of trees with possibly infinite degrees.
* `TauCeti.Combinatorics.Tree.LocallyFinite` supplies the finite-degree versions of the vertex and
  subtree rules used here.
-/

public section

open Filter Set Topology

namespace TauCeti

/-! ### Topology and measurability -/

private theorem isClopen_setOf_one_le_and_natCast_le (u : List ℕ) (j : ℕ) :
    IsClopen {d : List ℕ → ℕ∞ | 1 ≤ j ∧ (j : ℕ∞) ≤ d u} := by
  rw [Set.ofPred_and]
  have h : IsClopen { _d : List ℕ → ℕ∞ | 1 ≤ j } := ⟨isClosed_const, isOpen_const⟩
  exact h.inter ((ENat.isClopen_Ici (ENat.natCast_ne_top j)).preimage (continuous_apply u))

/-- Being an address of `d` is an open and closed condition on `d`, for pointwise convergence: it
compares the degrees at the proper prefixes of the address with finite thresholds. -/
theorem isClopen_setOf_isExtendedAddress {u : List ℕ} :
    IsClopen {d : List ℕ → ℕ∞ | IsExtendedAddress d u} := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [isExtendedAddress_nil, Set.ofPred_true]
    exact isClopen_univ
  | append_singleton u j ih =>
    simp only [isExtendedAddress_append_singleton]
    rw [Set.ofPred_and]
    exact ih.inter (isClopen_setOf_one_le_and_natCast_le u j)

/-- The set of canonical degree functions is closed for the topology of pointwise convergence. -/
theorem isClosed_setOf_isExtendedCanonical :
    IsClosed {d : List ℕ → ℕ∞ | IsExtendedCanonical d} := by
  simp only [isExtendedCanonical_iff, Set.ofPred_forall]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun j ↦ ?_
  have hB : IsClosed {d : List ℕ → ℕ∞ | d (u ++ [j]) = 0} :=
    isClosed_eq (continuous_apply (u ++ [j])) continuous_const
  simp only [← Classical.or_iff_not_imp_left, Set.ofPred_or]
  exact (isClopen_setOf_one_le_and_natCast_le u j).isClosed.union hB

/-- Pruning a degree function to the tree of its addresses is continuous. -/
@[continuity, fun_prop]
theorem continuous_extendedPrune : Continuous extendedPrune := by
  refine continuous_induced_rng.2 (continuous_pi fun u ↦ ?_)
  simp only [Function.comp_apply, val_extendedPrune_apply]
  have h : {d : List ℕ → ℕ∞ | IsExtendedAddress d u}.indicator (fun d ↦ d u) =
      fun d ↦ if IsExtendedAddress d u then d u else 0 := by
    funext d
    exact Set.indicator_apply _ _ d
  rw [← h]
  exact (isClopen_setOf_isExtendedAddress (u := u)).continuous_indicator (continuous_apply u)

/-- Pruning a degree function to the tree of its addresses is measurable. -/
@[fun_prop]
theorem measurable_extendedPrune : Measurable extendedPrune :=
  continuous_extendedPrune.measurable

namespace ExtendedTree

/-- The space of extended trees is compact: it is a closed subset of a product of copies of the
compact space `ℕ∞`. -/
instance compactSpace : CompactSpace ExtendedTree :=
  isCompact_iff_compactSpace.1 isClosed_setOf_isExtendedCanonical.isCompact

/-- The space of extended trees is Polish: it is a closed subset of the countable product
`List ℕ → ℕ∞` of Polish spaces. -/
instance polishSpace : PolishSpace ExtendedTree :=
  isClosed_setOf_isExtendedCanonical.polishSpace

/-- The degree at a fixed address is a continuous function of the tree, with values in `ℕ∞` for the
order topology. -/
@[continuity, fun_prop]
theorem continuous_val_apply {u : List ℕ} : Continuous fun T : ExtendedTree ↦ T.val u :=
  (continuous_apply u).comp continuous_subtypeVal

/-- The degree at a fixed address is a measurable function of the tree. -/
@[fun_prop]
theorem measurable_val_apply {u : List ℕ} : Measurable fun T : ExtendedTree ↦ T.val u :=
  continuous_val_apply.measurable

/-! ### Vertices -/

/-- The vertices of an extended tree: the addresses of its degree function. -/
def IsVertex (T : ExtendedTree) (u : List ℕ) : Prop := IsExtendedAddress T.val u

instance (T : ExtendedTree) (u : List ℕ) : Decidable (T.IsVertex u) :=
  inferInstanceAs (Decidable (IsExtendedAddress T.val u))

variable {T : ExtendedTree}

/-- A word is a vertex of `T` exactly when it is an address for the degree function of `T`. -/
theorem isVertex_iff {u : List ℕ} : T.IsVertex u ↔ IsExtendedAddress T.val u := by
  rw [IsVertex]

/-- The root is a vertex. -/
@[simp] theorem isVertex_nil : T.IsVertex [] := by
  simp [isVertex_iff]

/-- The vertices of a tree are closed under taking prefixes. -/
theorem IsVertex.of_append {u v : List ℕ} (h : T.IsVertex (u ++ v)) : T.IsVertex u :=
  isVertex_iff.2 (IsExtendedAddress.of_append (isVertex_iff.1 h))

/-- `u ++ [j]` is a vertex exactly when `u` is a vertex and `1 ≤ j ≤ T.val u`. -/
@[simp] theorem isVertex_append_singleton {u : List ℕ} {j : ℕ} :
    T.IsVertex (u ++ [j]) ↔ T.IsVertex u ∧ 1 ≤ j ∧ (j : ℕ∞) ≤ T.val u := by
  simp only [isVertex_iff, isExtendedAddress_append_singleton]

/-- The degree function vanishes off the vertices. -/
theorem val_eq_zero_of_not_isVertex {u : List ℕ} (hu : ¬T.IsVertex u) : T.val u = 0 :=
  T.property.eq_zero_of_not_isExtendedAddress (fun h ↦ hu (isVertex_iff.2 h))

/-- A word with a nonzero degree is a vertex. -/
theorem isVertex_of_val_ne_zero {u : List ℕ} (hu : T.val u ≠ 0) : T.IsVertex u :=
  not_not.1 fun h ↦ hu (val_eq_zero_of_not_isVertex h)

/-- The child at index `j` of the word `u` is a vertex exactly when `j` is positive and at
most the degree at `u`. These bounds imply that `u` is a vertex. -/
theorem isVertex_append_singleton_iff_le {u : List ℕ} {j : ℕ} :
    T.IsVertex (u ++ [j]) ↔ 1 ≤ j ∧ (j : ℕ∞) ≤ T.val u := by
  rw [isVertex_append_singleton]
  refine and_iff_right_of_imp fun hj ↦ isVertex_of_val_ne_zero ?_
  have hpos : (0 : ℕ∞) < j := Nat.cast_pos.mpr hj.1
  exact (hpos.trans_le hj.2).ne'

/-- The vertices of `extendedPrune d` are the addresses of `d`. -/
@[simp] theorem isVertex_extendedPrune {d : List ℕ → ℕ∞} {u : List ℕ} :
    (extendedPrune d).IsVertex u ↔ IsExtendedAddress d u := by
  rw [isVertex_iff, isExtendedAddress_extendedPrune]

/-- The presence of a fixed address is an open and closed condition on the tree. -/
theorem isClopen_setOf_isVertex {u : List ℕ} : IsClopen {T : ExtendedTree | T.IsVertex u} :=
  (isClopen_setOf_isExtendedAddress (u := u)).preimage continuous_subtypeVal

/-- Extended trees converge, along an arbitrary filter, exactly when each address is eventually
present if it is a vertex of the limit, and eventually absent if it is not. -/
theorem tendsto_nhds_iff_isVertex {ι : Type*} {l : Filter ι} {T : ι → ExtendedTree}
    {S : ExtendedTree} :
    Tendsto T l (𝓝 S) ↔ ∀ u, ∀ᶠ i in l, ((T i).IsVertex u ↔ S.IsVertex u) := by
  constructor
  · intro h u
    have hS : S ∉ frontier {T : ExtendedTree | T.IsVertex u} := by
      simp [isClopen_setOf_isVertex.frontier_eq]
    exact h.eventually (notMem_frontier_iff_eventually.1 hS)
  · intro h
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro u
    rw [ENat.tendsto_nhds_iff_natCast_le]
    intro n
    cases n with
    | zero => exact Eventually.of_forall fun i ↦ by simp
    | succ n =>
      simpa only [isVertex_append_singleton_iff_le, Nat.one_le_of_lt (Nat.zero_lt_succ n),
        true_and] using h (u ++ [n + 1])

/-! ### Subtrees -/

/-- The subtree of `T` at the address `u`, whose degree function is that of `T` with `u` prepended
to the addresses. When `u` is not a vertex of `T` it is the one-vertex tree
(`TauCeti.ExtendedTree.val_subtree_eq_zero_of_not_isVertex`). -/
def subtree (T : ExtendedTree) (u : List ℕ) : ExtendedTree :=
  ⟨fun v ↦ T.val (u ++ v), isExtendedCanonical_iff.2 fun v j hj ↦ by
    rw [← List.append_assoc]
    exact isExtendedCanonical_iff.1 T.property (u ++ v) j hj⟩

/-- The degree of the subtree at `u` at the address `v` is the degree of the tree at `u ++ v`. -/
@[simp] theorem val_subtree_apply (T : ExtendedTree) (u v : List ℕ) :
    (T.subtree u).val v = T.val (u ++ v) := by
  rw [subtree]

/-- The subtree at the root is the whole tree. -/
@[simp] theorem subtree_nil (T : ExtendedTree) : T.subtree [] = T := by
  refine Subtype.ext (funext fun v ↦ ?_)
  simp

/-- The subtree at `v` of the subtree at `u` is the subtree at `u ++ v`. This holds also when `u` or
`u ++ v` is not a vertex. -/
@[simp] theorem subtree_subtree (T : ExtendedTree) (u v : List ℕ) :
    (T.subtree u).subtree v = T.subtree (u ++ v) := by
  refine Subtype.ext (funext fun w ↦ ?_)
  simp [List.append_assoc]

/-- `u ++ v` is a vertex of `T` exactly when `u` is a vertex of `T` and `v` is a vertex of the
subtree at `u`. -/
theorem isVertex_append {u v : List ℕ} :
    T.IsVertex (u ++ v) ↔ T.IsVertex u ∧ (T.subtree u).IsVertex v := by
  have h : (T.subtree u).val = fun w ↦ T.val (u ++ w) := funext (val_subtree_apply T u)
  simpa only [isVertex_iff, h] using isExtendedAddress_append T.val u v

/-- `j :: u` is a vertex exactly when `[j]` is a child of the root and `u` is a vertex of the
subtree at `[j]`. -/
@[simp] theorem isVertex_cons {j : ℕ} {u : List ℕ} :
    T.IsVertex (j :: u) ↔ 1 ≤ j ∧ (j : ℕ∞) ≤ T.val [] ∧ (T.subtree [j]).IsVertex u := by
  have h : (T.subtree [j]).val = fun v ↦ T.val (j :: v) :=
    funext fun v ↦ by simp [val_subtree_apply]
  simpa only [isVertex_iff, h] using isExtendedAddress_cons T.val j u

/-- At an address that is not a vertex, the subtree has the zero degree function: it is the
one-vertex tree. -/
theorem val_subtree_eq_zero_of_not_isVertex {u : List ℕ} (hu : ¬T.IsVertex u) :
    (T.subtree u).val = 0 := by
  funext v
  rw [val_subtree_apply, Pi.zero_apply]
  exact val_eq_zero_of_not_isVertex fun h ↦ hu h.of_append

/-- The subtree at a fixed address is a continuous function of the tree. -/
@[continuity, fun_prop]
theorem continuous_subtree {u : List ℕ} : Continuous fun T : ExtendedTree ↦ T.subtree u := by
  refine continuous_induced_rng.2 (continuous_pi fun v ↦ ?_)
  simpa using continuous_val_apply (u := u ++ v)

/-- The subtree at a fixed address is a measurable function of the tree. -/
@[fun_prop]
theorem measurable_subtree {u : List ℕ} : Measurable fun T : ExtendedTree ↦ T.subtree u :=
  continuous_subtree.measurable

end ExtendedTree

/-- At an address `u` of `d`, pruning commutes with restricting the degree function to words
beginning with `u`. -/
theorem subtree_extendedPrune {d : List ℕ → ℕ∞} {u : List ℕ} (hu : IsExtendedAddress d u) :
    (extendedPrune d).subtree u = extendedPrune fun v ↦ d (u ++ v) := by
  refine Subtype.ext (funext fun v ↦ ?_)
  simp [isExtendedAddress_append, hu]

/-! ### The locally finite trees -/

/-- A locally finite tree, seen as an extended tree with the same degrees. -/
def extendLocal (T : LocallyFiniteTree) : ExtendedTree :=
  ⟨fun u ↦ (T.val u : ℕ∞), isExtendedCanonical_natCast.2 T.property⟩

/-- `extendLocal T` has the degrees of `T`. -/
@[simp] theorem val_extendLocal_apply (T : LocallyFiniteTree) (u : List ℕ) :
    (extendLocal T).val u = T.val u := by
  rw [extendLocal]

/-- `extendLocal T` has the vertices of `T`. -/
@[simp] theorem isVertex_extendLocal {T : LocallyFiniteTree} {u : List ℕ} :
    (extendLocal T).IsVertex u ↔ T.IsVertex u := by
  have h : (extendLocal T).val = fun v ↦ (T.val v : ℕ∞) :=
    funext (val_extendLocal_apply T)
  rw [ExtendedTree.isVertex_iff, LocallyFiniteTree.isVertex_iff, h, isExtendedAddress_natCast]

/-- Pruning a natural-valued degree function commutes with casting its degrees to `ℕ∞`. -/
@[simp] theorem extendedPrune_natCast (d : List ℕ → ℕ) :
    extendedPrune (fun u ↦ (d u : ℕ∞)) = extendLocal (prune d) := by
  rw [Subtype.ext_iff, val_extendedPrune_natCast]
  exact (funext (val_extendLocal_apply _)).symm

/-- The subtree of `extendLocal T` at a word `u` is the inclusion of the iterated child subtree
of `T` at `u`. At an absent word both sides are the one-vertex tree. -/
@[simp] theorem subtree_extendLocal (T : LocallyFiniteTree) (u : List ℕ) :
    (extendLocal T).subtree u = extendLocal (u.foldl LocallyFiniteTree.child T) := by
  refine Subtype.ext (funext fun v ↦ ?_)
  simp [LocallyFiniteTree.val_foldl_child_apply]

/-- The locally finite trees, with pointwise convergence of degrees, are a subspace of the extended
trees. -/
theorem isEmbedding_extendLocal : IsEmbedding extendLocal := by
  refine (IsEmbedding.of_comp_iff (f := extendLocal) (g := Subtype.val)
    (IsEmbedding.subtypeVal)).1 ?_
  have h : (Subtype.val ∘ extendLocal : LocallyFiniteTree → List ℕ → ℕ∞) =
      Pi.map (fun _ : List ℕ ↦ ((↑) : ℕ → ℕ∞)) ∘ Subtype.val := by
    funext T u
    simp only [Function.comp_apply, val_extendLocal_apply, Pi.map_apply]
  rw [h]
  exact (IsEmbedding.piMap fun _ ↦ ENat.isEmbedding_natCast).comp IsEmbedding.subtypeVal

/-- The inclusion of the locally finite trees in the extended trees is continuous. -/
@[continuity, fun_prop]
theorem continuous_extendLocal : Continuous extendLocal :=
  isEmbedding_extendLocal.continuous

/-- The inclusion of the locally finite trees in the extended trees is measurable. -/
@[fun_prop]
theorem measurable_extendLocal : Measurable extendLocal :=
  continuous_extendLocal.measurable

/-- The locally finite trees are the extended trees all of whose degrees are finite. -/
theorem range_extendLocal :
    range extendLocal = {T : ExtendedTree | ∀ u, T.val u ≠ ⊤} := by
  ext T
  constructor
  · rintro ⟨S, rfl⟩ u
    simp [val_extendLocal_apply]
  · intro hT
    have hcast : (fun u ↦ ((T.val u).toNat : ℕ∞)) = T.val :=
      funext fun u ↦ ENat.natCast_toNat (hT u)
    refine ⟨⟨fun u ↦ (T.val u).toNat, ?_⟩, ?_⟩
    · rw [← isExtendedCanonical_natCast, hcast]
      exact T.property
    · refine Subtype.ext (funext fun u ↦ ?_)
      rw [val_extendLocal_apply]
      exact congrFun hcast u

end TauCeti
