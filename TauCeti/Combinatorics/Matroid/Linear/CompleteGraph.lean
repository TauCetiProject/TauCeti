/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Linear.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Setoid
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.Order.Partition.Setoid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid
import TauCeti.LinearAlgebra.Finsupp.LMapDomain

/-!
# The vectors `e_i - e_j` and set partitions

Let `α` be a linearly ordered type and `K` a division ring. The pairs `i < j` of elements of `α`
are the edges of the complete graph on `α`, and the vectors `e_i - e_j` of `α → K` indexed by them,
the positive roots of type `A`, have as their linear matroid the *complete graphic matroid*. This
file describes that matroid through the graph on `α` whose edges are a given set of pairs: the
closure of a set of pairs consists of the pairs with both ends in one connected component, the
independent sets are the forests, and, if `α` has `n` elements, the rank of a set of pairs is `n`
minus the number of its connected components.

A flat is therefore the set of all pairs inside the blocks of a partition of `α`, so the lattice of
flats is isomorphic to the lattice of set partitions of `α`, ordered by refinement, and the rank of
the flat of a partition `π` is `n - #π`. In particular the flats are counted by the Bell number
`B(n)`, and those of rank `n - j` by the Stirling number `S(n, j)`. None of this depends on `K`.

The arguments use only linear algebra: the span of the vectors of a set of pairs is the kernel of
the map which sums the coordinates over each connected component. The matroid on unordered pairs
defined by the forests of the complete graph is `(⊤ : SimpleGraph α).cycleMatroid`, whose flats are
compared with set partitions by `Matroid.Flat.braidOrderIso`.

## Main definitions

* `TauCeti.completeGraphVector K α`: the family of vectors `e_i - e_j`, for `i < j` in `α`.
* `Matroid.IsLinearMatroid.completeGraphOrderIso`: the order isomorphism from the equivalence
  relations on `α` to the flats of the complete graphic matroid.
* `Matroid.IsLinearMatroid.completeGraphFinpartitionOrderIso`: the same for the partitions of a
  finite type `α` into finsets.

## Main results

* `TauCeti.span_range_completeGraphVector`: the vectors `e_i - e_j` span the space of the vectors
  with coordinate sum zero.
* `Matroid.IsLinearMatroid.mem_closure_completeGraphVector_iff`: closure is connectedness.
* `TauCeti.linearIndepOn_completeGraphVector_iff`: the linearly independent subfamilies are the
  forests; hence `TauCeti.isLinearMatroid_completeGraphVector_iff`: the matroid does not depend on
  `K`.
* `Matroid.IsLinearMatroid.eRk_add_numComponents_completeGraphVector`: the rank of a set of pairs.
* `Matroid.IsLinearMatroid.isFlat_completeGraphVector_iff`: the flats.
* `Matroid.IsLinearMatroid.eRk_completeGraphFinpartitionOrderIso`: the flat of a partition `π` of a
  type with `n` elements has rank `n - #π`.
* `Matroid.IsLinearMatroid.card_flat_completeGraphVector` and
  `Matroid.IsLinearMatroid.card_flat_eRk_eq_completeGraphVector`: the number of flats, and of flats
  of a given rank.

## References

* Federico Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook
  of Enumerative Combinatorics*, CRC Press, 2015, §7.3, item 2 (graphic matroids), and §7.8 (the
  matroid of the complete graph is that of the vectors `e_i - e_j`).
* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, Example 3.10.4 (the lattice of set partitions).
-/

public section

open Set SimpleGraph

namespace TauCeti

/-- The vectors `e_i - e_j` of `α → K`, indexed by the pairs `i < j` of elements of `α`, that is by
the edges of the complete graph on `α`. -/
def completeGraphVector (K : Type*) [Ring K] (α : Type*) [LinearOrder α]
    (p : {p : α × α // p.1 < p.2}) : α → K :=
  Pi.single p.val.1 1 - Pi.single p.val.2 1

/-- The vector of the pair `i < j` is `e_i - e_j`. -/
theorem completeGraphVector_def (K : Type*) [Ring K] {α : Type*} [LinearOrder α]
    (p : {p : α × α // p.1 < p.2}) :
    completeGraphVector K α p = Pi.single p.val.1 1 - Pi.single p.val.2 1 := (rfl)

/-- **The span of the vectors `e_i - e_j`**, for all pairs `i < j` in a finite type `α`, is the
space of the vectors of `α → K` with coordinate sum zero. -/
theorem span_range_completeGraphVector (K : Type*) [Ring K] (α : Type*) [LinearOrder α]
    [Fintype α] :
    Submodule.span K (range (completeGraphVector K α)) = singleParityCheckCode K α := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact single_sub_single_mem_singleParityCheckCode p.val.1 p.val.2
  · cases isEmpty_or_nonempty α with
    | inl _ => simp [singleParityCheckCode_eq_bot_of_subsingleton]
    | inr hα =>
      obtain ⟨q⟩ := hα
      rw [← span_range_single_sub_single K q, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain h | rfl | h := lt_trichotomy i q
      · exact Submodule.subset_span ⟨⟨(i, q), h⟩, rfl⟩
      · simp
      · simpa [completeGraphVector_def] using
          neg_mem (Submodule.subset_span (R := K) (mem_range_self (f := completeGraphVector K α)
            ⟨(q, i), h⟩))

/-- The edge `{i, j}` of the complete graph on `α` given by the pair `i < j`. -/
def completeGraphEdge {α : Type*} [LinearOrder α] (p : {p : α × α // p.1 < p.2}) : Sym2 α :=
  s(p.val.1, p.val.2)

/-- The edge of the pair `i < j` is `{i, j}`. -/
theorem completeGraphEdge_def {α : Type*} [LinearOrder α] (p : {p : α × α // p.1 < p.2}) :
    completeGraphEdge p = s(p.val.1, p.val.2) := (rfl)

/-- Distinct pairs `i < j` are distinct edges. -/
theorem completeGraphEdge_injective {α : Type*} [LinearOrder α] :
    Function.Injective (completeGraphEdge (α := α)) := by
  intro p q hpq
  simp only [completeGraphEdge_def, Sym2.eq_iff] at hpq
  grind [Subtype.ext_iff, Prod.ext_iff]

/-- The pairs `i < j` give all the edges of the complete graph. -/
@[simp]
theorem range_completeGraphEdge {α : Type*} [LinearOrder α] :
    range (completeGraphEdge (α := α)) = (⊤ : SimpleGraph α).edgeSet := by
  ext ⟨a, b⟩
  simp only [mem_range, completeGraphEdge_def, Subtype.exists, Prod.exists, mem_edgeSet, top_adj,
    Sym2.eq_iff]
  grind

end TauCeti

open TauCeti

variable {K α : Type*} [LinearOrder α]

/-- The pairs `i < j` of adjacent vertices of a graph `G` give all the edges of `G`. -/
@[simp]
theorem SimpleGraph.range_completeGraphEdge_adj (G : SimpleGraph α) :
    range (fun p : {p : {p : α × α // p.1 < p.2} // G.Adj p.val.1 p.val.2} ↦
      completeGraphEdge p.val) = G.edgeSet := by
  ext e
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    simp only [completeGraphEdge_def, mem_edgeSet]
    exact p.property
  · obtain ⟨p, hp⟩ := range_completeGraphEdge.symm.subset (edgeSet_mono le_top he)
    exact ⟨⟨p, by rwa [← hp, completeGraphEdge_def] at he⟩, hp⟩

/-! ### The graph of a set of pairs -/

/-- Connectedness in the graph of a set of ordered pairs is the equivalence relation the pairs
generate. -/
private theorem reachable_fromEdgeSet_image_iff {A : Set {p : α × α // p.1 < p.2}} {a b : α} :
    (fromEdgeSet (completeGraphEdge '' A)).Reachable a b ↔
      Relation.EqvGen (fun a b ↦ ∃ p ∈ A, p.val = (a, b)) a b := by
  rw [reachable_fromEdgeSet_eq_reflTransGen_toRel, ← Relation.reflTransGen_symmGen]
  suffices h : Sym2.ToRel (completeGraphEdge '' A) =
      Relation.SymmGen (fun a b ↦ ∃ p ∈ A, p.val = (a, b)) by rw [h]
  ext a b
  simp only [Sym2.toRel_prop, mem_image, completeGraphEdge_def, Sym2.eq_iff, Relation.SymmGen,
    Prod.ext_iff]
  grind

/-- The graph of the pairs inside the classes of an equivalence relation is the graph of that
relation. -/
private theorem fromEdgeSet_image_setOf_rel (r : Setoid α) :
    fromEdgeSet (completeGraphEdge '' {p : {p : α × α // p.1 < p.2} | r p.val.1 p.val.2}) =
      fromRel r := by
  ext a b
  simp only [fromEdgeSet_adj, mem_image, mem_ofPred_eq, completeGraphEdge_def, Subtype.exists,
    Prod.exists, Sym2.eq_iff, fromRel_adj]
  grind [r.symm']

/-! ### The span of a set of vectors `e_i - e_j` -/

section Span

variable [Ring K]

/-- The vectors `e_i - e_j` are the images of the corresponding finitely supported functions. -/
private theorem lcoeFun_comp_single_sub_single :
    (Finsupp.lcoeFun (R := K) ∘ fun p : {p : α × α // p.1 < p.2} ↦
      (Finsupp.single p.val.1 1 - Finsupp.single p.val.2 1 : α →₀ K)) =
        completeGraphVector K α := by
  ext p : 1
  simp [completeGraphVector_def, Finsupp.coe_single]

/-- The vectors indexed by a set of pairs, as differences of related basis vectors. -/
private theorem image_single_sub_single (A : Set {p : α × α // p.1 < p.2}) :
    (fun p : {p : α × α // p.1 < p.2} ↦
        (Finsupp.single p.val.1 1 - Finsupp.single p.val.2 1 : α →₀ K)) '' A =
      {c | ∃ a b, (∃ p ∈ A, p.val = (a, b)) ∧ c = Finsupp.single a 1 - Finsupp.single b 1} := by
  ext c
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, _, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨a, b, ⟨p, hp, hab⟩, rfl⟩
    exact ⟨p, hp, by simp [hab]⟩

end Span

variable [DivisionRing K] {M : Matroid {p : α × α // p.1 < p.2}}
  {A F : Set {p : α × α // p.1 < p.2}} {p : {p : α × α // p.1 < p.2}}

namespace Matroid.IsLinearMatroid

/-- The complete graphic matroid is also the linear matroid of the vectors `e_i - e_j` in the space
of finitely supported functions. -/
private theorem single_sub_single (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    M.IsLinearMatroid K fun p : {p : α × α // p.1 < p.2} ↦
      (Finsupp.single p.val.1 1 - Finsupp.single p.val.2 1 : α →₀ K) := by
  rwa [← LinearMap.isLinearMatroid_comp_iff (Finsupp.lcoeFun (R := K)) DFunLike.coe_injective.injOn,
    lcoeFun_comp_single_sub_single]

/-- **Closure is connectedness**: a pair is in the closure of a set `A` of pairs, in the linear
matroid of the vectors `e_i - e_j`, exactly when its two ends are connected in the graph with edge
set `A`. -/
theorem mem_closure_completeGraphVector_iff (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    p ∈ M.closure A ↔
      (fromEdgeSet (completeGraphEdge '' A)).Reachable p.val.1 p.val.2 := by
  rw [h.single_sub_single.mem_closure_iff, image_single_sub_single,
    Finsupp.single_sub_single_mem_span_iff, reachable_fromEdgeSet_image_iff]

/-- **The rank of a set of pairs**: if `α` has `n` elements, then in the linear matroid of the
vectors `e_i - e_j` a set `A` of pairs has rank `n - c(A)`, where `c(A)` is the number of connected
components of the graph on `α` with edge set `A`. -/
theorem eRk_add_numComponents_completeGraphVector [Finite α]
    (h : M.IsLinearMatroid K (completeGraphVector K α)) (A : Set {p : α × α // p.1 < p.2}) :
    M.eRk A + numComponents (completeGraphEdge '' A) = Nat.card α := by
  have := Fintype.ofFinite α
  let r : α → α → Prop := fun a b ↦ ∃ p ∈ A, p.val = (a, b)
  -- The components of the graph are the classes of the relation generated by the pairs.
  have hr : numComponents (completeGraphEdge '' A) = Nat.card (Quot r) := by
    rw [numComponents_def]
    refine Nat.card_congr (Equiv.ofBijective
      (ConnectedComponent.lift (Quot.mk r) fun a b w _ ↦
        Quot.eqvGen_sound (reachable_fromEdgeSet_image_iff.1 w.reachable)) ⟨?_, ?_⟩)
    · refine ConnectedComponent.ind₂ fun a b hab ↦ ConnectedComponent.sound ?_
      exact reachable_fromEdgeSet_image_iff.2 (Quot.eqvGen_exact hab)
    · exact Quot.ind fun a ↦ ⟨connectedComponentMk _ a, rfl⟩
  have hsurj : Function.Surjective (Finsupp.lmapDomain K K (Quot.mk r)) :=
    Finsupp.mapDomain_surjective Quot.mk_surjective
  have := Fintype.ofFinite (Quot r)
  have hrank := (Finsupp.lmapDomain K K (Quot.mk r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_finsupp_self,
    Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hrank
  rw [h.single_sub_single.eRk_eq_finrank, image_single_sub_single,
    Finsupp.span_single_sub_single_eq_ker_lmapDomain, hr, ← hrank, add_comm, Nat.cast_add]

end Matroid.IsLinearMatroid

namespace TauCeti

/-- A set of pairs indexes a linearly independent family of vectors `e_i - e_j` exactly when it is
the edge set of a forest. -/
theorem linearIndepOn_completeGraphVector_iff {I : Set {p : α × α // p.1 < p.2}} :
    LinearIndepOn K (completeGraphVector K α) I ↔
      (fromEdgeSet (completeGraphEdge '' I)).IsAcyclic := by
  have h := isLinearMatroid_linearMatroid K (completeGraphVector K α)
  rw [← h.indep_iff, Matroid.indep_iff_forall_notMem_closure_sdiff (h.ground_eq ▸ subset_univ I),
    isAcyclic_iff_forall_isBridge]
  have hbridge (p : {p : α × α // p.1 < p.2}) :
      p ∉ (linearMatroid K (completeGraphVector K α)).closure (I \ {p}) ↔
        (fromEdgeSet (completeGraphEdge '' I)).IsBridge (completeGraphEdge p) := by
    rw [h.mem_closure_completeGraphVector_iff, completeGraphEdge_def, isBridge_iff,
      deleteEdges_fromEdgeSet, image_sdiff completeGraphEdge_injective, image_singleton,
      completeGraphEdge_def]
  simp only [hbridge, edgeSet_fromEdgeSet]
  refine ⟨?_, fun hI p hp ↦ hI ⟨mem_image_of_mem _ hp, by
    simpa [completeGraphEdge_def] using p.property.ne⟩⟩
  rintro hI _ ⟨⟨p, hp, rfl⟩, -⟩
  exact hI hp

/-- **The complete graphic matroid does not depend on the division ring**: a matroid is the linear
matroid of the vectors `e_i - e_j` over one division ring exactly when it is over any other. -/
theorem isLinearMatroid_completeGraphVector_iff {K' : Type*} [DivisionRing K'] :
    M.IsLinearMatroid K (completeGraphVector K α) ↔
      M.IsLinearMatroid K' (completeGraphVector K' α) := by
  simp only [isLinearMatroid_iff_eq_linearMatroid]
  suffices h : linearMatroid K (completeGraphVector K α) =
      linearMatroid K' (completeGraphVector K' α) by rw [h]
  exact Matroid.ext_indep (by simp) fun I _ ↦ by simp [linearIndepOn_completeGraphVector_iff]

end TauCeti

namespace Matroid.IsLinearMatroid

/-! ### Flats are set partitions -/

/-- The pairs inside the classes of an equivalence relation form a flat. -/
private theorem isFlat_setOf_rel (h : M.IsLinearMatroid K (completeGraphVector K α))
    (r : Setoid α) : M.IsFlat {p | r p.val.1 p.val.2} := by
  rw [isFlat_iff_closure_eq]
  ext p
  rw [h.mem_closure_completeGraphVector_iff, fromEdgeSet_image_setOf_rel,
    r.fromRel_reachable_iff, mem_ofPred_eq]

/-- **Flats are set partitions**: the order isomorphism from the equivalence relations on `α`,
ordered by refinement, to the flats of the linear matroid of the vectors `e_i - e_j`. It sends a
relation to the set of all pairs of related elements, and its inverse sends a flat to the relation
of being connected in the graph whose edges are the pairs in the flat. -/
def completeGraphOrderIso (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    Setoid α ≃o M.Flat :=
  Equiv.toOrderIso
    { toFun r := ⟨{p | r p.val.1 p.val.2}, h.isFlat_setOf_rel r⟩
      invFun F := (fromEdgeSet (completeGraphEdge '' F)).reachableSetoid
      left_inv r := by
        simp only [Flat.coe_mk]
        rw [fromEdgeSet_image_setOf_rel, r.fromRel_reachableSetoid]
      right_inv F := by
        ext p
        rw [Flat.mem_mk, mem_ofPred_eq, reachableSetoid_apply,
          ← h.mem_closure_completeGraphVector_iff, F.isFlat.closure, SetLike.mem_coe] }
    (fun _ _ hrs _ hp ↦ hrs hp)
    (fun _ _ hFG _ _ hab ↦ hab.mono (fromEdgeSet_mono (image_mono hFG)))

/-- A pair is in the flat of an equivalence relation exactly when its ends are related. -/
@[simp]
theorem mem_completeGraphOrderIso_apply (h : M.IsLinearMatroid K (completeGraphVector K α))
    {r : Setoid α} : p ∈ h.completeGraphOrderIso r ↔ r p.val.1 p.val.2 := (Iff.rfl)

/-- The flat of an equivalence relation is the set of pairs with related ends. -/
@[simp]
theorem coe_completeGraphOrderIso_apply (h : M.IsLinearMatroid K (completeGraphVector K α))
    (r : Setoid α) :
    (h.completeGraphOrderIso r : Set {p : α × α // p.1 < p.2}) = {p | r p.val.1 p.val.2} :=
  Set.ext fun _ ↦ h.mem_completeGraphOrderIso_apply

/-- Two elements are related by the equivalence relation of a flat exactly when they are connected
in the graph whose edges are the pairs in the flat. -/
@[simp]
theorem completeGraphOrderIso_symm_apply_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α)) (F : M.Flat) (a b : α) :
    h.completeGraphOrderIso.symm F a b ↔
      (fromEdgeSet (completeGraphEdge '' F)).Reachable a b := (Iff.rfl)

/-- The ends of a pair are related by the equivalence relation of a flat exactly when the pair is
in the flat. -/
theorem completeGraphOrderIso_symm_apply_fst_snd
    (h : M.IsLinearMatroid K (completeGraphVector K α)) (F : M.Flat) :
    h.completeGraphOrderIso.symm F p.val.1 p.val.2 ↔ p ∈ F := by
  rw [← h.mem_completeGraphOrderIso_apply, OrderIso.apply_symm_apply]

/-- **The flats of the complete graphic matroid** are the sets of pairs inside the classes of an
equivalence relation. -/
theorem isFlat_completeGraphVector_iff (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    M.IsFlat F ↔ ∃ r : Setoid α, F = {p | r p.val.1 p.val.2} := by
  refine ⟨fun hF ↦ ⟨h.completeGraphOrderIso.symm ⟨F, hF⟩, Set.ext fun p ↦ ?_⟩, ?_⟩
  · rw [← Flat.mem_mk hF, ← h.completeGraphOrderIso_symm_apply_fst_snd, mem_ofPred_eq]
  · rintro ⟨r, rfl⟩
    exact h.isFlat_setOf_rel r

/-- If `α` has `n` elements, the flat of an equivalence relation with `k` classes has rank
`n - k`. -/
theorem eRk_completeGraphOrderIso_add_card_quotient [Finite α]
    (h : M.IsLinearMatroid K (completeGraphVector K α)) (r : Setoid α) :
    M.eRk (h.completeGraphOrderIso r) + Nat.card (Quotient r) = Nat.card α := by
  rw [← h.eRk_add_numComponents_completeGraphVector (h.completeGraphOrderIso r),
    numComponents_def, h.coe_completeGraphOrderIso_apply, fromEdgeSet_image_setOf_rel,
    ← card_quotient_reachableSetoid, r.fromRel_reachableSetoid]

/-- **The number of flats of the complete graphic matroid** on a finite type `α` with `n` elements
is the Bell number `B(n)`. -/
theorem card_flat_completeGraphVector [Finite α]
    (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    Nat.card M.Flat = Nat.bell (Nat.card α) := by
  rw [← Nat.card_congr h.completeGraphOrderIso.toEquiv, Nat.card_setoid]

/-- **The number of flats of given rank of the complete graphic matroid**: if `α` has `n = k + j`
elements, there are `S(n, j)` flats of rank `k`, the flats of the partitions of `α` into `j`
blocks. -/
theorem card_flat_eRk_eq_completeGraphVector [Finite α]
    (h : M.IsLinearMatroid K (completeGraphVector K α)) {j k : ℕ} (hjk : k + j = Nat.card α) :
    Nat.card {F : M.Flat // M.eRk F = k} = Nat.stirlingSecond (Nat.card α) j := by
  rw [← Setoid.card_subtype_card_quotient_eq_stirlingSecond]
  refine (Nat.card_congr (h.completeGraphOrderIso.toEquiv.subtypeEquiv fun r ↦ ?_)).symm
  have hr := h.eRk_completeGraphOrderIso_add_card_quotient r
  rw [← hjk, Nat.cast_add] at hr
  rw [RelIso.coe_fn_toEquiv]
  constructor <;> intro heq <;> rw [heq] at hr
  · exact (ENat.addLECancellable_natCast j).inj_left.1 hr
  · exact_mod_cast (ENat.addLECancellable_natCast k).inj_right.1 hr

section Finpartition

variable [Fintype α]

/-- **Flats are set partitions**: the order isomorphism from the partitions of a finite type `α`
into finsets, ordered by refinement, to the flats of the linear matroid of the vectors `e_i - e_j`.
It sends a partition to the set of all pairs inside its blocks, and its inverse sends a flat to the
partition into the connected components of the graph whose edges are the pairs in the flat. -/
noncomputable def completeGraphFinpartitionOrderIso
    (h : M.IsLinearMatroid K (completeGraphVector K α)) :
    Finpartition (Finset.univ : Finset α) ≃o M.Flat :=
  Finpartition.equivSetoid.trans h.completeGraphOrderIso

/-- The flat of a partition is the flat of its equivalence relation. -/
theorem completeGraphFinpartitionOrderIso_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α))
    (π : Finpartition (Finset.univ : Finset α)) :
    h.completeGraphFinpartitionOrderIso π =
      h.completeGraphOrderIso (Finpartition.equivSetoid π) := (rfl)

/-- The partition of a flat is the partition into the classes of its equivalence relation. -/
theorem completeGraphFinpartitionOrderIso_symm_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α)) (F : M.Flat) :
    h.completeGraphFinpartitionOrderIso.symm F = (h.completeGraphOrderIso.symm F).blocks :=
  Finpartition.equivSetoid_symm_apply _

/-- A pair is in the flat of a partition exactly when its ends are in the same block. -/
@[simp]
theorem mem_completeGraphFinpartitionOrderIso_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α))
    {π : Finpartition (Finset.univ : Finset α)} :
    p ∈ h.completeGraphFinpartitionOrderIso π ↔ π.part p.val.1 = π.part p.val.2 := by
  rw [h.completeGraphFinpartitionOrderIso_apply, h.mem_completeGraphOrderIso_apply,
    Finpartition.equivSetoid_apply, Setoid.ker_def]

/-- The flat of a partition is the set of pairs with both ends in the same block. -/
@[simp]
theorem coe_completeGraphFinpartitionOrderIso_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α))
    (π : Finpartition (Finset.univ : Finset α)) :
    (h.completeGraphFinpartitionOrderIso π : Set {p : α × α // p.1 < p.2}) =
      {p | π.part p.val.1 = π.part p.val.2} :=
  Set.ext fun _ ↦ h.mem_completeGraphFinpartitionOrderIso_apply

/-- Two elements are in the same block of the partition of a flat exactly when they are connected in
the graph whose edges are the pairs in the flat. -/
@[simp]
theorem mem_part_completeGraphFinpartitionOrderIso_symm_apply
    (h : M.IsLinearMatroid K (completeGraphVector K α)) {F : M.Flat} {a b : α} :
    b ∈ (h.completeGraphFinpartitionOrderIso.symm F).part a ↔
      (fromEdgeSet (completeGraphEdge '' F)).Reachable a b := by
  rw [h.completeGraphFinpartitionOrderIso_symm_apply, Setoid.mem_part_blocks,
    h.completeGraphOrderIso_symm_apply_apply]

/-- **The rank of the flat of a partition**: if `α` has `n` elements, the flat of a partition `π`
has rank `n - #π`, where `#π` is the number of blocks. -/
theorem eRk_completeGraphFinpartitionOrderIso
    (h : M.IsLinearMatroid K (completeGraphVector K α))
    (π : Finpartition (Finset.univ : Finset α)) :
    M.eRk (h.completeGraphFinpartitionOrderIso π) = (Fintype.card α - π.parts.card : ℕ) := by
  have hr := h.eRk_completeGraphOrderIso_add_card_quotient (Finpartition.equivSetoid π)
  rw [Finpartition.card_quotient_equivSetoid, Nat.card_eq_fintype_card] at hr
  rw [h.completeGraphFinpartitionOrderIso_apply, ENat.natCast_sub]
  exact (ENat.addLECancellable_natCast _).eq_tsub_of_add_eq hr

end Finpartition

end Matroid.IsLinearMatroid
