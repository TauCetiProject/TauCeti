/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

import Mathlib.Data.Finset.Sort
import TauCeti.Order.Chain

/-!
# Order complexes

The order complex of a preordered type has the elements of the type as vertices and the
nonempty finite chains as faces. This is the general construction underlying barycentric
subdivision: applying it to the face poset of a simplicial complex gives its first barycentric
subdivision.

This file also records functoriality. A monotone map sends a chain to a chain, and hence induces a
simplicial map of order complexes. Every face of the order complex of a partial order is a finite
chain, so it carries an induced linear order agreeing with the ambient partial order and is
canonically order-isomorphic to `Fin σ.card`. The barycentric-subdivision specialization in the
next module models the derived subdivision described by Rourke--Sanderson, *Introduction to
Piecewise-Linear Topology*, Chapter 2; the generic order-complex formulation and its
functoriality are not taken from that source.

## Main definitions

* `TauCeti.AbstractSimplicialComplex.orderComplex`: the simplicial complex of nonempty finite
  chains.
* `TauCeti.AbstractSimplicialComplex.orderComplexMap`: the simplicial map induced by a monotone
  map.
* `PreAbstractSimplicialComplex.SimplicialMap.topVertex`: for a simplicial map to an order complex,
  the monotone map sending a face to a greatest vertex of its image.
* `TauCeti.AbstractSimplicialComplex.linearOrderOfMemOrderComplex`: the induced linear order on a
  face of the order complex of a partial order.
* `TauCeti.AbstractSimplicialComplex.orderIsoFinOfMemOrderComplex`: the canonical increasing order
  isomorphism `Fin σ.card ≃o ↥σ` for a face `σ` of the order complex of a partial order.

## Main results

* `TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff`: faces are exactly the nonempty finite
  chains.
* `TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff`: two vertices span an edge exactly
  when they are comparable.
* `TauCeti.AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex`: a face has a greatest
  vertex.
* `TauCeti.AbstractSimplicialComplex.toFinset_mem_orderComplex`: the entries of a nonempty
  decreasing list span a face.
* `Equiv.map_orderComplex`: a bijection that preserves and reflects comparability identifies the
  order complexes. In particular this holds for order isomorphisms (`OrderIso.map_orderComplex`)
  and for reversing the order (`TauCeti.AbstractSimplicialComplex.map_toDual_orderComplex`).
* `TauCeti.AbstractSimplicialComplex.orderComplex_eq_top`: the order complex of a total preorder is
  the full simplicial complex.
* `TauCeti.AbstractSimplicialComplex.orderComplexMap_id` and
  `TauCeti.AbstractSimplicialComplex.orderComplexMap_comp`: functoriality laws.
* `TauCeti.AbstractSimplicialComplex.orderComplexMap_symm_comp_orderComplexMap` and
  `TauCeti.AbstractSimplicialComplex.orderComplexMap_comp_orderComplexMap_symm`: an order
  isomorphism induces mutually inverse simplicial maps.
* `TauCeti.AbstractSimplicialComplex.exists_pairwise_gt_of_mem_orderComplex`: a face can be listed
  in strictly decreasing order.
* `TauCeti.AbstractSimplicialComplex.orderIsoFinOfMemOrderComplex_unique`: uniqueness of the
  increasing order isomorphism `Fin σ.card ≃o ↥σ`.
-/

public section

open Finset Set

namespace TauCeti

namespace AbstractSimplicialComplex

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- The **order complex** of a preordered type `P`. Its vertices are the elements of `P`,
and a nonempty finite set of vertices is a face exactly when its elements are pairwise comparable.
-/
noncomputable def orderComplex (P : Type*) [Preorder P] : AbstractSimplicialComplex P where
  faces := {σ | σ.Nonempty ∧ IsChain (· ≤ ·) (↑σ : Set P)}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨hσ.1, fun _ hsub hne =>
      ⟨hne, hσ.2.mono (by exact_mod_cast hsub)⟩⟩
  singleton_mem p := by
    classical
    exact ⟨singleton_nonempty p, by simp⟩

/-- A finite set is a face of the order complex exactly when it is nonempty and is a chain. -/
@[simp]
theorem mem_orderComplex_iff {σ : Finset P} :
    σ ∈ orderComplex P ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (↑σ : Set P) :=
  Iff.rfl

/-- A finite set is a face of the order complex exactly when it is nonempty and every two of its
elements are comparable. -/
theorem mem_orderComplex_iff' {σ : Finset P} :
    σ ∈ orderComplex P ↔
      σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p := by
  rw [mem_orderComplex_iff]
  refine and_congr_right fun _ => ⟨fun h p hp q hq => ?_, fun h => ?_⟩
  · exact h.total (by exact_mod_cast hp) (by exact_mod_cast hq)
  · intro p hp q hq _
    exact h p (by exact_mod_cast hp) q (by exact_mod_cast hq)

/-- In a face of an order complex, every two vertices are comparable. -/
theorem le_or_le_of_mem_orderComplex {σ : Finset P} (hσ : σ ∈ orderComplex P)
    {p q : P} (hp : p ∈ σ) (hq : q ∈ σ) : p ≤ q ∨ q ≤ p :=
  (mem_orderComplex_iff.mp hσ).2.total (by exact_mod_cast hp) (by exact_mod_cast hq)

/-- A face of an order complex has a greatest vertex. -/
theorem exists_isGreatest_of_mem_orderComplex {σ : Finset P} (hσ : σ ∈ orderComplex P) :
    ∃ p, IsGreatest (σ : Set P) p :=
  have h := mem_orderComplex_iff.1 hσ
  h.2.exists_isGreatest σ.finite_toSet (Finset.coe_nonempty.2 h.1)

/-- If a strictly monotone function on a partial order takes only the values `0, ..., d`, then the
faces of the order complex have at most `d + 1` vertices. -/
theorem card_le_of_mem_orderComplex {P : Type*} [PartialOrder P] {n : P → ℕ} (hn : StrictMono n)
    {d : ℕ} (hd : ∀ p, n p ≤ d) {σ : Finset P} (hσ : σ ∈ orderComplex P) : σ.card ≤ d + 1 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range (d + 1)) n
    (fun p _ => by simpa [Nat.lt_succ_iff] using hd p) fun p hp q hq hpq => ?_).trans
      (Finset.card_range _).le
  by_contra hne
  rcases le_or_le_of_mem_orderComplex hσ hp hq with h | h
  exacts [(hn (h.lt_of_ne hne)).ne hpq, (hn (h.lt_of_ne' hne)).ne' hpq]

/-- The entries of a nonempty decreasing list, not necessarily strictly decreasing, span a face of
the order complex. For the converse in a partial order see
`exists_pairwise_gt_of_mem_orderComplex`. -/
theorem toFinset_mem_orderComplex [DecidableEq P] {l : List P} (hne : l ≠ [])
    (hl : l.Pairwise (· ≥ ·)) : l.toFinset ∈ orderComplex P := by
  have : Std.Symm fun a b : P ↦ a ≤ b ∨ b ≤ a := ⟨fun _ _ h ↦ h.symm⟩
  have h : l.Pairwise fun a b ↦ a ≤ b ∨ b ≤ a := hl.imp Or.inr
  exact mem_orderComplex_iff.2 ⟨(List.toFinset_nonempty_iff l).2 hne, fun a ha b hb hab ↦
    h.forall (by simpa using ha) (by simpa using hb) hab⟩

/-- Two elements span an edge of the order complex exactly when they are comparable. This also
covers the degenerate case `p = q`, when the pair is a singleton face.

This is not a `simp` lemma: `mem_orderComplex_iff` already rewrites the left-hand side. -/
theorem pair_mem_orderComplex_iff [DecidableEq P] (p q : P) :
    {p, q} ∈ orderComplex P ↔ p ≤ q ∨ q ≤ p := by
  constructor
  · intro h
    exact le_or_le_of_mem_orderComplex h (by simp) (by simp)
  · intro hpq
    rw [mem_orderComplex_iff]
    refine ⟨⟨p, by simp⟩, ?_⟩
    rcases hpq with hpq | hqp
    · simpa only [Finset.coe_pair] using IsChain.pair hpq
    · simpa only [Finset.pair_comm, Finset.coe_pair] using IsChain.pair hqp

/-- If the preorder on `P` is total, every nonempty finite set is a chain, so its order complex is
the full abstract simplicial complex. -/
@[simp]
theorem orderComplex_eq_top (P : Type*) [Preorder P]
    [Std.Total ((· ≤ ·) : P → P → Prop)] :
    orderComplex P = (⊤ : AbstractSimplicialComplex P) := by
  apply le_antisymm le_top
  intro σ hσ
  exact mem_orderComplex_iff.mpr
    ⟨mem_top_iff.mp hσ, fun p _ q _ _ => total_of (· ≤ ·) p q⟩

/-- The order complex depends only on which elements are comparable: a bijection that preserves
and reflects comparability carries the order complex of `P` onto that of `Q`. -/
theorem _root_.Equiv.map_orderComplex [DecidableEq Q] (e : P ≃ Q)
    (he : ∀ p q, e p ≤ e q ∨ e q ≤ e p ↔ p ≤ q ∨ q ≤ p) :
    (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun τ => ?_
  obtain ⟨σ, rfl⟩ := e.finsetCongr.surjective τ
  rw [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding,
    PreAbstractSimplicialComplex.image_mem_map_iff e.injective]
  simp [mem_orderComplex_iff', -mem_orderComplex_iff, he]

/-- An order isomorphism carries the order complex of its source onto that of its target. -/
@[simp]
theorem _root_.OrderIso.map_orderComplex [DecidableEq Q] (e : P ≃o Q) :
    (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex :=
  e.toEquiv.map_orderComplex (by simp)

/-- Reversing the order does not change the faces of the order complex. -/
@[simp]
theorem map_toDual_orderComplex [DecidableEq Pᵒᵈ] :
    (orderComplex P).toPreAbstractSimplicialComplex.map OrderDual.toDual =
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex :=
  OrderDual.toDual.map_orderComplex fun _ _ => by simp [or_comm]

/-- A monotone map induces a simplicial map between order complexes. -/
def orderComplexMap [DecidableEq Q] (f : P →o Q) :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff]
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff] at hσ
    refine ⟨image_nonempty.mpr hσ.1, ?_⟩
    simpa only [coe_image] using f.monotone.isChain_image hσ.2

@[simp]
theorem coe_orderComplexMap [DecidableEq Q] (f : P →o Q) :
    ⇑(orderComplexMap f) = f :=
  (rfl)

@[simp]
theorem orderComplexMap_apply [DecidableEq Q] (f : P →o Q) (p : P) :
    orderComplexMap f p = f p :=
  (rfl)

/-- The simplicial map of order complexes induced by the identity is the identity simplicial map.
-/
@[simp]
theorem orderComplexMap_id [DecidableEq P] :
  orderComplexMap OrderHom.id =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (orderComplex P).toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective
  rw [coe_orderComplexMap, PreAbstractSimplicialComplex.SimplicialMap.coe_id]
  rfl

/-- The simplicial map of order complexes induced by a composite is the composite of the induced
simplicial maps. -/
@[simp]
theorem orderComplexMap_comp [DecidableEq Q] [DecidableEq R] (g : Q →o R) (f : P →o Q) :
    orderComplexMap (g.comp f) =
      (orderComplexMap g).comp (orderComplexMap f) := by
  apply DFunLike.coe_injective
  rw [coe_orderComplexMap, PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
    coe_orderComplexMap, coe_orderComplexMap]
  rfl

/-- The simplicial map of `e.symm` is a left inverse of that of `e`. -/
theorem orderComplexMap_symm_comp_orderComplexMap [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) :
    (orderComplexMap e.symm.toOrderHom).comp (orderComplexMap e.toOrderHom) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (orderComplex P).toPreAbstractSimplicialComplex := by
  rw [← orderComplexMap_comp, ← orderComplexMap_id]
  congr 1
  ext
  simp

/-- The simplicial map of `e.symm` is a right inverse of that of `e`. -/
theorem orderComplexMap_comp_orderComplexMap_symm [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) :
    (orderComplexMap e.toOrderHom).comp (orderComplexMap e.symm.toOrderHom) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (orderComplex Q).toPreAbstractSimplicialComplex := by
  rw [← orderComplexMap_comp, ← orderComplexMap_id]
  congr 1
  ext
  simp

section PartialOrder

variable {α : Type*} [PartialOrder α] [DecidableLE α]

/-- A face of the order complex of a partial order is a finite chain, hence carries an induced
linear order agreeing with the ambient partial order on `α`. -/
@[instance_reducible]
def linearOrderOfMemOrderComplex {σ : Finset α} (hσ : σ ∈ orderComplex α) : LinearOrder ↥σ :=
  have hchain : IsChain (· ≤ ·) (↑σ : Set α) := (mem_orderComplex_iff.mp hσ).2
  IsChain.linearOrder fun _ hx _ hy hne ↦
    (hchain hx hy hne).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)

/-- The `≤` relation of `linearOrderOfMemOrderComplex` agrees with the ambient subtype order. -/
theorem linearOrderOfMemOrderComplex_le {σ : Finset α} (hσ : σ ∈ orderComplex α) :
    (linearOrderOfMemOrderComplex hσ).le = (· ≤ ·) :=
  (rfl)

/-- The canonical increasing order isomorphism between `Fin σ.card` and a face `σ` of
`orderComplex α`, for a partial order `α`. -/
def orderIsoFinOfMemOrderComplex {σ : Finset α} (hσ : σ ∈ orderComplex α) :
    Fin σ.card ≃o ↥σ :=
  letI := linearOrderOfMemOrderComplex hσ
  Fintype.orderIsoFinOfCardEq ↥σ (Fintype.card_coe σ)

omit [DecidableLE α] in
/-- A face of the order complex of a partial order can be listed in strictly decreasing order. -/
theorem exists_pairwise_gt_of_mem_orderComplex {σ : Finset α} (hσ : σ ∈ orderComplex α) :
    ∃ l : List α, l.Pairwise (· > ·) ∧ ∀ a, a ∈ l ↔ a ∈ σ := by
  classical
  let e := orderIsoFinOfMemOrderComplex hσ
  refine ⟨List.ofFn fun i ↦ (e i.rev : α), List.pairwise_ofFn.2 fun i j h ↦
    e.strictMono (Fin.rev_lt_rev.2 h), fun a ↦ ?_⟩
  rw [List.mem_ofFn]
  refine ⟨?_, fun ha ↦ ⟨(e.symm ⟨a, ha⟩).rev, by simp⟩⟩
  rintro ⟨i, rfl⟩
  exact (e i.rev).property

/-- Any order isomorphism `Fin σ.card ≃o ↥σ` onto a face `σ` of `orderComplex α` equals
`orderIsoFinOfMemOrderComplex hσ`. -/
theorem orderIsoFinOfMemOrderComplex_unique {σ : Finset α} (hσ : σ ∈ orderComplex α)
    (e : Fin σ.card ≃o ↥σ) : e = orderIsoFinOfMemOrderComplex hσ := by
  let : LinearOrder ↥σ := linearOrderOfMemOrderComplex hσ
  apply OrderIso.ext
  exact (e.strictMono.range_inj_of_wellFoundedLT
    (orderIsoFinOfMemOrderComplex hσ).strictMono).mp
    (e.surjective.range_eq.trans (orderIsoFinOfMemOrderComplex hσ).surjective.range_eq.symm)

end PartialOrder

end AbstractSimplicialComplex

end TauCeti

namespace PreAbstractSimplicialComplex.SimplicialMap

open TauCeti.AbstractSimplicialComplex TauCeti.SetLike

variable {κ P : Type*} [Preorder P] [DecidableEq P] {K : PreAbstractSimplicialComplex κ}
  (f : SimplicialMap K (orderComplex P).toPreAbstractSimplicialComplex)

private theorem exists_isGreatest_image (s : Face K) :
    ∃ p, IsGreatest (s.val.image f : Set P) p :=
  exists_isGreatest_of_mem_orderComplex (f.map_face s.property)

/-- For a simplicial map `f` to the order complex of `P`, the monotone map sending a face `s` to a
greatest element of the chain `f(s)`. It is unique if `P` is a partial order. -/
noncomputable def topVertex : Face K →o P where
  toFun s := (f.exists_isGreatest_image s).choose
  monotone' s t hst := (f.exists_isGreatest_image t).choose_spec.2 <| Finset.mem_coe.2 <|
    Finset.image_subset_image hst (f.exists_isGreatest_image s).choose_spec.1

/-- `f.topVertex s` is a greatest element of the image of the face `s`. -/
theorem isGreatest_topVertex (s : Face K) :
    IsGreatest (s.val.image f : Set P) (f.topVertex s) :=
  (f.exists_isGreatest_image s).choose_spec

/-- The value of `f` at a vertex of a face `s` is at most `f.topVertex s`. -/
theorem le_topVertex {s : Face K} {v : κ} (hv : v ∈ s.val) : f v ≤ f.topVertex s :=
  (f.isGreatest_topVertex s).2 (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))

end PreAbstractSimplicialComplex.SimplicialMap
