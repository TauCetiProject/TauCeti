/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Walk.Chord
import TauCeti.Data.Finset.Card

/-!
# The facet graph of a family of finite sets

For a family `C : Finset (Finset α)`, the facet graph `C.facetGraph` has the members of `C` as
vertices, two members `X` and `Y` adjacent when each has exactly one element outside the other.
When all members have `d` elements (the facets of a pure simplicial complex of dimension `d - 1`),
two facets are adjacent exactly when they share `d - 1` elements (a ridge), so the facet graph is
the induced subgraph of the Johnson graph `J(|α|, d)` on `C`. It is also called the dual graph or
the adjacency graph of the complex.

A family is normal when, for every finite set `S`, its members containing `S` (the star of `S`)
induce a preconnected subgraph of the facet graph; for `S = ∅` this says that the facet graph is
preconnected. The definition does not state purity (all members have the same size), but a normal
family is pure, by the case `S = ∅` and `Finset.card_eq_of_facetGraph_reachable`. Results about
normal families still take `∀ X ∈ C, #X = d` as a hypothesis, in order to name the rank `d`. Normal
families are the abstract setting in which the diameter bounds of Larman and of Kalai and Kleitman
hold.

## Main definitions

* `Finset.facetGraph C`: the facet graph of `C`.
* `Finset.facetStar C S`: the members of `C` that contain `S`, as a set of vertices of the facet
  graph.
* `Finset.IsNormalComplex C`: every star induces a preconnected subgraph of the facet graph.
* `Finset.facetGraphEmbedding`: for a family of `k`-element sets, the inclusion of the facet graph
  into the Johnson graph `TauCeti.johnsonGraph α k`, which preserves and reflects adjacency.

## Main statements

* `Finset.facetGraph_adj_iff_of_card_eq`: two members with `d` elements are adjacent exactly when
  they are distinct and share `d - 1` elements.
* `Finset.card_eq_of_facetGraph_reachable`: members joined by a walk in the facet graph have the
  same size, so a family with a preconnected facet graph is pure.
* `Finset.sub_one_mul_facetGraph_dist_add_le_choose`: if all members of `C` are `d`-element
  subsets of `V`, any two members `X`, `Y` satisfy `(d - 1) * dist X Y + d ≤ C(|V|, d - 1)`. No
  connectivity is assumed: `SimpleGraph.dist` is `0` for members in different components.
* `Finset.isNormalComplex_iff`: `C` is normal exactly when any two members containing `S` are
  joined by a walk in the facet graph through members containing `S`.
* `Finset.IsNormalComplex.connected`: the facet graph of a nonempty normal family is connected.
* `Finset.isNormalComplex_iff_of_card_eq`: for a family of `d`-element sets, normality only has to
  be checked on the stars of the sets with at most `d - 2` elements.
* `Finset.isNormalComplex_iff_preconnected_of_card_le_two`: a family of sets with at most two
  elements is normal exactly when its facet graph is preconnected.
* `Finset.isNormalComplex_of_exists_exchange`: a family in which any two distinct members admit
  an exchange of one element, as the bases of a matroid do, is normal.
* `Finset.isNormalComplex_powersetCard`: the family of all `d`-element subsets of `V` is normal.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), 426-460; arXiv:1307.5900v1. The facet graph is the adjacency (dual)
  graph of Section 2.2, the distance bound is the count in the proof of Corollary 2.7, and normal
  complexes are those of Definition 3.1. Santos states normality for pure complexes;
  `Finset.IsNormalComplex` does not state purity, which follows from it.
-/

public section

open Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The facet graph of a family `C` of finite sets: two members are adjacent when each has
exactly one element outside the other. For members of the same size `d`, this says that they
share `d - 1` elements. -/
def facetGraph (C : Finset (Finset α)) : SimpleGraph C where
  Adj X Y := #((X : Finset α) \ Y) = 1 ∧ #((Y : Finset α) \ X) = 1
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun X h ↦ by simp at h⟩

/-- Two members of `C` are adjacent in the facet graph when each has exactly one element outside
the other. -/
@[simp, grind =]
theorem facetGraph_adj {C : Finset (Finset α)} {X Y : C} :
    C.facetGraph.Adj X Y ↔ #((X : Finset α) \ Y) = 1 ∧ #((Y : Finset α) \ X) = 1 :=
  Iff.rfl

/-- Adjacency in the facet graph is decidable when equality on `α` is. -/
instance (C : Finset (Finset α)) : DecidableRel C.facetGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ facetGraph_adj

/-- Two members of `C` with `d` elements are adjacent in the facet graph exactly when they are
distinct and share `d - 1` elements. -/
theorem facetGraph_adj_iff_of_card_eq {C : Finset (Finset α)} {d : ℕ} {X Y : C}
    (hX : #(X : Finset α) = d) (hY : #(Y : Finset α) = d) :
    C.facetGraph.Adj X Y ↔ X ≠ Y ∧ #((X : Finset α) ∩ Y) + 1 = d := by
  rw [facetGraph_adj, card_sdiff, card_sdiff, inter_comm (Y : Finset α), hX, hY]
  refine ⟨fun h ↦ ⟨fun hXY ↦ ?_, by omega⟩, fun h ↦ by omega⟩
  rw [hXY, inter_self, hY] at h
  omega

/-- Adjacent members of the facet graph have the same number of elements. -/
theorem card_eq_of_facetGraph_adj {C : Finset (Finset α)} {X Y : C} (h : C.facetGraph.Adj X Y) :
    #(X : Finset α) = #(Y : Finset α) := by
  rw [facetGraph_adj] at h
  exact card_sdiff_eq_card_sdiff_iff.1 (h.1.trans h.2.symm)

/-- Members of `C` joined by a walk in the facet graph have the same number of elements. In
particular a family with a preconnected facet graph is pure. -/
theorem card_eq_of_facetGraph_reachable {C : Finset (Finset α)} {X Y : C}
    (h : C.facetGraph.Reachable X Y) : #(X : Finset α) = #(Y : Finset α) :=
  h.apply_eq_apply (f := fun Z : C ↦ #(Z : Finset α)) fun _ _ ↦ card_eq_of_facetGraph_adj

/-- For a family of `k`-element sets, the facet graph is the induced subgraph of the Johnson
graph `J(|α|, k)` on the members: the inclusion preserves and reflects adjacency. -/
def facetGraphEmbedding {C : Finset (Finset α)} {k : ℕ} (hC : ∀ X ∈ C, #X = k) :
    C.facetGraph ↪g TauCeti.johnsonGraph α k where
  toEmbedding := Subtype.impEmbedding _ _ hC
  map_rel_iff' {X Y} := by
    simp only [TauCeti.johnsonGraph_adj, ne_eq, Subtype.ext_iff, Subtype.impEmbedding_apply_coe,
      facetGraph_adj_iff_of_card_eq (hC X X.property) (hC Y Y.property)]

/-- The image of a member `X` under `facetGraphEmbedding` has `X` as its underlying set. -/
@[simp]
theorem facetGraphEmbedding_apply {C : Finset (Finset α)} {k : ℕ} (hC : ∀ X ∈ C, #X = k)
    (X : C) : (facetGraphEmbedding hC X : Finset α) = X :=
  (rfl)

/-- Along a shortest walk of length `ℓ` in the facet graph of a family of `d`-element sets, the
facets have at least `(d - 1) * ℓ + d` distinct `(d - 1)`-element subsets, since consecutive
facets share one of them and facets two or more steps apart share none. -/
private theorem sub_one_mul_length_add_le_card_biUnion {C : Finset (Finset α)} {d : ℕ}
    (hcard : ∀ X ∈ C, #X = d) {u v : C} (p : C.facetGraph.Walk u v)
    (hp : p.length = C.facetGraph.dist u v) :
    (d - 1) * p.length + d ≤
      #(p.support.toFinset.biUnion fun X : C ↦ (X : Finset α).powersetCard (d - 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hP (X : C) : #((X : Finset α).powersetCard (d - 1)) = d := by
    rw [card_powersetCard, hcard X X.property, Nat.choose_symm hd, Nat.choose_one_right]
  induction p with
  | nil => simp [hP]
  | @cons u b v h q ih =>
    have hq : q.length = C.facetGraph.dist b v :=
      SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons h)
    have hu : u ∉ q.support :=
      ((SimpleGraph.Walk.cons_isPath_iff h q).1 (SimpleGraph.Walk.isPath_of_length_eq_dist _ hp)).2
    have hch := SimpleGraph.Walk.isChordless_of_length_eq_dist _ hp
    have hub := (facetGraph_adj_iff_of_card_eq (hcard u u.property) (hcard b b.property)).1 h
    -- A `(d - 1)`-subset of `u` that lies in a facet of `q` is the ridge `u ∩ b`.
    have hinter : (u : Finset α).powersetCard (d - 1) ∩
        (q.support.toFinset.biUnion fun X : C ↦ (X : Finset α).powersetCard (d - 1)) ⊆
          {(u : Finset α) ∩ b} := by
      intro ρ hρ
      simp only [mem_inter, mem_powersetCard, mem_biUnion, List.mem_toFinset] at hρ
      obtain ⟨⟨hρu, hρc⟩, w, hw, hρw, -⟩ := hρ
      have huw : u ≠ w := (ne_of_mem_of_not_mem hw hu).symm
      have hlt : #((u : Finset α) ∩ w) < d := by
        have hsu : (u : Finset α) ∈ Set.powersetCard α d :=
          Set.powersetCard.mem_iff.2 (hcard u u.property)
        have hsw : (w : Finset α) ∈ Set.powersetCard α d :=
          Set.powersetCard.mem_iff.2 (hcard w w.property)
        exact Set.powersetCard.card_inter_lt_of_ne (s := ⟨_, hsu⟩) (t := ⟨_, hsw⟩)
          fun h ↦ huw (Subtype.ext (Subtype.mk.inj h))
      have hle := card_le_card (subset_inter hρu hρw)
      have hadj : C.facetGraph.Adj u w :=
        (facetGraph_adj_iff_of_card_eq (hcard u u.property) (hcard w w.property)).2 ⟨huw, by omega⟩
      have hwb : w = b := by
        have he := hch.mem_edges (SimpleGraph.Walk.start_mem_support _)
          (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw) hadj
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with he | he
        · exact Sym2.congr_right.1 he
        · exact absurd (q.fst_mem_support_of_mem_edges he) hu
      subst hwb
      exact mem_singleton.2 (eq_of_subset_of_card_le (subset_inter hρu hρw) (by omega))
    have hcu := card_union_add_card_inter ((u : Finset α).powersetCard (d - 1))
      (q.support.toFinset.biUnion fun X : C ↦ (X : Finset α).powersetCard (d - 1))
    have h1 := (card_le_card hinter).trans (card_singleton _).le
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, biUnion_insert,
      SimpleGraph.Walk.length_cons, Nat.mul_succ]
    have := ih hq
    rw [hP] at hcu
    omega

/-- **The corridor bound.** If every member of `C` is a `d`-element subset of `V`, any two members
`X` and `Y` satisfy `(d - 1) * dist X Y + d ≤ C(|V|, d - 1)` in the facet graph. No connectivity
is assumed: for members in different components the distance is `0`, and the bound reads
`d ≤ C(|V|, d - 1)`. -/
theorem sub_one_mul_facetGraph_dist_add_le_choose {V : Finset α} {d : ℕ} {C : Finset (Finset α)}
    (hcard : ∀ X ∈ C, #X = d) (hV : ∀ X ∈ C, X ⊆ V) (X Y : C) :
    (d - 1) * C.facetGraph.dist X Y + d ≤ (#V).choose (d - 1) := by
  have key {u v : C} (p : C.facetGraph.Walk u v) (hp : p.length = C.facetGraph.dist u v) :
      (d - 1) * p.length + d ≤ (#V).choose (d - 1) := by
    refine (sub_one_mul_length_add_le_card_biUnion hcard p hp).trans ?_
    rw [← card_powersetCard]
    exact card_le_card (biUnion_subset.2 fun w _ ↦ powersetCard_mono (hV w w.property))
  by_cases hr : C.facetGraph.Reachable X Y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]
    exact key p hp
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]
    simpa using key (SimpleGraph.Walk.nil (u := X)) (by simp)

omit [DecidableEq α] in
/-- The star of a finite set `S` in a family `C`: the members of `C` that contain `S`, as a set of
vertices of the facet graph. -/
def facetStar (C : Finset (Finset α)) (S : Finset α) : Set C :=
  {X | S ⊆ (X : Finset α)}

omit [DecidableEq α] in
/-- A member of `C` lies in the star of `S` exactly when it contains `S`. -/
@[simp]
theorem mem_facetStar {C : Finset (Finset α)} {S : Finset α} {X : C} :
    X ∈ C.facetStar S ↔ S ⊆ (X : Finset α) :=
  Iff.rfl

/-- A family `C` of finite sets is a normal complex when, for every finite set `S`, the members of
`C` containing `S` induce a preconnected subgraph of the facet graph. For `S = ∅` this says that
the facet graph is preconnected, and for `S` contained in no member it holds trivially. Santos'
Definition 3.1 also asks for purity, which follows from the case `S = ∅` by
`Finset.card_eq_of_facetGraph_reachable`; results about normal complexes take `∀ X ∈ C, #X = d` as
a hypothesis in order to name the rank `d`. -/
def IsNormalComplex (C : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, (C.facetGraph.induce (C.facetStar S)).Preconnected

/-- The defining property of a normal complex: every star induces a preconnected subgraph of the
facet graph. -/
theorem isNormalComplex_def {C : Finset (Finset α)} :
    C.IsNormalComplex ↔ ∀ S : Finset α, (C.facetGraph.induce (C.facetStar S)).Preconnected :=
  Iff.rfl

/-- A family `C` is a normal complex exactly when any two members containing a set `S` are joined
by a walk in the facet graph all of whose members contain `S`. -/
theorem isNormalComplex_iff {C : Finset (Finset α)} :
    C.IsNormalComplex ↔ ∀ S : Finset α, ∀ X Y : C, S ⊆ (X : Finset α) → S ⊆ (Y : Finset α) →
      ∃ p : C.facetGraph.Walk X Y, ∀ Z ∈ p.support, S ⊆ (Z : Finset α) := by
  refine forall_congr' fun S ↦ ⟨fun h X Y hX hY ↦ ?_, fun h X Y ↦ ?_⟩
  · exact SimpleGraph.reachable_induce_iff.1 (h ⟨X, hX⟩ ⟨Y, hY⟩)
  · exact SimpleGraph.reachable_induce_iff.2 (h X Y X.property Y.property)

namespace IsNormalComplex

variable {C : Finset (Finset α)}

/-- In a normal complex, two members containing `S` are joined by a walk in the facet graph all of
whose members contain `S`. -/
theorem exists_walk (hC : C.IsNormalComplex) {S : Finset α} {X Y : C}
    (hX : S ⊆ (X : Finset α)) (hY : S ⊆ (Y : Finset α)) :
    ∃ p : C.facetGraph.Walk X Y, ∀ Z ∈ p.support, S ⊆ (Z : Finset α) :=
  isNormalComplex_iff.1 hC S X Y hX hY

/-- The facet graph of a normal complex is preconnected. -/
theorem preconnected (hC : C.IsNormalComplex) : C.facetGraph.Preconnected := fun X Y ↦
  let ⟨p, _⟩ := hC.exists_walk (X := X) (Y := Y) (empty_subset _) (empty_subset _)
  ⟨p⟩

/-- The facet graph of a nonempty normal complex is connected. -/
theorem connected (hC : C.IsNormalComplex) (hne : C.Nonempty) : C.facetGraph.Connected :=
  have : Nonempty C := hne.to_subtype
  ⟨hC.preconnected⟩

end IsNormalComplex

/-- For a family `C` of `d`-element sets, normality only has to be checked on the stars of the sets
with at most `d - 2` elements: two distinct members sharing `d - 1` elements are adjacent. -/
theorem isNormalComplex_iff_of_card_eq {C : Finset (Finset α)} {d : ℕ} (hC : ∀ X ∈ C, #X = d) :
    C.IsNormalComplex ↔
      ∀ S : Finset α, #S + 2 ≤ d → (C.facetGraph.induce (C.facetStar S)).Preconnected := by
  refine ⟨fun h S _ ↦ h S, fun h S ↦ ?_⟩
  by_cases hS : #S + 2 ≤ d
  · exact h S hS
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  by_cases hXY : X = Y
  · subst hXY
    rfl
  refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 ?_)
  refine (facetGraph_adj_iff_of_card_eq (hC X X.property) (hC Y Y.property)).2 ⟨hXY, ?_⟩
  have hle : #S ≤ #((X : Finset α) ∩ Y) := card_le_card (subset_inter hX hY)
  have hlt : #((X : Finset α) ∩ Y) < d :=
    Set.powersetCard.card_inter_lt_of_ne ((facetGraphEmbedding hC).injective.ne hXY)
  omega

/-- A family of sets with at most two elements is a normal complex exactly when its facet graph is
preconnected. This fails for families of three-element sets. -/
theorem isNormalComplex_iff_preconnected_of_card_le_two {C : Finset (Finset α)}
    (hC : ∀ X ∈ C, #X ≤ 2) : C.IsNormalComplex ↔ C.facetGraph.Preconnected := by
  refine ⟨fun h ↦ h.preconnected, fun h ↦ ?_⟩
  obtain rfl | ⟨X, hX⟩ := C.eq_empty_or_nonempty
  · exact fun S X ↦ absurd X.val.property (notMem_empty _)
  refine (isNormalComplex_iff_of_card_eq fun Y hY ↦
    card_eq_of_facetGraph_reachable (h ⟨Y, hY⟩ ⟨X, hX⟩)).2 fun S hS ↦ ?_
  obtain rfl : S = ∅ := card_eq_zero.1 (by have := hC X hX; dsimp only at hS; omega)
  exact fun Y Z ↦ SimpleGraph.reachable_induce_iff.2
    ((h Y Z).elim fun p ↦ ⟨p, fun _ _ ↦ empty_subset _⟩)

/-- If any two distinct members `X` and `Y` of `C` admit an exchange, that is, some element of
`X \ Y` can be replaced in `X` by some element of `Y \ X` without leaving `C`, then `C` is a normal
complex. The bases of a matroid have this property. -/
theorem isNormalComplex_of_exists_exchange {C : Finset (Finset α)}
    (h : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → ∃ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ C) :
    C.IsNormalComplex := by
  refine isNormalComplex_def.2 fun S V Y ↦ ?_
  -- Each exchange keeps `S` and brings a member of the star closer to `Y`.
  let μ : C.facetStar S → ℕ := fun X ↦ #((X.val : Finset α) \ Y.val)
  let : LT (C.facetStar S) := ⟨fun X Z ↦ μ X < μ Z⟩
  have lt_iff (X Z : C.facetStar S) :
      X < Z ↔ #((X.val : Finset α) \ Y.val) < #((Z.val : Finset α) \ Y.val) := Iff.rfl
  have : WellFoundedLT (C.facetStar S) := (measure μ).wf
  refine (SimpleGraph.connected_of_exists_adj_lt Y fun ⟨X, hX⟩ hXY ↦ ?_).preconnected V Y
  obtain ⟨a, ha, b, hb, hZ⟩ := h X X.property Y.val Y.val.property
    fun he ↦ hXY (Subtype.ext (Subtype.ext he))
  rw [mem_sdiff] at ha hb
  have hab : a ≠ b := ne_of_mem_of_not_mem ha.1 hb.2
  have hSZ : S ⊆ insert b ((X : Finset α).erase a) := fun x hx ↦
    mem_insert_of_mem (mem_erase.2 ⟨ne_of_mem_of_not_mem (Y.property hx) ha.2, hX hx⟩)
  refine ⟨⟨⟨_, hZ⟩, hSZ⟩, ?_, SimpleGraph.induce_adj.2 (facetGraph_adj.2 ?_)⟩
  · rw [lt_iff, insert_sdiff_of_mem _ hb.1, erase_sdiff_comm]
    exact card_erase_lt_of_mem (mem_sdiff.2 ha)
  · refine ⟨card_eq_one.2 ⟨b, ?_⟩, card_eq_one.2 ⟨a, ?_⟩⟩ <;> ext x <;>
      simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton] <;> grind

/-- The family of all `d`-element subsets of `V` is a normal complex. For `d + 1 = |V|` it consists
of the facets of the boundary of the simplex on `V`. -/
theorem isNormalComplex_powersetCard (V : Finset α) (d : ℕ) :
    (V.powersetCard d).IsNormalComplex := by
  refine isNormalComplex_of_exists_exchange fun X hX Y hY hXY ↦ ?_
  rw [mem_powersetCard] at hX hY
  have hcard : #X = #Y := hX.2.trans hY.2.symm
  obtain ⟨a, ha⟩ : (X \ Y).Nonempty :=
    sdiff_nonempty.2 fun h ↦ hXY (eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨b, hb⟩ : (Y \ X).Nonempty :=
    sdiff_nonempty.2 fun h ↦ hXY (eq_of_subset_of_card_le h hcard.le).symm
  refine ⟨a, ha, b, hb, ?_⟩
  rw [mem_sdiff] at ha hb
  refine mem_powersetCard.2 ⟨insert_subset (hY.1 hb.1) ((erase_subset _ _).trans hX.1), ?_⟩
  rw [card_insert_erase ha.1 hb.2, hX.2]

end Finset
