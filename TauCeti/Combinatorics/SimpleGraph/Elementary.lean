/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Elementary edge sets

An elementary edge set of a simple graph has degree at most two at each vertex, and an edge
incident to a vertex of degree one has both ends of degree one. Thus its nontrivial components
are single edges or cycles. These are the edge sets occurring in the Harary and Sachs formulas
for the determinant and characteristic polynomial of an adjacency matrix.

`Finset.edgeDegree` counts incident edges and `Finset.edgeSupport` records covered vertices.
The counting lemmas bound the sizes of these sets, including the bound on the number of
single-edge components used in the cycle-count formula.
The definitions `Finset.elemComponents` and `Finset.elemCycles` give the numerical expressions
for the numbers of nontrivial components and cycle components; this file proves the counting
bounds, but does not identify these expressions with sets of components.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993,
  Definition 7.1, p. 44.
-/

public section

open Finset

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- The number of edges of `F` containing the vertex `x`. A diagonal pair, if present, is
counted once. -/
def edgeDegree (F : Finset (Sym2 V)) (x : V) : ℕ :=
  #(F.filter fun e ↦ x ∈ e)

/-- The incidence count expressed as the cardinality of the edges containing the vertex. -/
theorem edgeDegree_def (F : Finset (Sym2 V)) (x : V) :
    edgeDegree F x = #(F.filter fun e ↦ x ∈ e) :=
  (rfl)

/-- The incidence count is positive exactly at a vertex covered by an edge. -/
theorem edgeDegree_pos_iff {F : Finset (Sym2 V)} {x : V} :
    0 < edgeDegree F x ↔ ∃ e ∈ F, x ∈ e := by
  simp [edgeDegree, card_pos, Finset.Nonempty]

@[simp]
theorem edgeDegree_empty (x : V) : edgeDegree ∅ x = 0 := by
  simp [edgeDegree]

@[simp]
theorem edgeDegree_singleton (e : Sym2 V) (x : V) :
    edgeDegree {e} x = if x ∈ e then 1 else 0 := by
  simp only [edgeDegree, filter_singleton]
  split_ifs <;> simp

/-- Incidence counts increase when edges are added. -/
theorem edgeDegree_mono {F H : Finset (Sym2 V)} (h : F ⊆ H) (x : V) :
    edgeDegree F x ≤ edgeDegree H x :=
  card_le_card (filter_subset_filter _ h)

/-- The vertices covered by at least one edge of `F`. -/
def edgeSupport (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

@[simp]
theorem mem_edgeSupport {F : Finset (Sym2 V)} {x : V} :
    x ∈ edgeSupport F ↔ 0 < edgeDegree F x := by
  simp [edgeSupport, edgeDegree_pos_iff]

/-- Membership in the support expressed by incidence with an edge. -/
theorem mem_edgeSupport_iff {F : Finset (Sym2 V)} {x : V} :
    x ∈ edgeSupport F ↔ ∃ e ∈ F, x ∈ e := by
  rw [mem_edgeSupport, edgeDegree_pos_iff]

@[simp]
theorem edgeSupport_empty : edgeSupport (∅ : Finset (Sym2 V)) = ∅ := by
  ext x
  simp

@[simp]
theorem edgeSupport_singleton (e : Sym2 V) : edgeSupport {e} = e.toFinset := by
  ext x
  simp only [mem_edgeSupport_iff, mem_singleton, exists_eq_left, Sym2.mem_toFinset]

/-- The support increases when edges are added. -/
theorem edgeSupport_mono {F H : Finset (Sym2 V)} (h : F ⊆ H) :
    edgeSupport F ⊆ edgeSupport H := by
  intro x hx
  exact mem_edgeSupport.mpr ((mem_edgeSupport.mp hx).trans_le (edgeDegree_mono h x))

/-- The support of a union is the union of the supports. -/
@[simp]
theorem edgeSupport_union (F H : Finset (Sym2 V)) :
    edgeSupport (F ∪ H) = edgeSupport F ∪ edgeSupport H := by
  ext x
  simp only [mem_edgeSupport_iff, mem_union]
  aesop

/-- The support is the union of the endpoint sets of the edges. -/
theorem edgeSupport_eq_biUnion (F : Finset (Sym2 V)) :
    edgeSupport F = F.biUnion Sym2.toFinset :=
  (rfl)

/-- An edge set covers at most twice as many vertices as it has edges, even if it contains
diagonal pairs. -/
theorem card_edgeSupport_le_two_mul (F : Finset (Sym2 V)) :
    #(edgeSupport F) ≤ 2 * #F := by
  rw [edgeSupport_eq_biUnion]
  calc
    #(F.biUnion Sym2.toFinset) ≤ ∑ e ∈ F, #e.toFinset := card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := sum_le_sum fun e _ ↦ by
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * #F := by simp [mul_comm]

variable [Fintype V]

/-- The total component count minus the number of vertices outside the support. For elementary
edge sets this is the number of nontrivial components. -/
noncomputable def elemComponents (F : Finset (Sym2 V)) : ℕ :=
  SimpleGraph.numComponents (F : Set (Sym2 V)) - (Fintype.card V - #(edgeSupport F))

/-- The nontrivial-component expression in terms of the total component count and support. -/
theorem elemComponents_def (F : Finset (Sym2 V)) :
    elemComponents F = SimpleGraph.numComponents (F : Set (Sym2 V)) -
      (Fintype.card V - #(edgeSupport F)) :=
  (rfl)

/-- The component-count expression for the number of cycles in an elementary edge set. -/
noncomputable def elemCycles (F : Finset (Sym2 V)) : ℕ :=
  elemComponents F - (#(edgeSupport F) - #F)

/-- The cycle-count expression in terms of the component, vertex, and edge counts. -/
theorem elemCycles_def (F : Finset (Sym2 V)) :
    elemCycles F = elemComponents F - (#(edgeSupport F) - #F) :=
  (rfl)

@[simp]
theorem elemComponents_empty : elemComponents (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemComponents, SimpleGraph.numComponents_empty, Nat.card_eq_fintype_card]

@[simp]
theorem elemCycles_empty : elemCycles (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemCycles]

/-- The number of covered vertices minus the number of edges is bounded by the
nontrivial-component expression. This bound also holds for sets containing diagonal pairs. -/
theorem card_edgeSupport_sub_card_le_elemComponents (F : Finset (Sym2 V)) :
    #(edgeSupport F) - #F ≤ elemComponents F := by
  have h := SimpleGraph.card_le_ncard_edgeSet_add_card_connectedComponent
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  have he : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet.ncard ≤ #F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard Set.sdiff_subset F.finite_toSet
  have hs : #(edgeSupport F) ≤ Fintype.card V := card_le_univ _
  rw [Nat.card_eq_fintype_card] at h
  rw [elemComponents_def, SimpleGraph.numComponents_def]
  omega

end Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An elementary edge set is a subset of `G.edgeFinset` with degree at most two everywhere,
such that the endpoints of an edge incident to a vertex of degree one both have degree one. -/
def IsElementary (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ x, edgeDegree F x ≤ 2 ∧
    (edgeDegree F x = 1 → ∀ e ∈ F, x ∈ e → ∀ y ∈ e, edgeDegree F y = 1)

/-- Characterization of the elementary edge-set predicate by its incidence counts. -/
theorem isElementary_iff (F : Finset (Sym2 V)) :
    G.IsElementary F ↔ F ⊆ G.edgeFinset ∧ ∀ x, edgeDegree F x ≤ 2 ∧
      (edgeDegree F x = 1 → ∀ e ∈ F, x ∈ e → ∀ y ∈ e, edgeDegree F y = 1) :=
  (Iff.rfl)

instance (F : Finset (Sym2 V)) : Decidable (G.IsElementary F) :=
  decidable_of_iff' _ (isElementary_iff G F)

variable {G} {F : Finset (Sym2 V)}

/-- An elementary edge set consists of edges of the ambient graph. -/
theorem IsElementary.subset_edgeFinset (hF : G.IsElementary F) : F ⊆ G.edgeFinset :=
  hF.1

/-- Each vertex of an elementary edge set has degree at most two. -/
theorem IsElementary.edgeDegree_le_two (hF : G.IsElementary F) (x : V) :
    edgeDegree F x ≤ 2 :=
  (hF.2 x).1

/-- Degree one propagates across each edge of an elementary edge set. -/
theorem IsElementary.edgeDegree_eq_one (hF : G.IsElementary F) {x y : V}
    (hx : edgeDegree F x = 1) {e : Sym2 V} (he : e ∈ F) (hxe : x ∈ e) (hye : y ∈ e) :
    edgeDegree F y = 1 :=
  (hF.2 x).2 hx e he hxe y hye

/-- The empty edge set is elementary. -/
@[simp]
theorem isElementary_empty : G.IsElementary ∅ := by
  simp [IsElementary]

/-- A single pair is an elementary edge set exactly when it is an edge of the graph. -/
@[simp]
theorem isElementary_singleton_iff (e : Sym2 V) :
    G.IsElementary {e} ↔ e ∈ G.edgeFinset := by
  constructor
  · intro h
    exact h.subset_edgeFinset (mem_singleton_self _)
  · intro he
    refine ⟨singleton_subset_iff.mpr he, fun x ↦ ⟨?_, ?_⟩⟩
    · simp only [edgeDegree_singleton]
      split_ifs <;> omega
    · intro _ e' he' _ y hy
      obtain rfl := mem_singleton.mp he'
      simp [hy]

/-- Being elementary is preserved on enlarging the ambient graph. -/
theorem IsElementary.mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (hF : G.IsElementary F) (h : G ≤ H) : H.IsElementary F :=
  ⟨hF.1.trans (edgeFinset_mono h), hF.2⟩

/-- For a subset of graph edges the incidence count is the degree in its spanning graph. -/
theorem edgeDegree_eq_degree_fromEdgeSet (hF : F ⊆ G.edgeFinset) (x : V) :
    edgeDegree F x = (fromEdgeSet (F : Set (Sym2 V))).degree x := by
  have hset : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    simpa only [← coe_edgeFinset, coe_subset] using hF
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  simp only [edgeDegree, edgeFinset, edgeSet_fromEdgeSet_of_subset hset, toFinset_coe]

/-- The sum of incidence counts on the support is twice the number of edges. -/
theorem sum_edgeDegree_eq_two_mul (hF : F ⊆ G.edgeFinset) :
    ∑ x ∈ edgeSupport F, edgeDegree F x = 2 * #F := by
  have hset : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    simpa only [← coe_edgeFinset, coe_subset] using hF
  have hsum := (fromEdgeSet (F : Set (Sym2 V))).sum_degrees_eq_twice_card_edges
  simp only [edgeFinset, edgeSet_fromEdgeSet_of_subset hset, toFinset_coe] at hsum
  simp_rw [← edgeDegree_eq_degree_fromEdgeSet hF] at hsum
  rw [← hsum]
  exact sum_subset (subset_univ _) fun x _ hx ↦ by
    simpa only [mem_edgeSupport, not_lt, Nat.le_zero] using hx

/-- An elementary edge set has no more edges than covered vertices. -/
theorem IsElementary.card_le_card_edgeSupport (hF : G.IsElementary F) :
    #F ≤ #(edgeSupport F) := by
  have hsum := sum_edgeDegree_eq_two_mul hF.subset_edgeFinset
  have hle : ∑ x ∈ edgeSupport F, edgeDegree F x ≤ ∑ _x ∈ edgeSupport F, 2 :=
    sum_le_sum fun x _ ↦ hF.edgeDegree_le_two x
  simp only [sum_const, smul_eq_mul] at hle
  omega

end SimpleGraph
