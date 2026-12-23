/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Elementary edge sets

An elementary edge set is a spanning collection of graph edges whose nontrivial components are
single edges or cycles.  The degree and support definitions here are the bookkeeping used by the
Harary and Sachs expansions of a graph's characteristic polynomial.

The support counts only vertices incident to an edge of the set.  The component counts include the
isolated vertices in `SimpleGraph.numComponents`, and subtract those isolated vertices to retain
only nontrivial components.  The cycle count then subtracts the contribution of a single edge from
each nontrivial component.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree of a vertex in a finite set of unordered pairs. -/
noncomputable def edgeDegree (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (fromEdgeSet (F : Set (Sym2 V))).degree v

/-- The vertices incident to an edge in `F`. -/
noncomputable def edgeSupport (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < edgeDegree F v

@[simp]
theorem mem_edgeSupport (F : Finset (Sym2 V)) (v : V) :
    v ∈ edgeSupport F ↔ 0 < edgeDegree F v := by
  simp [edgeSupport]

@[simp]
theorem edgeDegree_empty (v : V) : edgeDegree (∅ : Finset (Sym2 V)) v = 0 := by
  simp [edgeDegree]

@[simp]
theorem edgeSupport_empty : edgeSupport (∅ : Finset (Sym2 V)) = ∅ := by
  ext v
  simp

/-- A finite edge set is elementary when it is a subgraph and every nontrivial component is an edge
or a cycle.  The last condition is expressed locally at the degree-one vertices. -/
def IsElementary (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (∀ v, edgeDegree F v ≤ 2) ∧
    (∀ ⦃u v : V⦄, s(u, v) ∈ F → edgeDegree F u = 1 → edgeDegree F v = 1)

noncomputable instance instDecidableIsElementary (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    Decidable (G.IsElementary F) := Classical.propDecidable _

theorem IsElementary.subset_edgeSet {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) : (F : Set (Sym2 V)) ⊆ G.edgeSet := hF.1

theorem IsElementary.degree_le_two {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) (v : V) : edgeDegree F v ≤ 2 := hF.2.1 v

theorem IsElementary.degree_one_of_mem {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) {u v : V} (hev : s(u, v) ∈ F) (hu : edgeDegree F u = 1) :
    edgeDegree F v = 1 := hF.2.2 hev hu

theorem IsElementary.degree_one_of_mem' {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) {u v : V} (hev : s(u, v) ∈ F) (hv : edgeDegree F v = 1) :
    edgeDegree F u = 1 := by
  exact hF.degree_one_of_mem (by simpa only [Sym2.eq_swap] using hev) hv

omit [Fintype V] [DecidableEq V] in
private theorem edgeSet_fromEdgeSet_eq {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
  rw [edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff]
  constructor
  · exact fun h ↦ h.1
  · intro he
    exact ⟨he, fun hdiag ↦ (not_isDiag_of_mem_edgeSet G (hF he)) hdiag⟩

private theorem sum_edgeDegree {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) : ∑ v, edgeDegree F v = 2 * F.card := by
  classical
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have hE : @edgeFinset V H H.fintypeEdgeSet = F := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, edgeSet_fromEdgeSet_eq hF]
  change ∑ v, H.degree v = 2 * F.card
  calc
    ∑ v, H.degree v = 2 * (@edgeFinset V H H.fintypeEdgeSet).card :=
      H.sum_degrees_eq_twice_card_edges
    _ = 2 * F.card := by rw [hE]

private theorem sum_edgeDegree_support (F : Finset (Sym2 V)) :
    ∑ v ∈ edgeSupport F, edgeDegree F v = ∑ v, edgeDegree F v := by
  classical
  rw [show edgeSupport F = (Finset.univ.filter fun v ↦ 0 < edgeDegree F v) by rfl,
    Finset.sum_filter_of_ne]
  intro v _ hv
  exact Nat.pos_of_ne_zero hv

private theorem card_edgeSupport_le_sum_edgeDegree (F : Finset (Sym2 V)) :
    (edgeSupport F).card ≤ ∑ v, edgeDegree F v := by
  calc
    (edgeSupport F).card = ∑ _v ∈ edgeSupport F, 1 := by simp
    _ ≤ ∑ v ∈ edgeSupport F, edgeDegree F v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (mem_edgeSupport F v).mp hv
    _ = ∑ v, edgeDegree F v := sum_edgeDegree_support F

private theorem sum_edgeDegree_le_two_mul_card_edgeSupport {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : G.IsElementary F) :
    ∑ v, edgeDegree F v ≤ 2 * (edgeSupport F).card := by
  rw [← sum_edgeDegree_support F]
  calc
    ∑ v ∈ edgeSupport F, edgeDegree F v ≤ ∑ _v ∈ edgeSupport F, 2 := by
      apply Finset.sum_le_sum
      intro v _
      exact hF.degree_le_two v
    _ = 2 * (edgeSupport F).card := by simp [mul_comm]

/-- An elementary edge set covers at least as many vertices as it has edges, and at most twice as
many. -/
theorem IsElementary.card_le_card_edgeSupport {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) : F.card ≤ (edgeSupport F).card ∧
      (edgeSupport F).card ≤ 2 * F.card := by
  have hsum : ∑ v, edgeDegree F v = 2 * F.card := sum_edgeDegree hF.subset_edgeSet
  have hleft : (edgeSupport F).card ≤ 2 * F.card := by
    rw [← hsum]
    exact card_edgeSupport_le_sum_edgeDegree F
  have hright : 2 * F.card ≤ 2 * (edgeSupport F).card := by
    rw [← hsum]
    exact sum_edgeDegree_le_two_mul_card_edgeSupport hF
  omega

/-- The number of nontrivial components represented by an edge set. -/
noncomputable def elemComponents (F : Finset (Sym2 V)) : ℕ :=
  numComponents (F : Set (Sym2 V)) - (Fintype.card V - (edgeSupport F).card)

/-- The number of cycle components represented by an edge set. -/
noncomputable def elemCycles (F : Finset (Sym2 V)) : ℕ :=
  elemComponents F - ((edgeSupport F).card - F.card)

@[simp]
theorem elemComponents_empty : elemComponents (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemComponents]

@[simp]
theorem elemCycles_empty : elemCycles (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemCycles]

theorem elemCycles_le_elemComponents (F : Finset (Sym2 V)) : elemCycles F ≤ elemComponents F := by
  exact Nat.sub_le _ _

end SimpleGraph
