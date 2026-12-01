/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic

/-!
# Edge partitions from ear decompositions

An ear decomposition partitions the actual edges of its final multigraph between its initial
graph and its displayed ears. This file packages the coverage and disjointness properties from the
basic ear API as an equivalence that retains the unique ear index of every non-initial edge.

This is the edge-partition form of the coverage property in R. Diestel, *Graph Theory*, 6th ed.,
Graduate Texts in Mathematics 173, Springer, 2025, Section 3.1.
-/

public section

universe u v

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The initial graph of an ear decomposition is edge-disjoint from the union of the displayed
ears. -/
theorem disjoint_edgeSet_initial_iUnion_earAt (d : G.EarDecomposition H) :
    Disjoint E(d.initial) (⋃ i : Fin d.length, E((d.earAt i).2.toGraph)) :=
  Set.disjoint_iUnion_right.mpr d.disjoint_edgeSet_initial_earAt

/-- The actual edges of the final graph are partitioned between the initial graph and the
displayed ears, retaining the index of the unique ear containing each non-initial edge. -/
noncomputable def edgeSetEquivInitialSumEarAt (d : G.EarDecomposition H) :
    E(H) ≃ E(d.initial) ⊕ Σ i : Fin d.length, E((d.earAt i).2.toGraph) := by
  classical
  exact (Set.equivOfEq d.edgeSet_eq_union_iUnion).trans <|
    (Equiv.Set.union d.disjoint_edgeSet_initial_iUnion_earAt).trans <|
      Equiv.sumCongr (Equiv.refl _) (Set.unionEqSigmaOfDisjoint d.pairwise_disjoint_edgeSet_earAt)

/-- An initial edge is sent to the initial summand of the edge partition. -/
theorem edgeSetEquivInitialSumEarAt_apply_of_mem_initial (d : G.EarDecomposition H)
    {e : E(H)} (he : (e : β) ∈ E(d.initial)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inl ⟨e, he⟩ := by
  classical
  rw [edgeSetEquivInitialSumEarAt, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.Set.union_apply_left _ he]
  rfl

/-- An edge of a displayed ear is sent to that ear's summand of the edge partition. -/
theorem edgeSetEquivInitialSumEarAt_apply_of_mem_earAt (d : G.EarDecomposition H)
    (i : Fin d.length) {e : E(H)} (he : (e : β) ∈ E((d.earAt i).2.toGraph)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inr ⟨i, e, he⟩ := by
  classical
  rw [edgeSetEquivInitialSumEarAt, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.Set.union_apply_right _ (Set.mem_iUnion.mpr ⟨i, he⟩)]
  apply congrArg Sum.inr
  apply (Set.unionEqSigmaOfDisjoint d.pairwise_disjoint_edgeSet_earAt).symm.injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply]
  rfl

/-- Forgetting the partition tag after including an initial edge recovers its edge identity. -/
@[simp]
theorem coe_edgeSetEquivInitialSumEarAt_symm_apply_inl (d : G.EarDecomposition H)
    (e : E(d.initial)) :
    ((d.edgeSetEquivInitialSumEarAt.symm (Sum.inl e) : E(H)) : β) = e := by
  classical
  simp [edgeSetEquivInitialSumEarAt]

/-- Forgetting the partition tag after including an ear edge recovers its edge identity. -/
@[simp]
theorem coe_edgeSetEquivInitialSumEarAt_symm_apply_inr (d : G.EarDecomposition H)
    (e : Σ i : Fin d.length, E((d.earAt i).2.toGraph)) :
    ((d.edgeSetEquivInitialSumEarAt.symm (Sum.inr e) : E(H)) : β) = e.2 := by
  classical
  simp [edgeSetEquivInitialSumEarAt]

end Graph.EarDecomposition
