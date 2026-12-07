/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic

/-!
# Optimality criteria for minimum spanning forests

A spanning forest is minimum precisely when every edge of a forest path weighs at most as much
as the ambient edge joining the path's ends. Equivalently, every forest edge weighs at most as
much as any ambient edge joining the two sides separated by its deletion.

The two conditions are equivalent without finiteness or cancellation. On a finite vertex type
either condition implies minimality in an ordered commutative monoid. With finitely many forest
edges, the converse uses order reflection under addition to cancel the weight of the edges
unchanged by an exchange.

These criteria allow minimum spanning forests to be certified by individual edge comparisons,
and supply the optimality test used by greedy constructions.

## Main results

* `SimpleGraph.IsSpanningForest.cycle_condition_iff_cut_condition`: the two conditions agree.
* `SimpleGraph.IsSpanningForest.isMinSpanningForest_of_cycle`,
  `SimpleGraph.IsSpanningForest.isMinSpanningForest_of_cut`: either condition makes a spanning
  forest minimum.
* `SimpleGraph.IsMinSpanningForest.le_of_mem_path`,
  `SimpleGraph.IsMinSpanningForest.le_of_not_reachable`: a minimum spanning forest satisfies both
  conditions, when addition reflects weight comparisons.
* `SimpleGraph.isMinSpanningForest_iff_cycle`, `SimpleGraph.isMinSpanningForest_iff_cut`: the
  optimality criteria, for weights in a linearly ordered cancellative commutative monoid.

## References

* Bernhard Korte and Jens Vygen, *Combinatorial Optimization*, sixth edition, Springer, 2018,
  Theorem 6.3, for the optimality criteria on connected graphs with real weights.
* Alexander Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017,
  Chapter 1, for the cycle and cut optimality criteria.
-/

public section

namespace SimpleGraph

variable {V R : Type*} {F F' G : SimpleGraph V} {w : Sym2 V → R}

/-- The forest-path and fundamental-cut weight conditions are equivalent, with no finiteness
or algebraic assumptions on the weights. -/
theorem IsSpanningForest.cycle_condition_iff_cut_condition [LE R] (hF : F.IsSpanningForest G) :
    (∀ ⦃u v⦄, G.Adj u v → ∀ (p : F.Walk u v), p.IsPath →
      ∀ f ∈ p.edges, w f ≤ w s(u, v)) ↔
    (∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v →
      ¬(F.deleteEdges {f}).Reachable u v → w f ≤ w s(u, v)) := by
  constructor
  · intro h f _hf u v huv hsep
    obtain ⟨p, hp, -⟩ := hF.existsUnique_path huv.reachable
    exact h huv p hp f ((hp.mem_edges_iff_not_reachable_deleteEdges hF.isAcyclic).mpr hsep)
  · intro h u v huv p hp f hf
    exact h f (p.edges_subset_edgeSet hf) huv
      ((hp.mem_edges_iff_not_reachable_deleteEdges hF.isAcyclic).mp hf)

section OrderedMonoid

variable [Finite V] [AddCommMonoid R] [Preorder R] [AddLeftMono R]

-- A symmetric exchange improves agreement with the proposed optimum without raising weight.
private theorem exists_exchange_decreasing_difference (hF : F.IsSpanningForest G)
    (hcycle : ∀ ⦃u v⦄, G.Adj u v → ∀ (p : F.Walk u v), p.IsPath →
      ∀ f ∈ p.edges, w f ≤ w s(u, v))
    (hF' : F'.IsSpanningForest G) {e : Sym2 V} (he : e ∈ F'.edgeSet) (heF : e ∉ F.edgeSet) :
    ∃ H : SimpleGraph V, H.IsSpanningForest G ∧ totalWeight w H ≤ totalWeight w F' ∧
      (H.edgeSet \ F.edgeSet).ncard < (F'.edgeSet \ F.edgeSet).ncard := by
  obtain ⟨f, hf, hfF', hswap, hswap'⟩ := hF.exists_symm_exchange hF' he heF
  have hdiff :
      ((F'.deleteEdges {e} ⊔ fromEdgeSet {f}).edgeSet \ F.edgeSet) =
        (F'.edgeSet \ F.edgeSet) \ {e} := by
    rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]
    ext a
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    grind
  have hcard : ((F'.edgeSet \ F.edgeSet) \ {e}).ncard <
      (F'.edgeSet \ F.edgeSet).ncard :=
    Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr ⟨he, heF⟩) (Set.toFinite _)
  refine ⟨_, hswap', ?_, hdiff ▸ hcard⟩
  induction e using Sym2.ind with
  | _ u v =>
    induction f using Sym2.ind with
    | _ x y =>
      have huv : G.Adj u v := hF'.le ((mem_edgeSet _).mp he)
      have hxy : F.Adj x y := (mem_edgeSet _).mp hf
      obtain ⟨p, hp, -⟩ := hF.existsUnique_path huv.reachable
      rw [← edge] at hswap
      have hfp := (isSpanningForest_exchange_iff hF huv hf hp).mp hswap
      rw [← edge]
      exact totalWeight_deleteEdges_sup_edge_le he hxy.ne
        (fun h ↦ hfF' ((mem_edgeSet _).mpr (deleteEdges_le _ h))) (hcycle huv p hp _ hfp)

/-- A spanning forest satisfying the forest-path weight condition is minimum. Cancellation of
weights is not required. -/
theorem IsSpanningForest.isMinSpanningForest_of_cycle (hF : F.IsSpanningForest G)
    (hcycle : ∀ ⦃u v⦄, G.Adj u v → ∀ (p : F.Walk u v), p.IsPath →
      ∀ f ∈ p.edges, w f ≤ w s(u, v)) : IsMinSpanningForest w F G := by
  refine ⟨hF, fun F' hF' ↦ ?_⟩
  induction hn : (F'.edgeSet \ F.edgeSet).ncard using Nat.strong_induction_on generalizing F' with
  | ind n ih =>
    by_cases hsub : F'.edgeSet ⊆ F.edgeSet
    · have heq : F' = F := (isSpanningForest_iff_maximal.mp hF').eq_of_le
        ⟨hF.le, hF.isAcyclic⟩ (edgeSet_subset_edgeSet.mp hsub)
      simp [heq]
    · obtain ⟨e, he, heF⟩ := Set.not_subset.mp hsub
      obtain ⟨H, hH, hw, hlt⟩ := exists_exchange_decreasing_difference hF hcycle hF' he heF
      exact (ih _ (hn ▸ hlt) H hH rfl).trans hw

/-- A spanning forest satisfying the fundamental-cut weight condition is minimum, even without
cancellation of weights. -/
theorem IsSpanningForest.isMinSpanningForest_of_cut (hF : F.IsSpanningForest G)
    (hcut : ∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v →
      ¬(F.deleteEdges {f}).Reachable u v → w f ≤ w s(u, v)) : IsMinSpanningForest w F G :=
  hF.isMinSpanningForest_of_cycle (hF.cycle_condition_iff_cut_condition.mpr hcut)

end OrderedMonoid

section WeightReflection

variable [Finite F.edgeSet] [AddCommMonoid R] [LE R] [AddLeftReflectLE R]

/-- If the forest has finitely many edges and weight comparisons are reflected by addition, every
edge of the forest path between the ends of an ambient edge weighs at most as much as that edge. -/
theorem IsMinSpanningForest.le_of_mem_path (hF : IsMinSpanningForest w F G)
    {u v : V} (huv : G.Adj u v) {p : F.Walk u v} (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ p.edges) : w f ≤ w s(u, v) := by
  have hfF : f ∈ F.edgeSet := p.edges_subset_edgeSet hf
  have hsep : ¬(F.deleteEdges {f}).Reachable u v :=
    (hp.mem_edges_iff_not_reachable_deleteEdges hF.isSpanningForest.isAcyclic).mp hf
  have hswap : (F.deleteEdges {f} ⊔ edge u v).IsSpanningForest G :=
    (isSpanningForest_exchange_iff hF.isSpanningForest huv hfF hp).mpr hf
  exact le_of_totalWeight_le_deleteEdges_sup_edge hfF huv.ne (fun h ↦ hsep h.reachable)
    (hF.totalWeight_le hswap)

/-- If the forest has finitely many edges and weight comparisons are reflected by addition, every
forest edge `f` weighs at most as much as each ambient edge whose ends are separated by deleting
`f`. -/
theorem IsMinSpanningForest.le_of_not_reachable (hF : IsMinSpanningForest w F G)
    {f : Sym2 V} (hf : f ∈ F.edgeSet) {u v : V} (huv : G.Adj u v)
    (hsep : ¬(F.deleteEdges {f}).Reachable u v) : w f ≤ w s(u, v) :=
  hF.isSpanningForest.cycle_condition_iff_cut_condition.mp
    (fun _ _ h _ hp _ hf ↦ hF.le_of_mem_path h hp hf) f hf huv hsep

end WeightReflection

section Cancellation

variable [Finite V] [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- **The cycle optimality criterion.** A spanning forest is minimum if and only if every edge
of each forest path weighs at most as much as the ambient edge joining its ends. -/
theorem isMinSpanningForest_iff_cycle (hF : F.IsSpanningForest G) :
    IsMinSpanningForest w F G ↔
      ∀ ⦃u v⦄, G.Adj u v → ∀ (p : F.Walk u v), p.IsPath →
        ∀ f ∈ p.edges, w f ≤ w s(u, v) :=
  ⟨fun h _ _ huv _ hp _ hf ↦ h.le_of_mem_path huv hp hf, hF.isMinSpanningForest_of_cycle⟩

/-- **The cut optimality criterion.** A spanning forest is minimum if and only if every forest
edge weighs at most as much as any ambient edge whose ends are separated by its deletion. -/
theorem isMinSpanningForest_iff_cut (hF : F.IsSpanningForest G) :
    IsMinSpanningForest w F G ↔
      ∀ f ∈ F.edgeSet, ∀ ⦃u v⦄, G.Adj u v →
        ¬(F.deleteEdges {f}).Reachable u v → w f ≤ w s(u, v) :=
  (isMinSpanningForest_iff_cycle hF).trans hF.cycle_condition_iff_cut_condition

end Cancellation

end SimpleGraph
