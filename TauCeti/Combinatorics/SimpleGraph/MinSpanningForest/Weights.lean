/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic

import Mathlib.Logic.Equiv.Set

/-!
# Edge weights of minimum spanning forests

Two minimum spanning forests have the same number of edges of each weight. The key observation
is that a symmetric exchange between two minimum spanning forests must exchange edges of equal
weight. Repeating these exchanges makes their edge sets agree, preserving every weight count.
In particular, injective edge weights imply uniqueness of the minimum spanning forest.

The results allow disconnected graphs and weights in any partially ordered cancellative
commutative monoid, including negative weights in an ordered group.

## Main results

* `SimpleGraph.IsMinSpanningForest.exists_symm_exchange`: symmetric exchanges can preserve
  minimality in both forests and exchange edges of equal weight.
* `SimpleGraph.IsMinSpanningForest.eq_of_injOn`: uniqueness for injective edge weights.
* `SimpleGraph.IsMinSpanningForest.ncard_weight_eq`: equality of all edge-weight multiplicities.

## References

* Jeff Erickson, *Algorithms*, first edition, 2019, Chapter 7, Lemma 7.1, for uniqueness.

The exchange induction also occurs for matroid bases in
`TauCeti.Combinatorics.Matroid.MaxWeightBase`. Here it is applied directly to graph edges using
`SimpleGraph.IsSpanningForest.exists_symm_exchange`.
-/

public section

open Set

namespace SimpleGraph.IsMinSpanningForest

variable {V R : Type*} [Finite V] [AddCommMonoid R] [PartialOrder R]
  [IsOrderedCancelAddMonoid R] {w : Sym2 V → R} {F F' G : SimpleGraph V}

/-- Minimality prevents an exchange from replacing an edge by a lighter one. -/
private theorem le_of_exchange (hF : IsMinSpanningForest w F G) {e f : Sym2 V}
    (he : e ∉ F.edgeSet) (hf : f ∈ F.edgeSet)
    (hE : (F.deleteEdges {f} ⊔ fromEdgeSet {e}).IsSpanningForest G)
    (heG : e ∈ G.edgeSet) : w f ≤ w e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv := (mem_edgeSet _).mp heG
    have hnot : ¬(F.deleteEdges {f}).Adj u v :=
      fun h ↦ he ((mem_edgeSet _).mpr (deleteEdges_le _ h))
    have hle := hF.totalWeight_le hE
    rw [← edge, totalWeight_sup_edge w huv.ne hnot,
      ← totalWeight_deleteEdges_add w hf] at hle
    exact le_of_add_le_add_left hle

/-- For minimum spanning forests `F`, `F'` and an edge `e` of `F'` not in `F`, there is an edge
`f` of `F` not in `F'` with `w e = w f` such that replacing `f` by `e` in `F`, and `e` by `f`
in `F'`, gives minimum spanning forests. -/
theorem exists_symm_exchange (hF : IsMinSpanningForest w F G)
    (hF' : IsMinSpanningForest w F' G) {e : Sym2 V}
    (he : e ∈ F'.edgeSet) (heF : e ∉ F.edgeSet) :
    ∃ f ∈ F.edgeSet, f ∉ F'.edgeSet ∧ w e = w f ∧
      IsMinSpanningForest w (F.deleteEdges {f} ⊔ fromEdgeSet {e}) G ∧
      IsMinSpanningForest w (F'.deleteEdges {e} ⊔ fromEdgeSet {f}) G := by
  obtain ⟨f, hf, hfF', hE, hE'⟩ :=
    hF.isSpanningForest.exists_symm_exchange hF'.isSpanningForest he heF
  have heG := edgeSet_mono hF'.isSpanningForest.le he
  have hfG := edgeSet_mono hF.isSpanningForest.le hf
  have hw : w e = w f :=
    (hF'.le_of_exchange hfF' he hE' hfG).antisymm (hF.le_of_exchange heF hf hE heG)
  have hmin {H : SimpleGraph V} (hH : IsMinSpanningForest w H G) {a b : Sym2 V}
      (ha : a ∈ H.edgeSet) (hb : b ∉ H.edgeSet) (hbG : b ∈ G.edgeSet)
      (hab : w b = w a) (hK : (H.deleteEdges {a} ⊔ fromEdgeSet {b}).IsSpanningForest G) :
      IsMinSpanningForest w (H.deleteEdges {a} ⊔ fromEdgeSet {b}) G := by
    induction b using Sym2.ind with
    | _ u v =>
      apply hH.of_totalWeight_le hK
      rw [← edge]
      exact totalWeight_deleteEdges_sup_edge_le ha ((mem_edgeSet _).mp hbG).ne
        (fun h ↦ hb ((mem_edgeSet _).mpr (deleteEdges_le _ h))) hab.le
  exact ⟨f, hf, hfF', hw, hmin hF hf heF heG hw hE,
    hmin hF' he hfF' hfG hw.symm hE'⟩

/-- Injectivity of the weight on the ambient graph's edges implies uniqueness of its minimum
spanning forest. -/
theorem eq_of_injOn (hF : IsMinSpanningForest w F G) (hF' : IsMinSpanningForest w F' G)
    (hw : InjOn w G.edgeSet) : F = F' := by
  suffices hle : F' ≤ F from
    ((isSpanningForest_iff_maximal.mp hF'.isSpanningForest).eq_of_le
      ⟨hF.isSpanningForest.le, hF.isSpanningForest.isAcyclic⟩ hle).symm
  rw [← edgeSet_subset_edgeSet]
  intro e he
  by_contra heF
  obtain ⟨f, hf, hfF', hef, -, -⟩ := hF.exists_symm_exchange hF' he heF
  exact hfF' (hw (edgeSet_mono hF'.isSpanningForest.le he)
    (edgeSet_mono hF.isSpanningForest.le hf) hef ▸ he)

/-- Two minimum spanning forests have the same number of edges of each weight. -/
theorem ncard_weight_eq (hF : IsMinSpanningForest w F G)
    (hF' : IsMinSpanningForest w F' G) (r : R) :
    {e ∈ F.edgeSet | w e = r}.ncard = {e ∈ F'.edgeSet | w e = r}.ncard := by
  classical
  induction hn : (F'.edgeSet \ F.edgeSet).ncard generalizing F' with
  | zero =>
    have hsub : F' ≤ F := edgeSet_subset_edgeSet.mp <| sdiff_eq_empty.mp <|
      (ncard_eq_zero (toFinite _)).mp hn
    obtain rfl := (isSpanningForest_iff_maximal.mp hF'.isSpanningForest).eq_of_le
      ⟨hF.isSpanningForest.le, hF.isSpanningForest.isAcyclic⟩ hsub
    rfl
  | succ n ih =>
    obtain ⟨e, he, heF⟩ : (F'.edgeSet \ F.edgeSet).Nonempty :=
      nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨f, hf, hfF', hw, -, hEmin⟩ := hF.exists_symm_exchange hF' he heF
    let E := F'.deleteEdges {e} ⊔ fromEdgeSet {f}
    have hE : E.edgeSet = insert f (F'.edgeSet \ {e}) := by
      simp only [E, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]
      have hfdiag := F.not_isDiag_of_mem_edgeSet hf
      ext a
      simp only [mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff, Sym2.mem_diagSet]
      grind
    have hdiff : E.edgeSet \ F.edgeSet = (F'.edgeSet \ F.edgeSet) \ {e} := by
      rw [hE]
      ext a
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      grind
    have hind := ih hEmin (by
      rw [hdiff, ncard_sdiff_singleton_of_mem (s := F'.edgeSet \ F.edgeSet) ⟨he, heF⟩, hn]
      omega)
    have hcount : {a ∈ F'.edgeSet | w a = r}.ncard = {a ∈ E.edgeSet | w a = r}.ncard := by
      rw [hE]
      exact ((Equiv.swap_bijOn_exchange he hfF').inter_mapsTo
        (s₂ := {a | w a = r}) (t₂ := {a | w a = r})
        (fun a ha ↦ by simpa only [mem_ofPred_eq, Equiv.apply_swap_eq_self hw] using ha)
        (fun a ha ↦ by simpa only [mem_preimage, mem_ofPred_eq,
          Equiv.apply_swap_eq_self hw] using ha.2)).ncard_eq
    exact hind.trans hcount.symm

end SimpleGraph.IsMinSpanningForest
