/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Cycle.Forest
public import TauCeti.Geometry.Group.RelativelyHyperbolic.Basic
public import TauCeti.GroupTheory.GTree.Basic
import TauCeti.Combinatorics.Graph.Serre.Cycle.SpanningTree

/-!
# Relative hyperbolicity from actions on trees

A group that acts on a tree without inversions, with finitely many orbits of edges and finite edge
stabilizers, is hyperbolic relative to the set of infinite vertex stabilizers.

## Main results

* `TauCeti.GTree.isRelativelyHyperbolicGraphAction`: the action on the simple graph of a tree
  satisfies the conditions in the definition of relative hyperbolicity.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §2.
* J.-P. Serre, *Trees*, Chapter I, §5.
-/

public section

open Function MulAction Set

universe u v w

namespace TauCeti

variable {G : Type w} [Group G]

/-- Let `G` act on a tree without inversions, with finitely many orbits of darts and finite
stabilizers of darts. Then the action on the simple graph of the tree satisfies the conditions in
the definition of relative hyperbolicity. -/
theorem GTree.isRelativelyHyperbolicGraphAction (T : GTree.{u, v} G) [Finite T.quotient.E]
    (hT : ∀ e : T.E, Finite (stabilizer G e)) :
    IsRelativelyHyperbolicGraphAction G (T.supportGraph univ) := by
  have htree : (T.supportGraph univ).IsTree := by
    simpa using T.isTree.spanningTree.isTree_supportGraph
  have hedge : (T.supportGraph univ).edgeSet = range fun e ↦ s(T.src e, T.tgt e) := by
    rw [T.supportGraph_edgeSet_of_src_ne_tgt _ fun e _ ↦ T.isAcyclic.src_ne_tgt e, image_univ]
  have hsmul (g : G) (e : T.E) :
      s(T.src e, T.tgt e).map (g • ·) = s(T.src (g • e), T.tgt (g • e)) := by simp
  refine ⟨fun g v w hvw ↦ ?_, htree.connected, htree.isAcyclic.isFine,
    ⟨0, htree.isAcyclic.isRipsHyperbolicWith_zero⟩, ?_, ?_⟩
  · rw [← SimpleGraph.mem_edgeSet, hedge] at hvw ⊢
    obtain ⟨e, he⟩ := hvw
    exact ⟨g • e, (hsmul g e).symm.trans (congrArg (Sym2.map (g • ·)) he)⟩
  · -- Lifts of the darts of the quotient graph represent all edges.
    have hsurj := T.quotientMap_mapE_surjective
    refine ⟨range fun y ↦ s(T.src (surjInv hsurj y), T.tgt (surjInv hsurj y)),
      finite_range _, ?_⟩
    rw [hedge]
    rintro _ ⟨e, rfl⟩
    obtain ⟨g, hg⟩ := GTree.quotientMap_mapE_eq_iff.1 (surjInv_eq hsurj (T.quotientMap.mapE e)).symm
    exact ⟨g, _, by rw [hsmul, hg]⟩
  · -- The group acts without inversions, so an element that fixes an edge fixes its darts.
    rw [hedge]
    rintro _ ⟨e, rfl⟩
    refine (toFinite (stabilizer G e : Set G)).subset fun g hg ↦ ?_
    rw [mem_ofPred_eq, hsmul, Sym2.eq_iff] at hg
    obtain ⟨hs, ht⟩ | ⟨hs, ht⟩ := hg
    · exact T.isAcyclic.eq_of_src_eq_of_tgt_eq hs ht
    · rw [GTree.src_smul] at hs
      rw [GTree.tgt_smul] at ht
      exact (T.smul_tgt_ne_src_of_smul_src_eq_tgt hs ht).elim

end TauCeti
