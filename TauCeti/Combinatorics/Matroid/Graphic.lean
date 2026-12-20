/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Matroid.Loop
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# The cycle matroid of a simple graph

The cycle matroid of a simple graph `G` on a type `V` is the matroid on `Sym2 V` whose ground set
is the edge set of `G` and whose independent sets are the edge sets of the forests in `G`.
Edges of `G` can be deleted and contracted in this matroid, so that contraction needs no
multigraphs, and it is through this matroid that invariants of matroids, such as the Tutte
polynomial, are evaluated on graphs. In the cycle matroid of a graph on `n` vertices, a set `A`
of edges has rank `n - c(A)`, where `c(A) = SimpleGraph.numComponents A` is the number of
connected components of the graph on all of `V` with edge set `A`.

The independence axioms are facts about forests: a subgraph of a forest is a forest, a forest
with more edges than another finite forest has an edge joining two of the latter's components
(`SimpleGraph.IsAcyclic.exists_adj_not_reachable_of_ncard_lt`), and a cycle uses finitely many
edges (`SimpleGraph.isAcyclic_fromEdgeSet_iff_forall_finite`). Finiteness of `V` is assumed only
in the rank formula.

## Main definitions

* `Matroid.IsGraphicMatroid M G`: `M` is the cycle matroid of `G`, that is, its ground set is
  `G.edgeSet` and its independent sets are the edge sets of the forests in `G`.
* `SimpleGraph.cycleMatroid G`: the cycle matroid of `G`.

## Main results

* `SimpleGraph.exists_isGraphicMatroid`: every simple graph has a cycle matroid, and
  `Matroid.IsGraphicMatroid.eq`: it is unique, so that
  `SimpleGraph.isGraphicMatroid_iff_eq_cycleMatroid`: the cycle matroids of `G` are
  `G.cycleMatroid`.
* `Matroid.IsGraphicMatroid.loopless`: a cycle matroid has no loops.
* `SimpleGraph.mem_cycleMatroid_closure_iff`: if every nondiagonal pair in `A` is an edge of
  `G`, the closure consists of the edges of `G` whose ends are connected in `fromEdgeSet A`.
* `Matroid.IsGraphicMatroid.eRk_add_numComponents`: on `n` vertices, `r(A) + c(A) = n` for every
  set `A` of edges, and `Matroid.IsGraphicMatroid.toNat_eRk_add_numComponents`, the same with the
  natural-number rank.

## References

* James Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011, Chapter 1.
* Federico Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook
  of Enumerative Combinatorics*, CRC Press, 2015, §7.3.
-/

public section

open Set SimpleGraph

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The augmentation axiom of the cycle matroid: a finite forest in `G` with fewer edges than a
second forest in `G` extends to a forest by an edge of the second. -/
private theorem exists_insert_isAcyclic_of_ncard_lt {I J : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic) (hIfin : I.Finite)
    (hJ : J ⊆ G.edgeSet ∧ (fromEdgeSet J).IsAcyclic) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ G.edgeSet ∧ (fromEdgeSet (insert e I)).IsAcyclic) := by
  have hIe : (fromEdgeSet I).edgeSet = I := edgeSet_fromEdgeSet_of_subset hI.1
  have hJe : (fromEdgeSet J).edgeSet = J := edgeSet_fromEdgeSet_of_subset hJ.1
  obtain ⟨u, v, huv, hnr⟩ := hJ.2.exists_adj_not_reachable_of_ncard_lt (hIe ▸ hIfin)
    (by rwa [hIe, hJe])
  rw [fromEdgeSet_adj] at huv
  refine ⟨s(u, v), huv.1, fun h ↦ hnr (((fromEdgeSet_adj _).2 ⟨h, huv.2⟩).reachable),
    insert_subset (hJ.1 huv.1) hI.1, ?_⟩
  rw [insert_eq, fromEdgeSet_union, sup_comm]
  exact hI.2.sup_edge_of_not_reachable hnr

/-- The cycle matroid of `G`: the matroid on `Sym2 V` with ground set `G.edgeSet` whose
independent sets are the edge sets of the forests in `G`. -/
noncomputable def cycleMatroid : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinitaryCardAugment G.edgeSet
    (fun I ↦ I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic)
    ⟨empty_subset _, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.anti (fromEdgeSet_mono hIJ)⟩)
    (fun _ _ hI hIfin hJ _ hlt ↦ G.exists_insert_isAcyclic_of_ncard_lt hI hIfin hJ hlt)
    (fun I h ↦ ⟨fun e he ↦ (h {e} (singleton_subset_iff.2 he) (finite_singleton e)).1 rfl,
      isAcyclic_fromEdgeSet_iff_forall_finite.2 fun J hJ hJfin ↦ (h J hJ hJfin).2⟩)
    (fun _ h ↦ h.1)).matroid

/-- The ground set of the cycle matroid is the edge set of the graph. -/
@[simp]
theorem cycleMatroid_ground : G.cycleMatroid.E = G.edgeSet := (rfl)

/-- A set of edges is independent in the cycle matroid exactly when it is the edge set of a forest
in the graph. -/
@[simp]
theorem cycleMatroid_indep_iff {I : Set (Sym2 V)} :
    G.cycleMatroid.Indep I ↔ I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic := by
  simp [cycleMatroid]

-- Test closure on a forest basis by adjoining the candidate edge.
private theorem mem_cycleMatroid_closure_iff_of_isBasis' {I A : Set (Sym2 V)}
    (hI : G.cycleMatroid.IsBasis' I A) {u v : V} :
    s(u, v) ∈ G.cycleMatroid.closure A ↔ G.Adj u v ∧ (fromEdgeSet I).Reachable u v := by
  obtain ⟨hsub, hac⟩ := G.cycleMatroid_indep_iff.mp hI.indep
  rw [← hI.closure_eq_closure, hI.indep.mem_closure_iff', cycleMatroid_indep_iff, insert_subset_iff]
  rw [← union_singleton, fromEdgeSet_union, ← edge, isAcyclic_sup_fromEdgeSet_iff]
  grind [cycleMatroid_ground, mem_edgeSet, Adj.reachable, fromEdgeSet_adj]

/-- Suppose every nondiagonal pair in `A` is an edge of `G`. A pair belongs to the cycle
matroid closure of `A` exactly when it is an edge of `G` and its ends are connected in
`fromEdgeSet A`. -/
theorem mem_cycleMatroid_closure_iff {A : Set (Sym2 V)} (hA : fromEdgeSet A ≤ G) {u v : V} :
    s(u, v) ∈ G.cycleMatroid.closure A ↔ G.Adj u v ∧ (fromEdgeSet A).Reachable u v := by
  obtain ⟨I, hI⟩ := G.cycleMatroid.exists_isBasis' A
  rw [G.mem_cycleMatroid_closure_iff_of_isBasis' hI]
  refine and_congr_right fun _ ↦ ⟨.mono (fromEdgeSet_mono hI.subset), fun h ↦ ?_⟩
  -- Each edge of `fromEdgeSet A` is in the closure, so its ends can be joined in the basis.
  refine h.of_forall_adj_reachable fun a b hab ↦ ?_
  have hcl := G.cycleMatroid.mem_closure_of_mem' ((fromEdgeSet_adj A).mp hab).1
    (by rw [cycleMatroid_ground, mem_edgeSet]; exact hA hab)
  exact ((G.mem_cycleMatroid_closure_iff_of_isBasis' hI).mp hcl).2

/-- The cycle matroid of a graph with finitely many edges is finite. -/
instance [Finite G.edgeSet] : G.cycleMatroid.Finite :=
  ⟨by rw [cycleMatroid_ground]; exact toFinite _⟩

end SimpleGraph

namespace Matroid

variable {V : Type*} {M M' : Matroid (Sym2 V)} {G : SimpleGraph V}

/-- `M` is the cycle matroid of the simple graph `G`: its ground set is the edge set of `G`, and a
set of edges is independent exactly when it is the edge set of a forest in `G`. -/
structure IsGraphicMatroid (M : Matroid (Sym2 V)) (G : SimpleGraph V) : Prop where
  /-- The ground set of a cycle matroid is the edge set of the graph. -/
  ground_eq : M.E = G.edgeSet
  /-- The independent sets of a cycle matroid are the edge sets of the forests in the graph. -/
  indep_iff {I : Set (Sym2 V)} : M.Indep I ↔ I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic

namespace IsGraphicMatroid

/-- A simple graph has at most one cycle matroid. -/
theorem eq (h : M.IsGraphicMatroid G) (h' : M'.IsGraphicMatroid G) : M = M' :=
  ext_indep (h.ground_eq.trans h'.ground_eq.symm) fun _ _ ↦ h.indep_iff.trans h'.indep_iff.symm

/-- The cycle matroid of a graph with finitely many edges is finite. -/
theorem finite (h : M.IsGraphicMatroid G) [Finite G.edgeSet] : M.Finite :=
  ⟨h.ground_eq ▸ toFinite _⟩

/-- A cycle matroid has no loops: a single edge is a forest. -/
theorem loopless (h : M.IsGraphicMatroid G) : M.Loopless := by
  refine loopless_iff_forall_isNonloop.2 fun e he ↦ indep_singleton.1 <| h.indep_iff.2
    ⟨singleton_subset_iff.2 (h.ground_eq ▸ he), ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : s(u, v) ∈ G.edgeSet := h.ground_eq ▸ he
    rw [← bot_sup_eq (fromEdgeSet _)]
    exact isAcyclic_bot.sup_edge_of_not_reachable (reachable_bot.not.2 (G.mem_edgeSet.1 huv).ne)

/-- **The rank of a set of edges.** In the cycle matroid of a graph on `n` vertices, a set `A` of
edges has rank `n - c(A)`, where `c(A)` is the number of connected components of the graph on all
the vertices with edge set `A`. -/
theorem eRk_add_numComponents [Finite V] (h : M.IsGraphicMatroid G) {A : Set (Sym2 V)}
    (hA : A ⊆ G.edgeSet) : M.eRk A + numComponents A = Nat.card V := by
  -- The edge set of a spanning forest of the graph with edge set `A` is a basis of `A`.
  obtain ⟨F, hF⟩ := (fromEdgeSet A).exists_isSpanningForest
  have hFA : F.edgeSet ⊆ A := fun e he ↦ by
    have he' := edgeSet_mono hF.le he
    rw [edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hbasis : M.IsBasis F.edgeSet A := by
    refine (h.indep_iff.2 ⟨hFA.trans hA, by rw [fromEdgeSet_edgeSet]; exact hF.isAcyclic⟩)
      |>.isBasis_of_maximal_subset hFA (fun J hJ hFJ hJA e he ↦ ?_) (h.ground_eq ▸ hA)
    obtain ⟨hJE, hJac⟩ := h.indep_iff.1 hJ
    have hle : fromEdgeSet J ≤ F := (isSpanningForest_iff_maximal.1 hF).le_of_ge
      ⟨fromEdgeSet_mono hJA, hJac⟩ (fromEdgeSet_edgeSet (G := F) ▸ fromEdgeSet_mono hFJ)
    exact edgeSet_mono hle ((edgeSet_fromEdgeSet_of_subset hJE).symm ▸ he)
  rw [hbasis.eRk_eq_encard, ← F.edgeSet.toFinite.cast_ncard_eq, numComponents_def,
    ← hF.ncard_edgeSet_add_card_connectedComponent, Nat.cast_add]

/-- **The rank of a set of edges**, with the natural-number rank: in the cycle matroid of a graph
on `n` vertices, `r(A) + c(A) = n` for every set `A` of edges. -/
theorem toNat_eRk_add_numComponents [Finite V] (h : M.IsGraphicMatroid G) {A : Set (Sym2 V)}
    (hA : A ⊆ G.edgeSet) : (M.eRk A).toNat + numComponents A = Nat.card V := by
  have hr := h.eRk_add_numComponents hA
  have hne : M.eRk A ≠ ⊤ := fun htop ↦ by simp [htop] at hr
  rw [← ENat.natCast_toNat hne] at hr
  exact_mod_cast hr

end IsGraphicMatroid

end Matroid

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `G.cycleMatroid` is the cycle matroid of `G`. -/
theorem isGraphicMatroid_cycleMatroid : G.cycleMatroid.IsGraphicMatroid G :=
  ⟨G.cycleMatroid_ground, G.cycleMatroid_indep_iff⟩

/-- The cycle matroid has no loops. -/
instance : G.cycleMatroid.Loopless :=
  G.isGraphicMatroid_cycleMatroid.loopless

/-- Every simple graph has a cycle matroid; it is unique by `Matroid.IsGraphicMatroid.eq`. -/
theorem exists_isGraphicMatroid : ∃ M : Matroid (Sym2 V), M.IsGraphicMatroid G :=
  ⟨G.cycleMatroid, G.isGraphicMatroid_cycleMatroid⟩

/-- A matroid is the cycle matroid of `G` exactly when it is `G.cycleMatroid`. -/
theorem isGraphicMatroid_iff_eq_cycleMatroid {M : Matroid (Sym2 V)} :
    M.IsGraphicMatroid G ↔ M = G.cycleMatroid :=
  ⟨fun h ↦ h.eq G.isGraphicMatroid_cycleMatroid, fun h ↦ h ▸ G.isGraphicMatroid_cycleMatroid⟩

end SimpleGraph
