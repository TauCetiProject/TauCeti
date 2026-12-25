/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Star

/-!
# Cliques in line graphs of triangle-free graphs

The edges incident to one vertex form a clique in the line graph. In the absence of triangles
these stars account for every nonempty clique, even for infinite graphs. For a finite edge set
this identifies the clique number with the largest number of edges incident to a vertex,
the lower bound in Kőnig's edge-colouring theorem.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set G.edgeSet}

/-- A star of edges is a clique in the line graph. -/
@[simp]
theorem isClique_lineGraph_incidenceSetEdges (G : SimpleGraph V) (v : V) :
    G.lineGraph.IsClique (G.incidenceSetEdges v) :=
  fun _ he _ hf ↦ lineGraph_adj_of_mem_incidenceSetEdges he hf

/-- In a triangle-free graph, a nonempty family of pairwise intersecting edges is contained
in a star. The nonemptiness condition allows the vertex type to be empty. -/
theorem CliqueFree.isClique_lineGraph_iff (hG : G.CliqueFree 3) (hs : s.Nonempty) :
    G.lineGraph.IsClique s ↔ ∃ v, s ⊆ G.incidenceSetEdges v := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ (G.isClique_lineGraph_incidenceSetEdges v).subset hv⟩
  rcases s.subsingleton_or_nontrivial with hsub | ⟨e, he, f, hf, hef⟩
  · obtain ⟨e, he⟩ := hs
    refine ⟨e.val.out.1, fun g hg ↦ ?_⟩
    rw [hsub hg he, mem_incidenceSetEdges]
    exact Sym2.out_fst_mem _
  obtain ⟨-, v, hve, hvf⟩ := lineGraph_adj_iff_exists.mp (h he hf hef)
  refine ⟨v, fun g hg ↦ ?_⟩
  rw [mem_incidenceSetEdges]
  by_contra hvg
  rcases exists_common_or_triangle_of_pairwise_adj (h he hf hef)
      (h he hg (by rintro rfl; contradiction)) (h hf hg (by rintro rfl; contradiction)) with
    ⟨w, hwe, hwf, hwg⟩ | ⟨a, b, c, -, -, -, he', hf', hg'⟩
  · -- Two distinct edges determine their common endpoint uniquely.
    have hvw : v ≠ w := by rintro rfl; contradiction
    exact hef (Subtype.ext (Sym2.eq_of_ne_mem hvw hve hwe hvf hwf))
  · apply hG {a, b, c}
    simp only [is3Clique_triple_iff, ← G.mem_edgeSet, ← he', ← hf', ← hg']
    exact ⟨e.property, f.property, g.property⟩

/-- With finitely many edges, every star has size at most the line graph's clique number. -/
theorem ncard_incidenceSet_le_cliqueNum_lineGraph [Finite G.edgeSet] (v : V) :
    (G.incidenceSet v).ncard ≤ G.lineGraph.cliqueNum := by
  classical
  have hf := (G.incidenceSetEdges v).toFinite
  rw [← image_val_incidenceSetEdges, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← hf.coe_toFinset, Set.ncard_coe_finset]
  apply IsClique.card_le_cliqueNum
  rw [hf.coe_toFinset]
  exact G.isClique_lineGraph_incidenceSetEdges v

/-- For a triangle-free graph with finitely many edges, bounding the clique number of the
line graph is equivalent to bounding the size of each star, including on an infinite vertex
type. -/
theorem CliqueFree.cliqueNum_lineGraph_le_iff [Finite G.edgeSet] (hG : G.CliqueFree 3)
    {k : ℕ} : G.lineGraph.cliqueNum ≤ k ↔ ∀ v, (G.incidenceSet v).ncard ≤ k := by
  refine ⟨fun h v ↦ (ncard_incidenceSet_le_cliqueNum_lineGraph v).trans h, fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := G.lineGraph.exists_isNClique_cliqueNum
  rw [← ht.card_eq, ← Set.ncard_coe_finset]
  rcases (t : Set G.edgeSet).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  obtain ⟨v, hv⟩ := (hG.isClique_lineGraph_iff hne).mp ht.isClique
  refine (Set.ncard_le_ncard hv).trans ?_
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_val_incidenceSetEdges]
  exact h v

/-- The line graph of a finite triangle-free graph has clique number equal to the maximum
degree, with both zero for an edgeless graph. -/
theorem CliqueFree.cliqueNum_lineGraph_eq_maxDegree [Fintype V] [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) : G.lineGraph.cliqueNum = G.maxDegree := by
  apply le_antisymm
  · exact hG.cliqueNum_lineGraph_le_iff.mpr fun v ↦ by
      simpa using G.degree_le_maxDegree v
  · exact G.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      simpa using G.ncard_incidenceSet_le_cliqueNum_lineGraph v

end SimpleGraph
