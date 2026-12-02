/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Matching.EdgeColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Union

/-!
# Examples of bipartite multigraph edge-colourings

These examples illustrate the extremal and boundary cases of Kőnig's edge-colouring theorem
using the matching-decomposition and regular-completion interfaces.

* Two vertices carrying `k` parallel edges form a `k`-regular bipartite multigraph. Its
  edges split into `k` perfect matchings and admit a proper colouring by `Fin k`, while the
  incidence bound shows that no smaller finite colour type suffices.
* The three-vertex path is irregular, but its regular-completion theorem embeds it in a finite
  `2`-regular bipartite multigraph. A perfect-matching decomposition of the completion gives a
  two-colouring which restricts to the original path.
* The triangle has degree two but needs three edge colours, whereas the four-cycle has degree two
  and admits a two-edge-colouring. This records the role of bipartiteness in Kőnig's theorem.
* An isolated vertex has no perfect matching. Nevertheless its edgeless graph, and the empty
  graph, have empty perfect-matching decompositions and proper edge-colourings by `Fin 0`.

The examples retain actual edge identities, so the parallel-edge example is genuinely a
multigraph example rather than a statement about its simplification.
-/

public section

open Finset Function Set
open scoped Graph

namespace TauCeti.Examples.BipartiteEdgeColoring

/-! ## Parallel edges -/

section Parallel

variable (k : ℕ)

/-- The multigraph on `Bool` with `k` distinct parallel edges between its vertices. -/
abbrev parallelGraph : Graph Bool (Fin k) :=
  Graph.banana false true Set.univ

private abbrev parallelLeft : Finset V(parallelGraph k) :=
  {⟨false, by simp [parallelGraph]⟩}

private abbrev parallelRight : Finset V(parallelGraph k) :=
  {⟨true, by simp [parallelGraph]⟩}

private theorem parallel_bipartition :
    (parallelGraph k).IsBipartition (parallelLeft k) (parallelRight k) := by
  refine ⟨by simp [parallelLeft, parallelRight], ?_, ?_⟩
  · rintro ⟨x, hx⟩
    cases x <;> simp [parallelLeft, parallelRight]
  · intro e x y he
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [parallelLeft, parallelRight]

private theorem parallel_regular : (parallelGraph k).IsRegularOfDegree k := by
  rw [Graph.isRegularOfDegree_iff_incidenceCount_eq]
  · intro x hx
    rcases x with ⟨false | true, hx⟩
    · simp [parallelGraph]
    · rw [parallelGraph, Graph.banana_comm false true]
      simp
  · exact fun _ _ ↦ Set.toFinite _

/-- A nonempty banana graph with `k` parallel edges has a decomposition into `k` perfect
matchings and a sharp proper edge-colouring by `Fin k`. -/
theorem parallel_edges_have_sharp_coloring :
    ∃ M : Fin k → Set E(parallelGraph k),
      (∀ i, (parallelGraph k).IsPerfectMatching (M i)) ∧
        Pairwise (Disjoint on M) ∧ ⋃ i, M i = Set.univ ∧
        Nonempty ((parallelGraph k).EdgeColoring (Fin k)) ∧
        ∀ (C : Type*) [Finite C], Nonempty ((parallelGraph k).EdgeColoring C) → k ≤ Nat.card C := by
  obtain ⟨M, hM, hdisj, hcover⟩ :=
    (parallel_bipartition k).exists_perfectMatching_decomposition (parallel_regular k)
  have := (parallel_bipartition k).loopless
  have hcolor : Nonempty ((parallelGraph k).EdgeColoring (Fin k)) :=
    Graph.nonempty_edgeColoring_iff_exists_matchings.2
      ⟨M, fun i ↦ (Graph.isPerfectMatching_def.mp (hM i)).1, hdisj, hcover⟩
  refine ⟨M, hM, hdisj, hcover, hcolor, ?_⟩
  intro C _ ⟨c⟩
  simpa [parallelGraph] using
    c.incidenceCount_le_card (x := false)

end Parallel

/-! ## An irregular graph and its regular completion -/

private abbrev PathVertex := Fin 3
private abbrev PathEdge := Fin 2

private def pathLeftEdge : Graph PathVertex PathEdge :=
  Graph.banana 0 1 {0}

private def pathRightEdge : Graph PathVertex PathEdge :=
  Graph.banana 1 2 {1}

private theorem path_edgeSets_disjoint : Disjoint E(pathLeftEdge) E(pathRightEdge) := by
  simp [pathLeftEdge, pathRightEdge]

-- The three-vertex path `0 — 1 — 2`, with its two edges retaining distinct identities.
private def pathGraph : Graph PathVertex PathEdge :=
  (Graph.Compatible.of_disjoint_edgeSet path_edgeSets_disjoint).union

private abbrev pathZero : V(pathGraph) := ⟨0, by simp [pathGraph, pathLeftEdge]⟩
private abbrev pathOne : V(pathGraph) := ⟨1, by simp [pathGraph, pathLeftEdge]⟩
private abbrev pathTwo : V(pathGraph) := ⟨2, by simp [pathGraph, pathRightEdge]⟩

private abbrev pathLeft : Finset V(pathGraph) := {pathZero, pathTwo}
private abbrev pathRight : Finset V(pathGraph) := {pathOne}

private theorem path_bipartition : pathGraph.IsBipartition pathLeft pathRight := by
  refine ⟨by simp [pathLeft, pathRight], ?_, ?_⟩
  · rintro ⟨x, hx⟩
    fin_cases x <;> simp [pathLeft, pathRight, pathZero, pathOne, pathTwo]
  · intro e x y he
    have hleft (z : V(pathGraph)) : z ∈ pathLeft ↔ z.val = 0 ∨ z.val = 2 := by
      simp [pathLeft, pathZero, pathTwo, Subtype.ext_iff]
    have hright (z : V(pathGraph)) : z ∈ pathRight ↔ z.val = 1 := by
      simp [pathRight, pathOne, Subtype.ext_iff]
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    simp only [hleft, hright]
    fin_cases e <;> fin_cases x <;> fin_cases y <;>
      simp_all [pathGraph, pathLeftEdge, pathRightEdge]

private theorem path_incidenceCount_le_two (x : PathVertex) (_hx : x ∈ V(pathGraph)) :
    pathGraph.incidenceCount x ≤ 2 := by
  rw [Graph.incidenceCount_def]
  calc
    (pathGraph.incidenceSet x).ncard ≤ E(pathGraph).ncard :=
      Set.ncard_le_ncard (Graph.incidenceSet_subset_edgeSet x) (Set.toFinite _)
    _ ≤ (Set.univ : Set PathEdge).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 2 := by simp

private theorem path_incidenceCounts :
    pathGraph.incidenceCount 0 = 1 ∧ pathGraph.incidenceCount 1 = 2 ∧
      pathGraph.incidenceCount 2 = 1 := by
  have hzero : pathGraph.incidenceSet 0 = {0} := by
    ext e
    fin_cases e <;> simp [pathGraph, pathLeftEdge, pathRightEdge]
  have hone : pathGraph.incidenceSet 1 = {0, 1} := by
    ext e
    fin_cases e <;> simp [pathGraph, pathLeftEdge, pathRightEdge]
  have htwo : pathGraph.incidenceSet 2 = {1} := by
    ext e
    fin_cases e <;> simp [pathGraph, pathLeftEdge, pathRightEdge]
  simp [Graph.incidenceCount_def, hzero, hone, htwo]

-- The irregular three-vertex path embeds in a finite `2`-regular bipartite multigraph. A
-- two-colouring obtained from the completion's perfect-matching decomposition restricts to a
-- proper two-colouring of the original edges.
example :
    ∃ (G' : Graph (PathVertex ⊕ ℕ) (PathEdge ⊕ ℕ)) (L' R' : Finset V(G'))
      (hC : pathGraph.IsRegularCompletion pathLeft pathRight 2 G' L' R')
      (c : G'.EdgeColoring (Fin 2)),
      pathGraph.incidenceCount 0 = 1 ∧ pathGraph.incidenceCount 1 = 2 ∧
        pathGraph.incidenceCount 2 = 1 ∧ Nonempty (pathGraph.EdgeColoring (Fin 2)) ∧
        ∀ e : E(pathGraph), hC.restrictEdgeColoring c e =
          c ⟨.inl e, (hC.inl_mem_edgeSet_iff e).2 e.property⟩ := by
  obtain ⟨G', L', R', hC⟩ := path_bipartition.exists_isRegularCompletion
    path_incidenceCount_le_two
  let _ : Finite E(G') := hC.finite_edgeSet
  obtain ⟨M, hM, hdisj, hcover⟩ :=
    hC.isBipartition.exists_perfectMatching_decomposition hC.isRegularOfDegree
  have := hC.isBipartition.loopless
  obtain ⟨c⟩ : Nonempty (G'.EdgeColoring (Fin 2)) :=
    Graph.nonempty_edgeColoring_iff_exists_matchings.2
      ⟨M, fun i ↦ (Graph.isPerfectMatching_def.mp (hM i)).1, hdisj, hcover⟩
  exact ⟨G', L', R', hC, c, path_incidenceCounts.1, path_incidenceCounts.2.1,
    path_incidenceCounts.2.2, ⟨hC.restrictEdgeColoring c⟩,
    fun e ↦ hC.restrictEdgeColoring_apply c e⟩

/-! ## The isolated-vertex boundary case -/

private abbrev isolatedGraph : Graph Unit Empty :=
  Graph.noEdge Set.univ Empty

private abbrev isolatedVertex : V(isolatedGraph) := ⟨(), Set.mem_univ ()⟩
private abbrev isolatedLeft : Finset V(isolatedGraph) := {isolatedVertex}
private abbrev isolatedRight : Finset V(isolatedGraph) := ∅

private theorem isolated_bipartition :
    isolatedGraph.IsBipartition isolatedLeft isolatedRight := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    exact Or.inl (by simp [isolatedLeft, isolatedVertex, Subsingleton.elim x isolatedVertex])
  · intro e
    exact e.elim

private theorem isolated_regular : isolatedGraph.IsRegularOfDegree 0 := by
  simp [Graph.isRegularOfDegree_def, isolatedGraph]

private abbrev emptyGraph : Graph Empty Empty :=
  Graph.noEdge ∅ Empty

private abbrev emptyLeft : Finset V(emptyGraph) := ∅
private abbrev emptyRight : Finset V(emptyGraph) := ∅

private theorem empty_bipartition : emptyGraph.IsBipartition emptyLeft emptyRight := by
  refine ⟨Finset.disjoint_empty_left emptyRight, ?_, ?_⟩
  · intro x
    exact x.property.elim
  · intro e
    exact e.elim

private theorem empty_regular : emptyGraph.IsRegularOfDegree 0 := by
  simp [Graph.isRegularOfDegree_def, emptyGraph]

-- An isolated vertex has no perfect matching, but the edgeless graph has the empty
-- perfect-matching decomposition and a proper colouring by the empty colour type.
example :
    (¬ ∃ M : Set E(isolatedGraph), isolatedGraph.IsPerfectMatching M) ∧
      (∃ M : Fin 0 → Set E(isolatedGraph),
        (∀ i, isolatedGraph.IsPerfectMatching (M i)) ∧
          Pairwise (Disjoint on M) ∧ ⋃ i, M i = Set.univ) ∧
      Nonempty (isolatedGraph.EdgeColoring (Fin 0)) ∧
      (∃ M : Fin 0 → Set E(emptyGraph),
        (∀ i, emptyGraph.IsPerfectMatching (M i)) ∧
          Pairwise (Disjoint on M) ∧ ⋃ i, M i = Set.univ) ∧
      Nonempty (emptyGraph.EdgeColoring (Fin 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨e, -, -⟩ := (Graph.isPerfectMatching_def.mp hM).2 isolatedVertex
    exact e.val.elim
  · exact isolated_bipartition.exists_perfectMatching_decomposition isolated_regular
  · exact ⟨Graph.EdgeColoring.mk (fun e ↦ e.val.elim) fun e ↦ e.val.elim⟩
  · exact empty_bipartition.exists_perfectMatching_decomposition empty_regular
  · exact ⟨Graph.EdgeColoring.mk (fun e ↦ e.val.elim) fun e ↦ e.val.elim⟩

/-! ## Degree two: the triangle and the four-cycle -/

private abbrev triangle : SimpleGraph (Fin 3) := SimpleGraph.cycleGraph 3

private abbrev triangleEdge (x y : Fin 3) (hxy : x ≠ y) : triangle.edgeSet :=
  ⟨s(x, y), by simp [triangle, SimpleGraph.cycleGraph_three_eq_top, hxy]⟩

private abbrev triangleEdgeZeroOne : triangle.edgeSet :=
  triangleEdge 0 1 (by decide)

private abbrev triangleEdgeOneTwo : triangle.edgeSet :=
  triangleEdge 1 2 (by decide)

private abbrev triangleEdgeTwoZero : triangle.edgeSet :=
  triangleEdge 2 0 (by decide)

private theorem triangle_edgeSet_card : Fintype.card triangle.edgeSet = 3 := by
  change Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3
  rw [SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

-- Giving every edge its own colour produces a proper three-edge-colouring of the triangle.
example : Nonempty (triangle.EdgeColoring (Fin 3)) := by
  let e : triangle.edgeSet ≃ Fin 3 := Fintype.equivFinOfCardEq triangle_edgeSet_card
  refine ⟨SimpleGraph.EdgeColoring.mk e ?_⟩
  intro a b _ hab _ _
  exact e.injective.ne hab

-- Although every vertex of the triangle has degree two, its three mutually incident edges
-- cannot be coloured by two colours.
example : (∀ v, triangle.degree v = 2) ∧ ¬Nonempty (triangle.EdgeColoring (Fin 2)) := by
  refine ⟨fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := v), ?_⟩
  rintro ⟨c⟩
  have h₀₁₁₂ : c triangleEdgeZeroOne ≠ c triangleEdgeOneTwo :=
    c.ne_of_mem (x := (1 : Fin 3)) (by decide) (by simp [Sym2.mem_iff])
      (by simp [Sym2.mem_iff])
  have h₁₂₂₀ : c triangleEdgeOneTwo ≠ c triangleEdgeTwoZero :=
    c.ne_of_mem (x := (2 : Fin 3)) (by decide) (by simp [Sym2.mem_iff])
      (by simp [Sym2.mem_iff])
  have h₂₀₀₁ : c triangleEdgeTwoZero ≠ c triangleEdgeZeroOne :=
    c.ne_of_mem (x := (0 : Fin 3)) (by decide) (by simp [Sym2.mem_iff])
      (by simp [Sym2.mem_iff])
  have hv₀₁₁₂ : (c triangleEdgeZeroOne).val ≠ (c triangleEdgeOneTwo).val :=
    fun h ↦ h₀₁₁₂ (Fin.ext h)
  have hv₁₂₂₀ : (c triangleEdgeOneTwo).val ≠ (c triangleEdgeTwoZero).val :=
    fun h ↦ h₁₂₂₀ (Fin.ext h)
  have hv₂₀₀₁ : (c triangleEdgeTwoZero).val ≠ (c triangleEdgeZeroOne).val :=
    fun h ↦ h₂₀₀₁ (Fin.ext h)
  omega

private abbrev fourCycle : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

private theorem fourCycle_maxDegree : fourCycle.maxDegree = 2 := by
  apply le_antisymm
  · exact fourCycle.maxDegree_le_of_forall_degree_le 2 fun v ↦
      (SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)).le
  · calc
      2 = fourCycle.degree (0 : Fin 4) :=
        (SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := (0 : Fin 4))).symm
      _ ≤ fourCycle.maxDegree := fourCycle.degree_le_maxDegree 0

-- In contrast with the triangle, the degree-two four-cycle is bipartite and needs exactly two
-- edge colours.
example : fourCycle.chromaticIndex = 2 := by
  have hB : fourCycle.IsBipartite :=
    SimpleGraph.IsBipartite.cycleGraph_of_even ⟨2, by omega⟩
  rw [hB.chromaticIndex_eq_maxDegree, fourCycle_maxDegree]
  rfl

end TauCeti.Examples.BipartiteEdgeColoring
