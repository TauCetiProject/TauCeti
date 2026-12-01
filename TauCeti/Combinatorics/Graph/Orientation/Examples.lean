/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Orientation.Hakimi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Examples of prescribed and bounded indegree orientations

These examples exercise the boundary cases of the prescribed- and bounded-indegree theorems for
finite multigraphs.  A loop contributes one unit of indegree, while parallel edges retain
independent choices of head.  The examples also exhibit unequal feasible bounds, each of the two
possible subset obstructions, failure of the total-balance condition despite all internal-edge
inequalities, and the empty and isolated-vertex cases. On a triangle, cyclic and transitive
orientations realize the indegree vectors `(1, 1, 1)` and `(2, 1, 0)`, while `(3, 0, 0)` fails the
internal-edge inequality on the last two vertices.

The orientation criteria are due to S. L. Hakimi, *On the degrees of the vertices of a directed
graph*, J. Franklin Inst. 279 (1965), 290--308.
-/

public section

open Finset Set

namespace TauCeti.Examples.IndegreeOrientation

open Graph

/-! ### Loops and parallel edges -/

/-- The finite multigraph with one vertex and one loop used in the orientation examples. -/
abbrev oneLoop : Graph Unit Unit :=
  bouquet () Set.univ

/-- The finite vertex type of `oneLoop`. -/
noncomputable local instance : Fintype V(oneLoop) := Fintype.ofFinite _

/-- The finite edge type of `oneLoop`. -/
noncomputable local instance : Fintype E(oneLoop) := Fintype.ofFinite _

/-- The unique vertex of `oneLoop`. -/
abbrev loopVertex : V(oneLoop) :=
  ⟨(), by simp [oneLoop]⟩

/-- The unique orientation of the one-loop graph. -/
noncomputable def oneLoopOrientation : oneLoop.Orientation :=
  Orientation.ofEdgeEnds oneLoop

/-- A loop contributes one to the indegree of its vertex. -/
theorem oneLoopOrientation_indegree : oneLoopOrientation.indegree loopVertex = 1 := by
  have h := oneLoopOrientation.sum_indegree
  have hsum : ∑ v, oneLoopOrientation.indegree v =
      oneLoopOrientation.indegree loopVertex := by
    apply Finset.sum_eq_single loopVertex
    · intro v _ hv
      exact (hv (Subsingleton.elim v loopVertex)).elim
    · simp
  rw [hsum] at h
  simpa [oneLoop] using h

/-- Two vertices joined by two separately identified parallel edges. -/
abbrev twoParallel : Graph Bool Bool :=
  banana false true Set.univ

/-- The finite vertex type of `twoParallel`. -/
noncomputable local instance : Fintype V(twoParallel) := Fintype.ofFinite _

/-- The finite edge type of `twoParallel`. -/
noncomputable local instance : Fintype E(twoParallel) := Fintype.ofFinite _

/-- A Boolean endpoint as an actual vertex of `twoParallel`. -/
abbrev parallelVertex (b : Bool) : V(twoParallel) :=
  ⟨b, by cases b <;> simp [twoParallel]⟩

/-- Orient the two parallel edges in opposite directions by choosing the edge named `b` to have
head `b`. -/
noncomputable def oppositeParallelOrientation : twoParallel.Orientation :=
  Orientation.ofHead (fun e ↦ parallelVertex e.val) fun e ↦ by
    cases e with
    | mk b hb =>
      cases b <;> simp [twoParallel]

/-- The first of two parallel edges can point towards `false`. -/
example : oppositeParallelOrientation.head ⟨false, by simp [twoParallel]⟩ =
    parallelVertex false := by
  simp [oppositeParallelOrientation]

/-- The second parallel edge can independently point towards `true`. -/
example : oppositeParallelOrientation.head ⟨true, by simp [twoParallel]⟩ =
    parallelVertex true := by
  simp [oppositeParallelOrientation]

/-- Orienting the two parallel edges in opposite directions gives indegree one at every vertex. -/
theorem oppositeParallelOrientation_indegree (v : V(twoParallel)) :
    oppositeParallelOrientation.indegree v = 1 := by
  classical
  rw [Orientation.indegree_def, Finset.card_eq_one]
  refine ⟨⟨v.val, by simp [twoParallel]⟩, ?_⟩
  ext e
  simp [oppositeParallelOrientation, Subtype.ext_iff]

/-! ### The triangle -/

/-- The endpoints of the three edges of the triangle, in cyclic order. -/
def triangleEnds (e : Fin 3) : Sym2 (Fin 3) :=
  ![s(0, 1), s(1, 2), s(0, 2)] e

/-- The triangle, with its three edge identities listed in cyclic order. -/
abbrev triangle : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = triangleEnds e
  isLink_symm := by
    intro e _
    exact ⟨fun x y hxy ↦ by rw [Sym2.eq_swap]; exact hxy⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w hxy hvw
    rcases Sym2.eq_iff.mp (hxy.trans hvw.symm) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro _
      exact (triangleEnds e).inductionOn fun x y ↦ ⟨x, y, rfl⟩
    · simp
  left_mem_of_isLink := by simp

/-- A vertex of the triangle, regarded as an actual vertex. -/
abbrev triangleVertex (v : Fin 3) : V(triangle) := ⟨v, Set.mem_univ v⟩

/-- Orient the triangle cyclically: `0 → 1 → 2 → 0`. -/
noncomputable def cyclicTriangleOrientation : triangle.Orientation :=
  Orientation.ofHead (fun e ↦ triangleVertex (![1, 2, 0] e.val)) fun e ↦ by
    rcases e with ⟨e, he⟩
    fin_cases e <;> simp [Graph.Inc, triangleEnds]

/-- The head chosen for each cyclically oriented triangle edge. -/
@[simp]
theorem cyclicTriangleOrientation_head (e : E(triangle)) :
    cyclicTriangleOrientation.head e = triangleVertex (![1, 2, 0] e.val) := by
  rw [cyclicTriangleOrientation, Orientation.ofHead_head]

/-- The cyclic orientation gives every vertex of the triangle indegree one. -/
theorem cyclicTriangleOrientation_indegree (v : V(triangle)) :
    cyclicTriangleOrientation.indegree v = 1 := by
  rw [Orientation.indegree_def]
  rcases v with ⟨v, hv⟩
  fin_cases v
  · rw [Finset.card_eq_one]
    refine ⟨⟨2, by simp⟩, ?_⟩
    ext e
    rcases e with ⟨e, he⟩
    fin_cases e <;>
      simp [Finset.mem_filter, Subtype.ext_iff]
  · rw [Finset.card_eq_one]
    refine ⟨⟨0, by simp⟩, ?_⟩
    ext e
    rcases e with ⟨e, he⟩
    fin_cases e <;>
      simp [Finset.mem_filter, Subtype.ext_iff]
  · rw [Finset.card_eq_one]
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext e
    rcases e with ⟨e, he⟩
    fin_cases e <;>
      simp [Finset.mem_filter, Subtype.ext_iff]

/-- Orient every edge of the triangle towards its lower-numbered endpoint. -/
noncomputable def transitiveTriangleOrientation : triangle.Orientation :=
  Orientation.ofHead (fun e ↦ triangleVertex (![0, 1, 0] e.val)) fun e ↦ by
    rcases e with ⟨e, he⟩
    fin_cases e <;> simp [Graph.Inc, triangleEnds]

/-- The head chosen for each transitively oriented triangle edge. -/
@[simp]
theorem transitiveTriangleOrientation_head (e : E(triangle)) :
    transitiveTriangleOrientation.head e = triangleVertex (![0, 1, 0] e.val) := by
  rw [transitiveTriangleOrientation, Orientation.ofHead_head]

/-- The transitive orientation realizes the indegree vector `(2, 1, 0)`. -/
theorem transitiveTriangleOrientation_indegree (v : V(triangle)) :
    transitiveTriangleOrientation.indegree v = ![2, 1, 0] v.val := by
  rw [Orientation.indegree_def]
  rcases v with ⟨v, hv⟩
  fin_cases v
  · change #{e | transitiveTriangleOrientation.head e = triangleVertex 0} = 2
    have hfilter :
        (Finset.univ.filter fun e : E(triangle) ↦
          transitiveTriangleOrientation.head e = triangleVertex 0) =
            {⟨0, by simp⟩, ⟨2, by simp⟩} := by
      ext e
      rcases e with ⟨e, he⟩
      fin_cases e <;>
        simp [Finset.mem_filter, Subtype.ext_iff]
    rw [hfilter]
    decide
  · change #{e | transitiveTriangleOrientation.head e = triangleVertex 1} = 1
    rw [Finset.card_eq_one]
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext e
    rcases e with ⟨e, he⟩
    fin_cases e <;>
      simp [Finset.mem_filter, Subtype.ext_iff]
  · change #{e | transitiveTriangleOrientation.head e = triangleVertex 2} = 0
    rw [Finset.card_eq_zero]
    ext e
    rcases e with ⟨e, heE⟩
    fin_cases e <;>
      simp [Finset.mem_filter, Subtype.ext_iff]

/-- No orientation of the triangle has indegree vector `(3, 0, 0)`. The vertices `1` and `2`
span an edge, so their total indegree cannot be zero. -/
theorem not_exists_triangleOrientation_indegree_three_zero_zero :
    ¬∃ o : triangle.Orientation, ∀ v, o.indegree v = ![3, 0, 0] v.val := by
  rintro ⟨o, ho⟩
  let S : Finset V(triangle) := {triangleVertex 1, triangleVertex 2}
  have hedge : (⟨1, by simp⟩ : E(triangle)) ∈ triangle.internalEdges S := by
    rw [Graph.mem_internalEdges]
    exact ⟨triangleVertex 1, by simp [S], triangleVertex 2, by simp [S], by
      simp [triangleEnds]⟩
  have hpos : 0 < #(triangle.internalEdges S) := Finset.card_pos.mpr ⟨_, hedge⟩
  have h := o.card_internalEdges_le_sum_indegree
    S
  simp_rw [ho] at h
  have hzero : ∑ v ∈ S, ![3, 0, 0] v.val = 0 := by simp [S, Subtype.ext_iff]
  rw [hzero] at h
  omega

/-! ### Feasible unequal bounds -/

/-- The constant zero lower indegree bound on `twoParallel`. -/
private def parallelLower (_ : V(twoParallel)) : ℕ := 0

/-- The constant one upper indegree bound on `twoParallel`. -/
private def parallelUpper (_ : V(twoParallel)) : ℕ := 1

/-- The bounds zero and one are unequal at both vertices. -/
example (v : V(twoParallel)) : parallelLower v < parallelUpper v :=
  Nat.zero_lt_one

/-- The oppositely oriented parallel edges realize the unequal interval bounds `[0, 1]`. -/
example : ∀ v, oppositeParallelOrientation.indegree v ∈
    Set.Icc (parallelLower v) (parallelUpper v) := by
  intro v
  rw [oppositeParallelOrientation_indegree]
  exact ⟨Nat.zero_le _, le_rfl⟩

/-- The bounded-indegree criterion also detects feasibility of these unequal bounds. -/
example : ∃ o : twoParallel.Orientation,
    ∀ v, o.indegree v ∈ Set.Icc (parallelLower v) (parallelUpper v) := by
  rw [Graph.exists_orientation_indegree_mem_Icc_iff (a := parallelLower) (b := parallelUpper)
    (fun _ ↦ Nat.zero_le _)]
  constructor
  · intro S
    simpa [parallelUpper, oppositeParallelOrientation_indegree] using
      oppositeParallelOrientation.card_internalEdges_le_sum_indegree S
  · intro S
    simp [parallelLower]

/-! ### The two subset obstructions -/

/-- The impossible zero upper indegree bound on the vertex of `oneLoop`. -/
private def loopUpper (_ : V(oneLoop)) : ℕ := 0

/-- The singleton vertex set violates the upper-bound criterion for `loopUpper`. -/
private theorem loopUpper_certificate :
    ∑ v ∈ ({loopVertex} : Finset V(oneLoop)), loopUpper v <
      #(oneLoop.internalEdges {loopVertex}) := by
  classical
  simp only [loopUpper, sum_const_zero]
  apply Finset.card_pos.mpr
  refine ⟨⟨(), by simp [oneLoop]⟩, ?_⟩
  simp [loopVertex, oneLoop]

/-- The singleton vertex set witnesses the upper-bound obstruction: it contains one internal
loop but has total upper bound zero. -/
example : ∑ v ∈ ({loopVertex} : Finset V(oneLoop)), loopUpper v <
    #(oneLoop.internalEdges {loopVertex}) :=
  loopUpper_certificate

/-- Consequently no orientation of the one-loop graph has indegree at most zero. -/
example : ¬∃ o : oneLoop.Orientation, ∀ v, o.indegree v ≤ loopUpper v := by
  rw [exists_orientation_indegree_le_iff]
  push Not
  exact ⟨{loopVertex}, loopUpper_certificate⟩

/-- The finite graph with one isolated vertex. -/
abbrev isolated : Graph Unit Unit :=
  noEdge Set.univ Unit

/-- The finite vertex type of `isolated`. -/
noncomputable local instance : Fintype V(isolated) := Fintype.ofFinite _

/-- The finite edge type of `isolated`. -/
noncomputable local instance : Fintype E(isolated) := Fintype.ofFinite _

/-- The unique vertex of `isolated`. -/
abbrev isolatedVertex : V(isolated) :=
  ⟨(), by simp [isolated]⟩

/-- The impossible positive lower indegree bound on the isolated vertex. -/
private def isolatedLower (_ : V(isolated)) : ℕ := 1

/-- The isolated example's unique vertex is incident to no actual edges. -/
private theorem incidentEdges_isolatedVertex :
    isolated.incidentEdges {isolatedVertex} = ∅ := by
  ext e
  have he : False := by simpa [isolated] using e.property
  exact he.elim

/-- The singleton vertex set violates the lower-bound criterion for `isolatedLower`. -/
private theorem isolatedLower_certificate :
    #(isolated.incidentEdges {isolatedVertex}) <
      ∑ v ∈ ({isolatedVertex} : Finset V(isolated)), isolatedLower v := by
  simp [incidentEdges_isolatedVertex, isolatedLower]

/-- The singleton vertex set witnesses the lower-bound obstruction: its required lower indegree is
one, but it is incident to no edge. -/
example : #(isolated.incidentEdges {isolatedVertex}) <
    ∑ v ∈ ({isolatedVertex} : Finset V(isolated)), isolatedLower v :=
  isolatedLower_certificate

/-- Consequently no orientation can give an isolated vertex positive indegree. -/
example : ¬∃ o : isolated.Orientation, ∀ v, isolatedLower v ≤ o.indegree v := by
  rw [exists_orientation_le_indegree_iff]
  push Not
  exact ⟨{isolatedVertex}, isolatedLower_certificate⟩

/-! ### Prescribed indegrees and total balance -/

/-- The impossible prescription of indegree two on the one-loop graph. -/
private def excessiveLoopIndegree (_ : V(oneLoop)) : ℕ := 2

/-- Prescribing indegree two on the one-loop graph satisfies every internal-edge inequality. -/
example (S : Finset V(oneLoop)) :
    #(oneLoop.internalEdges S) ≤ ∑ v ∈ S, excessiveLoopIndegree v := by
  classical
  refine (oneLoopOrientation.card_internalEdges_le_sum_indegree S).trans ?_
  apply Finset.sum_le_sum
  intro v _
  have hvl : v = loopVertex := Subsingleton.elim _ _
  norm_num [hvl, excessiveLoopIndegree, oneLoopOrientation_indegree]

/-- The same prescription fails total balance: it asks a single loop to contribute two units. -/
example : (∑ v, excessiveLoopIndegree v) ≠ Fintype.card E(oneLoop) := by
  norm_num [excessiveLoopIndegree, oneLoop]

/-- Thus the internal-edge inequalities alone do not imply existence of a prescribed-indegree
orientation; the total-balance condition in Hakimi's theorem is essential. -/
example : ¬∃ o : oneLoop.Orientation, ∀ v, o.indegree v = excessiveLoopIndegree v := by
  rw [exists_orientation_indegree_eq_iff]
  simp [excessiveLoopIndegree, oneLoop]

/-! ### Empty and isolated graphs -/

/-- Every orientation gives an isolated vertex indegree zero. -/
example (o : isolated.Orientation) : o.indegree isolatedVertex = 0 := by
  classical
  simp [Orientation.indegree_def]

/-- The graph with no actual vertices or edges. -/
abbrev emptyGraph : Graph Empty Unit :=
  noEdge ∅ Unit

/-- The finite vertex type of `emptyGraph`. -/
noncomputable local instance : Fintype V(emptyGraph) := Fintype.ofFinite _

/-- The finite edge type of `emptyGraph`. -/
noncomputable local instance : Fintype E(emptyGraph) := Fintype.ofFinite _

/-- The empty graph admits a vacuous prescribed-indegree orientation. -/
example : ∃ o : emptyGraph.Orientation, ∀ v, o.indegree v = 0 := by
  exact ⟨Orientation.ofEdgeEnds emptyGraph, fun v ↦ v.val.elim⟩

end TauCeti.Examples.IndegreeOrientation
