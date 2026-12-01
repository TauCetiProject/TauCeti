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

/-- The triangle as the complete simple graph on three vertices. -/
abbrev triangle : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph ⊤

/-- The finite edge type of `triangle`. -/
noncomputable local instance : Fintype E(triangle) := Fintype.ofFinite _

/-- A vertex of the triangle, regarded as an actual vertex. -/
abbrev triangleVertex (v : Fin 3) : V(triangle) := ⟨v, Set.mem_univ v⟩

/-- The three edges of the triangle, listed in cyclic order. -/
abbrev triangleEdge (e : Fin 3) : E(triangle) :=
  ⟨![s(0, 1), s(1, 2), s(0, 2)] e, by fin_cases e <;> simp [triangle]⟩

private theorem triangleEdge_bijective : Function.Bijective triangleEdge := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [triangleEdge, Subtype.ext_iff] at hij ⊢
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      fin_cases x <;> fin_cases y
      · simp [triangle] at he
      · exact ⟨0, by simp [triangleEdge]⟩
      · exact ⟨2, by simp [triangleEdge]⟩
      · exact ⟨0, by simp [triangleEdge]⟩
      · simp [triangle] at he
      · exact ⟨1, by simp [triangleEdge]⟩
      · exact ⟨2, by simp [triangleEdge]⟩
      · exact ⟨1, by simp [triangleEdge]⟩
      · simp [triangle] at he

private noncomputable def triangleEdgeEquiv : Fin 3 ≃ E(triangle) :=
  Equiv.ofBijective triangleEdge triangleEdge_bijective

private theorem triangle_indegree_eq_card_filter (o : triangle.Orientation)
    (f : Fin 3 → Fin 3) (hhead : ∀ i, o.head (triangleEdge i) = triangleVertex (f i))
    (v : V(triangle)) : o.indegree v = #{i | f i = v.val} := by
  rw [Orientation.indegree_def]
  symm
  apply Finset.card_bij (fun i _ ↦ triangleEdge i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hhead]
    exact Subtype.ext hi
  · intro i _ j _ hij
    exact triangleEdge_bijective.1 hij
  · intro e he
    have heq : triangleEdge (triangleEdgeEquiv.symm e) = e :=
      triangleEdgeEquiv.apply_symm_apply e
    refine ⟨triangleEdgeEquiv.symm e, ?_, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [← heq, hhead] at he
    exact congrArg Subtype.val he

/-- Orient the triangle cyclically: `0 → 1 → 2 → 0`. -/
noncomputable def cyclicTriangleOrientation : triangle.Orientation :=
  Orientation.ofHead
    (fun e ↦ triangleVertex (![1, 2, 0] (triangleEdgeEquiv.symm e))) fun e ↦ by
      obtain ⟨i, rfl⟩ := triangleEdgeEquiv.surjective e
      rw [triangleEdgeEquiv.symm_apply_apply]
      fin_cases i <;> simp [Graph.Inc, triangle, triangleEdgeEquiv, triangleEdge]

/-- The head chosen for each cyclically oriented triangle edge. -/
@[simp]
theorem cyclicTriangleOrientation_head (i : Fin 3) :
    cyclicTriangleOrientation.head (triangleEdge i) = triangleVertex (![1, 2, 0] i) := by
  rw [cyclicTriangleOrientation, Orientation.ofHead_head]
  change triangleVertex (![1, 2, 0] (triangleEdgeEquiv.symm (triangleEdgeEquiv i))) = _
  rw [triangleEdgeEquiv.symm_apply_apply]

/-- The cyclic orientation gives every vertex of the triangle indegree one. -/
theorem cyclicTriangleOrientation_indegree (v : V(triangle)) :
    cyclicTriangleOrientation.indegree v = 1 := by
  calc
    cyclicTriangleOrientation.indegree v = #{i | ![1, 2, 0] i = v.val} :=
      triangle_indegree_eq_card_filter cyclicTriangleOrientation ![1, 2, 0]
        cyclicTriangleOrientation_head v
    _ = 1 := by
      rcases v with ⟨v, hv⟩
      fin_cases v
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta]
        decide
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one]
        decide
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk]
        decide

/-- Orient every edge of the triangle towards its lower-numbered endpoint. -/
noncomputable def transitiveTriangleOrientation : triangle.Orientation :=
  Orientation.ofHead
    (fun e ↦ triangleVertex (![0, 1, 0] (triangleEdgeEquiv.symm e))) fun e ↦ by
      obtain ⟨i, rfl⟩ := triangleEdgeEquiv.surjective e
      rw [triangleEdgeEquiv.symm_apply_apply]
      fin_cases i <;> simp [Graph.Inc, triangle, triangleEdgeEquiv, triangleEdge]

/-- The head chosen for each transitively oriented triangle edge. -/
@[simp]
theorem transitiveTriangleOrientation_head (i : Fin 3) :
    transitiveTriangleOrientation.head (triangleEdge i) = triangleVertex (![0, 1, 0] i) := by
  rw [transitiveTriangleOrientation, Orientation.ofHead_head]
  change triangleVertex (![0, 1, 0] (triangleEdgeEquiv.symm (triangleEdgeEquiv i))) = _
  rw [triangleEdgeEquiv.symm_apply_apply]

/-- The transitive orientation realizes the indegree vector `(2, 1, 0)`. -/
theorem transitiveTriangleOrientation_indegree (v : V(triangle)) :
    transitiveTriangleOrientation.indegree v = ![2, 1, 0] v.val := by
  calc
    transitiveTriangleOrientation.indegree v = #{i | ![0, 1, 0] i = v.val} :=
      triangle_indegree_eq_card_filter transitiveTriangleOrientation ![0, 1, 0]
        transitiveTriangleOrientation_head v
    _ = ![2, 1, 0] v.val := by
      rcases v with ⟨v, hv⟩
      fin_cases v
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
          Matrix.cons_val_zero]
        decide
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        decide
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk,
          Matrix.cons_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          forall_const]
        decide

/-- No orientation of the triangle has indegree vector `(3, 0, 0)`. The vertices `1` and `2`
span an edge, so their total indegree cannot be zero. -/
theorem not_exists_triangleOrientation_indegree_three_zero_zero :
    ¬∃ o : triangle.Orientation, ∀ v, o.indegree v = ![3, 0, 0] v.val := by
  rintro ⟨o, ho⟩
  let S : Finset V(triangle) := {triangleVertex 1, triangleVertex 2}
  have hedge : triangleEdge 1 ∈ triangle.internalEdges S := by
    rw [Graph.mem_internalEdges]
    exact ⟨triangleVertex 1, by simp [S], triangleVertex 2, by simp [S], by
      simp [triangle]⟩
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
