/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.HitLaw

/-!
# Examples of first hits of a level

On the chain with three vertices labelled `1, 2, 2`, the level `2` has exactly one first hit, the
child of the root. The other vertex with the label `2` is a strict descendant of it. The fringe
subtree at the first hit has one edge. Started at the label `2`, its child may have the label `1`,
`2` or `3`, each with probability `1/3`.
-/

public section

open TauCeti.PlaneTree

namespace TauCeti.Examples.HitLaw

/-- The chain with three vertices and stored labels `0, 1, 1`. Started at the label `1`, its labels
are `1, 2, 2`. -/
def chain : LabelledTree 2 :=
  ⟨(node () [node () [leaf ()]], fun v ↦ if v = [1] ∨ v = [1, 1] then 1 else 0), by simp, by
    rw [isLabelling_def]
    simp +contextual⟩

/-- The vertices of the chain. -/
theorem mem_vertices_chain (v : List ℕ) :
    v ∈ chain.val.1.vertices ↔ v = [] ∨ v = [1] ∨ v = [1, 1] := by
  simp [chain, vertices_node, PlaneForest.verticesFrom_cons]

/-- The stored labels of the chain. -/
theorem chain_label (v : List ℕ) :
    chain.val.2 v = if v = [1] ∨ v = [1, 1] then 1 else 0 :=
  (rfl)

-- The only first hit of the level `2` is the child of the root.
example : LabelledTree.firstHits 1 2 chain = {[1]} := by
  have h : LabelledTree.IsFirstHit 1 2 chain [1] := by
    simp [LabelledTree.isFirstHit_iff_take, mem_vertices_chain, chain_label]
  ext u
  rw [LabelledTree.mem_firstHits, Finset.mem_singleton]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ h⟩
  obtain rfl | rfl | rfl := (mem_vertices_chain u).1 hu.mem_vertices
  · simp at hu
  · rfl
  · simpa using h.eq_of_prefix hu (by simp)

-- Three labels of the child are possible from the starting label `2`, so that a tree with one edge
-- has probability `1/3` under the law of the fringe subtree at a first hit of the level `2`.
example (y : LabelledTree 1) : (LabelledTree.positiveLaw 1 2).real {y} = 1 / 3 := by
  have hy : y ∈ LabelledTree.positive 1 2 := by
    have hcard : (LabelledTree.positive 1 2).ncard = Nat.card (LabelledTree 1) := by
      rw [LabelledTree.ncard_positive, positiveLabelCount_eq_of_lt (by decide),
        natCard_labelledTree]
    rw [(Set.eq_univ_iff_ncard _).2 hcard]
    trivial
  rw [LabelledTree.positiveLaw_real_apply, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hy),
    positiveLabelCount_eq_of_lt (by decide)]
  simp

end TauCeti.Examples.HitLaw
