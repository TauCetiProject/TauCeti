/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

/-!
# The block–cut graph of the three-vertex path

In the path `0 — 1 — 2`, each endpoint lies in a unique block with its only neighbour.
Both blocks contain `1`, the only cut vertex. The block–cut graph is thus the path
`{0, 1} — 1 — {1, 2}`. This example uses the convention that the endpoints of a bridge
form a block even though a two-vertex graph is too small to be 2-vertex-connected.
-/

public section

namespace TauCeti.Examples.PathBlockCut

open SimpleGraph

/-- An endpoint and the middle vertex form a block. -/
theorem isBlock_pair_one {i : Fin 3} (hi : i ≠ 1) :
    (pathGraph 3).IsBlock ({i, 1} : Set (Fin 3)) :=
  (isAcyclic_pathGraph 3).isBlock_pair (pathGraph_adj.mpr (by omega))

private theorem eq_pair_of_mem {B : Set (Fin 3)} (hB : (pathGraph 3).IsBlock B)
    {i : Fin 3} (hiB : i ∈ B) (hi : i ≠ 1) : B = {i, 1} := by
  obtain ⟨j, hjB, hij⟩ :=
    hB.exists_adj_of_not_isIsolated_mem ((preconnected_pathGraph 3).not_isIsolated i) hiB
  have hj : j = 1 := by
    rw [pathGraph_adj] at hij
    omega
  subst j
  exact hB.eq_of_adj_mem (isBlock_pair_one hi) hij hiB hjB (by simp) (by simp)

private theorem exists_endpoint {B : Set (Fin 3)} (hB : (pathGraph 3).IsBlock B) :
    ∃ i : Fin 3, i ≠ 1 ∧ B = {i, 1} := by
  obtain ⟨v, hv⟩ := hB.nonempty
  have h := hB.nontrivial_of_not_isIsolated hv ((preconnected_pathGraph 3).not_isIsolated v)
  obtain ⟨i, hiB, hi⟩ := h.exists_ne 1
  exact ⟨i, hi, eq_pair_of_mem hB hiB hi⟩

/-- The two blocks are exactly the endpoint sets of the two edges. -/
@[simp]
theorem isBlock_iff {B : Set (Fin 3)} :
    (pathGraph 3).IsBlock B ↔ B = {0, 1} ∨ B = {1, 2} := by
  constructor
  · intro hB
    obtain ⟨i, hi, rfl⟩ := exists_endpoint hB
    rcases show i = 0 ∨ i = 2 by omega with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Set.pair_comm _ _)
  · rintro (rfl | rfl)
    · exact isBlock_pair_one (by decide)
    · rw [Set.pair_comm]
      exact isBlock_pair_one (by decide)

/-- The middle vertex is the only cut vertex of the three-vertex path. -/
@[simp]
theorem isCutVertex_iff {i : Fin 3} : (pathGraph 3).IsCutVertex i ↔ i = 1 := by
  constructor
  · intro h
    obtain ⟨B, C, hB, hC, hne, hiB, hiC⟩ := h.exists_isBlock_ne
    by_contra hi
    exact hne ((eq_pair_of_mem hB hiB hi).trans (eq_pair_of_mem hC hiC hi).symm)
  · rintro rfl
    refine (isBlock_pair_one (i := 0) (by decide)).isCutVertex_of_ne
      (isBlock_pair_one (i := 2) (by decide)) ?_ (by simp) (by simp)
    intro h
    simpa using Set.ext_iff.mp h 0

private def node (i : Fin 3) : (pathGraph 3).BlockCutVertex :=
  if h : i = 1 then .inr ⟨i, isCutVertex_iff.mpr h⟩ else .inl ⟨{i, 1}, isBlock_pair_one h⟩

private theorem node_eq_inl_iff {i : Fin 3} {B : (pathGraph 3).BlockVertex} :
    node i = .inl B ↔ i ∈ B.val ∧ i ≠ 1 := by
  by_cases hi : i = 1
  · simp [node, hi]
  simp only [node, dite_eq_right hi, Sum.inl.injEq, Subtype.ext_iff]
  exact ⟨fun h ↦ ⟨h ▸ Set.mem_insert _ _, hi⟩,
    fun h ↦ (eq_pair_of_mem B.property h.1 hi).symm⟩

private theorem node_bijective : Function.Bijective node := by
  rw [Function.bijective_iff_existsUnique]
  rintro (⟨B, hB⟩ | ⟨v, hv⟩)
  · obtain ⟨i, hi, rfl⟩ := exists_endpoint hB
    refine ⟨i, by simp [node, hi], fun j hj ↦ ?_⟩
    obtain ⟨hjB, hj1⟩ := node_eq_inl_iff.mp hj
    exact (Set.mem_insert_iff.mp hjB).resolve_right hj1
  · obtain rfl := isCutVertex_iff.mp hv
    refine ⟨1, rfl, fun i hi ↦ ?_⟩
    by_contra hn
    simp [node, hn] at hi

/-- The path is isomorphic to its block–cut graph. Each endpoint maps to its unique block
and the middle vertex maps to the cut vertex. -/
noncomputable def pathGraphIsoBlockCutGraph :
    pathGraph 3 ≃g (pathGraph 3).blockCutGraph where
  toEquiv := .ofBijective _ node_bijective
  map_rel_iff' {i j} := by
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
      simp [node, hi, hj, pathGraph_adj] <;> omega

/-- The image of either endpoint is the block it spans with the middle vertex. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_apply_of_ne {i : Fin 3} (hi : i ≠ 1) :
    pathGraphIsoBlockCutGraph i = .inl ⟨{i, 1}, isBlock_pair_one hi⟩ :=
  dite_eq_right hi

/-- The middle vertex maps to the cut vertex. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_one :
    pathGraphIsoBlockCutGraph 1 = .inr ⟨1, isCutVertex_iff.mpr rfl⟩ :=
  (rfl)

/-- The inverse sends a block to its unique endpoint. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_symm_apply_inl_eq_iff (B : (pathGraph 3).BlockVertex)
    (i : Fin 3) : pathGraphIsoBlockCutGraph.symm (.inl B) = i ↔ i ∈ B.val ∧ i ≠ 1 := by
  rw [pathGraphIsoBlockCutGraph.symm_apply_eq, eq_comm]
  exact node_eq_inl_iff

/-- Every cut vertex maps back to the middle vertex. -/
@[simp]
theorem pathGraphIsoBlockCutGraph_symm_apply_inr (v : (pathGraph 3).CutVertex) :
    pathGraphIsoBlockCutGraph.symm (.inr v) = 1 := by
  apply pathGraphIsoBlockCutGraph.symm_apply_eq.mpr
  obtain ⟨i, hi⟩ := v
  obtain rfl := isCutVertex_iff.mp hi
  rfl

end TauCeti.Examples.PathBlockCut
