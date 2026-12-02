/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import Mathlib.Tactic.FinCases

/-!
# Block--cut graphs with two blocks

This file identifies the block--cut incidence graph when a graph has exactly two blocks and one
cut vertex, contained in both blocks. The incidence graph is the three-vertex path with the cut
vertex in the middle.

The construction is independent of any particular example. Its application lemmas expose where
the three vertices go, so consumers need not unfold the isomorphism.

It generalizes the construction originally used for two triangles sharing a vertex in
`TauCeti.Examples.TrianglesSharingVertexBlockCut.pathGraphIsoBlockCutGraph`.
-/

public section

namespace TauCeti

open Set SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- If `B₀` and `B₂` are all the blocks of a graph, a vertex is a cut vertex exactly when it
belongs to both blocks. -/
theorem isCutVertex_iff_mem_both_of_forall_isBlock_eq
    (B₀ B₂ : Set V) (hB₀ : G.IsBlock B₀) (hB₂ : G.IsBlock B₂) (hne : B₀ ≠ B₂)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = B₀ ∨ B = B₂) {v : V} :
    G.IsCutVertex v ↔ v ∈ B₀ ∧ v ∈ B₂ := by
  constructor
  · intro hv
    obtain ⟨B, C, hB, hC, hBC, hvB, hvC⟩ := hv.exists_isBlock_ne
    rcases hblocks hB with rfl | rfl <;> rcases hblocks hC with rfl | rfl
    · exact (hBC rfl).elim
    · exact ⟨hvB, hvC⟩
    · exact ⟨hvC, hvB⟩
    · exact (hBC rfl).elim
  · rintro ⟨hv₀, hv₂⟩
    exact hB₀.isCutVertex_of_ne hB₂ hne hv₀ hv₂

/-- If a graph has exactly two blocks and a cut vertex, then its block--cut incidence graph is the
path on three vertices. The path endpoints correspond to the two blocks, and its middle vertex
corresponds to the cut vertex. -/
noncomputable def pathGraphThreeIsoBlockCutGraph
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = (B₀ : Set V) ∨ B = (B₂ : Set V)) :
    pathGraph 3 ≃g G.blockCutGraph := by
  have hne : (B₀ : Set V) ≠ (B₂ : Set V) := by
    intro h₀₂
    obtain ⟨B, C, hB, hC, hBC, -, -⟩ := c.property.exists_isBlock_ne
    have hB' : B = (B₀ : Set V) := (hblocks hB).elim id (fun h ↦ h.trans h₀₂.symm)
    have hC' : C = (B₀ : Set V) := (hblocks hC).elim id (fun h ↦ h.trans h₀₂.symm)
    exact hBC (hB'.trans hC'.symm)
  have hne' : B₀ ≠ B₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hcut_mem (v : G.CutVertex) :
      (v : V) ∈ (B₀ : Set V) ∧ (v : V) ∈ (B₂ : Set V) :=
    (isCutVertex_iff_mem_both_of_forall_isBlock_eq
      B₀ B₂ B₀.property B₂.property hne hblocks).mp v.property
  obtain ⟨hc₀, hc₂⟩ := hcut_mem c
  have hcuts (v : G.CutVertex) : v = c := by
    apply Subtype.ext
    exact B₀.property.inter_subsingleton B₂.property
      hne (hcut_mem v) ⟨hc₀, hc₂⟩
  let f : Fin 3 → G.BlockCutVertex
    | 0 => .inl B₀
    | 1 => .inr c
    | 2 => .inl B₂
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, hne'.symm]
    · rintro (B | v)
      · rcases hblocks B.property with h | h
        · exact ⟨0, congrArg Sum.inl (Subtype.ext h.symm)⟩
        · exact ⟨2, congrArg Sum.inl (Subtype.ext h.symm)⟩
      · rw [hcuts v]
        exact ⟨1, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := ?_ }
  intro a b
  fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj, hc₀, hc₂]

/-- Vertex `0` of the three-vertex path corresponds to the first block. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_apply_zero
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = (B₀ : Set V) ∨ B = (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hblocks 0 = .inl B₀ := by
  rfl

/-- Vertex `1` of the three-vertex path corresponds to the unique cut vertex. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_apply_one
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = (B₀ : Set V) ∨ B = (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hblocks 1 = .inr c := by
  rfl

/-- Vertex `2` of the three-vertex path corresponds to the second block. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_apply_two
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = (B₀ : Set V) ∨ B = (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hblocks 2 = .inl B₂ := by
  rfl

end TauCeti
