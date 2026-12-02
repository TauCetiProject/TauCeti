/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import Mathlib.Tactic.FinCases

/-!
# Block--cut graphs with two blocks

This file identifies the block--cut incidence graph when a graph has exactly two blocks and one
cut vertex, contained in both blocks. The incidence graph is the three-vertex path with the cut
vertex in the middle.

The construction is independent of any particular example. Its application lemmas expose where
the three vertices go, so consumers need not unfold the isomorphism.
-/

public section

namespace SimpleGraph

open Set

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- If a graph has exactly two distinct blocks and one cut vertex belonging to both, then its
block--cut incidence graph is the path on three vertices. The path endpoints correspond to the two
blocks, and its middle vertex corresponds to the cut vertex. -/
noncomputable def pathGraphThreeIsoBlockCutGraph
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex) (hne : B₀ ≠ B₂)
    (hblocks : ∀ B : G.BlockVertex, B = B₀ ∨ B = B₂)
    (hcuts : ∀ v : G.CutVertex, v = c)
    (hc₀ : (c : V) ∈ (B₀ : Set V)) (hc₂ : (c : V) ∈ (B₂ : Set V)) :
    pathGraph 3 ≃g G.blockCutGraph := by
  let f : Fin 3 → G.BlockCutVertex
    | 0 => .inl B₀
    | 1 => .inr c
    | 2 => .inl B₂
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, hne.symm]
    · rintro (B | v)
      · rcases hblocks B with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
      · rw [hcuts v]
        exact ⟨1, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := ?_ }
  intro a b
  fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj, hc₀, hc₂]

/-- Vertex `0` of the three-vertex path corresponds to the first block. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_zero
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex) (hne : B₀ ≠ B₂)
    (hblocks : ∀ B : G.BlockVertex, B = B₀ ∨ B = B₂)
    (hcuts : ∀ v : G.CutVertex, v = c)
    (hc₀ : (c : V) ∈ (B₀ : Set V)) (hc₂ : (c : V) ∈ (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hne hblocks hcuts hc₀ hc₂ 0 = .inl B₀ := by
  rfl

/-- Vertex `1` of the three-vertex path corresponds to the unique cut vertex. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_one
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex) (hne : B₀ ≠ B₂)
    (hblocks : ∀ B : G.BlockVertex, B = B₀ ∨ B = B₂)
    (hcuts : ∀ v : G.CutVertex, v = c)
    (hc₀ : (c : V) ∈ (B₀ : Set V)) (hc₂ : (c : V) ∈ (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hne hblocks hcuts hc₀ hc₂ 1 = .inr c := by
  rfl

/-- Vertex `2` of the three-vertex path corresponds to the second block. -/
@[simp]
theorem pathGraphThreeIsoBlockCutGraph_two
    (B₀ B₂ : G.BlockVertex) (c : G.CutVertex) (hne : B₀ ≠ B₂)
    (hblocks : ∀ B : G.BlockVertex, B = B₀ ∨ B = B₂)
    (hcuts : ∀ v : G.CutVertex, v = c)
    (hc₀ : (c : V) ∈ (B₀ : Set V)) (hc₂ : (c : V) ∈ (B₂ : Set V)) :
    pathGraphThreeIsoBlockCutGraph B₀ B₂ c hne hblocks hcuts hc₀ hc₂ 2 = .inl B₂ := by
  rfl

end SimpleGraph
