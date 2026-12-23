/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Enlarging submodules along a preconnected graph

A vertex labels a vector, and an edge lets us adjoin the vector at one endpoint
to a submodule containing the vector at the other. The graph may be infinite.
To reach a single vector in the span, it suffices to follow finitely many paths.
-/

public section

open Submodule

namespace SimpleGraph

variable {R V ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  {G : SimpleGraph ι} {v : ι → V}

/-- Suppose `P` is preserved when a submodule containing `v i` is enlarged by adjoining
`v j` for a neighbor `j` of `i`. Starting with any submodule satisfying `P` and containing
one vertex vector, we can enlarge it to contain any specified vector in the span of
the family while preserving `P`. -/
theorem Preconnected.exists_extension_of_mem_span (hG : G.Preconnected)
    {P : Submodule R V → Prop}
    (hstep : ∀ U, P U → ∀ ⦃i j⦄, v i ∈ U → G.Adj i j → P (U ⊔ R ∙ v j))
    {w : V} (hw : w ∈ span R (Set.range v)) (i₀ : ι) :
    ∀ U, P U → v i₀ ∈ U → ∃ W, U ≤ W ∧ P W ∧ w ∈ W := by
  induction hw using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro U hU h₀
    induction (G.reachable_iff_reflTransGen _ _).mp (hG i₀ i) with
    | refl => exact ⟨U, le_rfl, hU, h₀⟩
    | @tail j k _ hjk ih =>
      obtain ⟨W, hUW, hW, hj⟩ := ih
      exact ⟨W ⊔ R ∙ v k, hUW.trans le_sup_left, hstep W hW hj hjk,
        mem_sup_right (mem_span_singleton_self _)⟩
  | zero => exact fun U hU _ ↦ ⟨U, le_rfl, hU, U.zero_mem⟩
  | add x y _ _ ihx ihy =>
    intro U hU h₀
    obtain ⟨W, hUW, hW, hx⟩ := ihx U hU h₀
    obtain ⟨Z, hWZ, hZ, hy⟩ := ihy W hW (hUW h₀)
    exact ⟨Z, hUW.trans hWZ, hZ, Z.add_mem (hWZ hx) hy⟩
  | smul a x _ ih =>
    intro U hU h₀
    obtain ⟨W, hUW, hW, hx⟩ := ih U hU h₀
    exact ⟨W, hUW, hW, W.smul_mem a hx⟩

end SimpleGraph
