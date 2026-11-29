/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.Cochain.SimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.OddTriple

/-!
# Odd-triple defect of graph cochains

Evaluating the defect of a graph cochain `G.toCochain hc` on `TwoComplex.complete V` counts the
odd triples `#G.oddTripleFinset` weighted by `ℓ c`:

* `SimpleGraph.defect_toCochain`: `(G.toCochain hc).defect ℓ = #G.oddTripleFinset * ℓ c`.
-/

public section

open Finset

namespace SimpleGraph

/-- The defect of `G.toCochain hc` equals `#G.oddTripleFinset * ℓ c`. -/
theorem defect_toCochain {V Γ : Type*} [Fintype V] [LinearOrder V] [Group Γ] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : GroupNorm Γ) {c : Γ} (hc : c * c = 1) :
    (G.toCochain hc).defect ℓ = #G.oddTripleFinset * ℓ c := by
  rw [TauCeti.Cochain.defect_complete, G.card_oddTripleFinset_eq_card_filter_lt]
  simp_rw [G.holonomy_toCochain hc, apply_ite ℓ, map_one_eq_zero ℓ, ← sum_filter, filter_filter,
    sum_const, nsmul_eq_mul, and_assoc]

end SimpleGraph
