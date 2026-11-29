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

## References

* D. N. Kozlov, *The first Cheeger constant of a simplex*, arXiv:1610.07136v2, Section 2.
* Jeromie Beasley, `coboundary-k3-lean` (MIT), https://github.com/dicipler-pixel/coboundary-k3-lean,
  commit `7f5f2c6`: `SimpleGraph.defect_toCochain` adapts the graph-cochain defect calculation from
  `CoboundaryK3/Basic.lean` and `CoboundaryK3/Staircase.lean`.
-/

public section

open Finset

namespace SimpleGraph

/-- The defect of `G.toCochain hc` equals `#G.oddTripleFinset * ℓ c`. -/
theorem defect_toCochain {V Γ : Type*} [Fintype V] [LinearOrder V] [Group Γ] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : GroupNorm Γ) {c : Γ} (hc : c * c = 1) :
    (G.toCochain hc).defect ℓ = #G.oddTripleFinset * ℓ c := by
  have hcard : #G.oddTripleFinset =
      #{t : V × V × V | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        Xor (G.Adj t.1 t.2.1) (Xor (G.Adj t.2.1 t.2.2) (G.Adj t.2.2 t.1))} := by
    simpa only [oddTripleFinset_def, filter_edgeFinset_toFinset_subset] using
      G.card_filter_lt_xor_adj_triple_eq_card_powersetCard_three_odd.symm
  rw [TauCeti.Cochain.defect_complete, hcard]
  simp_rw [G.holonomy_toCochain hc, apply_ite ℓ, map_one_eq_zero ℓ, ← sum_filter, filter_filter,
    sum_const, nsmul_eq_mul, and_assoc]

end SimpleGraph
