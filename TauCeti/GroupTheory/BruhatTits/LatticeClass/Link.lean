/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The link of a lattice class

Let `O` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`.
For a full lattice `L` in a `K`-vector space, the link of its class is the graph induced
on its neighbours. Each neighbour has a unique representative strictly between `𝔪 L`
and `L`. The link records which of these representatives belong to a common chain.

## Main results

* `TauCeti.LatticeClass.graph_adj_neighbor_iff_lt_or_gt`: two neighbours are adjacent
  exactly when their subspaces in the reduction of `L` are strictly comparable.
* `TauCeti.LatticeClass.isClique_neighbor_iff_isChain`: cliques in the link correspond
  to chains of proper nonzero subspaces, including partial flags.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
* `TauCeti.LatticeClass.neighborSubspaceEquiv` gives the correspondence on vertices.
* `Submodule.smul_eq_self_of_maximalIdeal_smul_lt` uses the same reduction of a scalar
  to a power of a uniformizer.
* OpenAI Codex (GPT-6.2 Sol and GPT-6.3 Astra) assisted with the formalization.
-/

public section

open scoped Pointwise
open IsLocalRing (maximalIdeal)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- Two neighbours of the class of `L` are adjacent exactly when one of their residue
subspaces is strictly contained in the other. -/
theorem graph_adj_neighbor_iff_lt_or_gt (L : fullLattices O K V)
    (x y : (graph O K V).neighborSet (mk L)) :
    (graph O K V).Adj x.val y.val ↔
      neighborSubspaceEquiv L x < neighborSubspaceEquiv L y ∨
      neighborSubspaceEquiv L y < neighborSubspaceEquiv L x := by
  have hlt (u v : (graph O K V).neighborSet (mk L)) :
      neighborSubspaceEquiv L u < neighborSubspaceEquiv L v ↔
        neighborEquiv L u < neighborEquiv L v := by
    rw [← Subtype.coe_lt_coe, coe_neighborSubspaceEquiv_apply, coe_neighborSubspaceEquiv_apply,
      OrderIso.lt_iff_lt, ← Subtype.coe_lt_coe]
    exact Subtype.coe_lt_coe
  rw [hlt, hlt, ← mk_neighborEquiv_apply L x, ← mk_neighborEquiv_apply L y]
  constructor
  · intro h
    obtain ⟨a, h₁, h₂⟩ := graph_adj_mk_iff.mp h
    obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
    obtain ⟨n, ha⟩ := Submodule.exists_smul_eq_zpow_smul (V' := V) hϖ hπ a
    rw [h𝔪, ha] at h₁
    rw [ha] at h₂
    -- A nonpositive power enlarges the second representative. A positive power
    -- places it inside its uniformizer multiple, so we can cancel the uniformizer.
    rcases le_or_gt n 0 with hn | hn
    · right
      have hle := Submodule.zpow_smul_le_zpow_smul hπ hn (neighborEquiv L y).val
      rw [zpow_zero, one_smul] at hle
      exact hle.trans_lt h₂
    · left
      have hle := Submodule.zpow_smul_le_zpow_smul hπ (m := 1) (n := n) (by omega)
        (neighborEquiv L y).val
      rw [zpow_one] at hle
      exact Submodule.pointwise_smul_lt_pointwise_smul_iff.mp (h₁.trans_le hle)
  · let rep (u : (graph O K V).neighborSet (mk L)) : fullLattices O K V :=
      ⟨neighborEquiv L u, mem_fullLattices.2 (Submodule.IsFullLattice.of_maximalIdeal_smul_le K
        (neighborEquiv L u).property.1.le (neighborEquiv L u).property.2.le)⟩
    have adj (u v : (graph O K V).neighborSet (mk L))
        (h : neighborEquiv L u < neighborEquiv L v) :
        (graph O K V).Adj (mk (rep v)) (mk (rep u)) := by
      refine graph_adj_mk_of_lt (L := rep v) (M := rep u) ?_ h
      exact (smul_mono_right (maximalIdeal O) (neighborEquiv L v).property.2.le).trans_lt
        (neighborEquiv L u).property.1
    exact fun h ↦ h.elim (fun hxy ↦ (adj x y hxy).symm) (adj y x)

/-- A set of neighbours is a clique in the link of the class of `L` exactly when its image
under `neighborSubspaceEquiv L` is a chain under strict inclusion. -/
theorem isClique_neighbor_iff_isChain (L : fullLattices O K V)
    (s : Set ((graph O K V).neighborSet (mk L))) :
    ((graph O K V).induce ((graph O K V).neighborSet (mk L))).IsClique s ↔
      IsChain (· < ·) (neighborSubspaceEquiv L '' s) := by
  rw [SimpleGraph.isClique_iff, IsChain, (neighborSubspaceEquiv L).injective.injOn.pairwise_image]
  exact ⟨fun h x hx y hy hxy ↦ (graph_adj_neighbor_iff_lt_or_gt L x y).mp
      (SimpleGraph.induce_adj.mp (h hx hy hxy)),
    fun h x hx y hy hxy ↦ SimpleGraph.induce_adj.mpr
      ((graph_adj_neighbor_iff_lt_or_gt L x y).mpr (h hx hy hxy))⟩

end TauCeti.LatticeClass
