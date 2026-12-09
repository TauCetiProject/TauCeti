/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Cycle.Weights
public import TauCeti.Combinatorics.Network.MinCost.NegativeCycle

import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Reduced-cost optimality of minimum-cost flows

A feasible assignment `f` of prescribed excess has minimum cost exactly when some function `p` on
the vertices is a potential for the residual costs on the residual network of `f`: every residual
arrow `a` from `x` to `y` of positive residual capacity has nonnegative reduced cost
`residualCost c a + p x - p y`. Read on the original arrows, an arrow `e` from `x` to `y` of
negative reduced cost `c e + p x - p y` sits at its upper bound, since its forward copy has
capacity zero, and one of positive reduced cost sits at its lower bound.

By the negative-cycle criterion, minimum cost means that no cycle of the residual network has
negative residual cost. Closed walks of the residual network split into cycles, so this says that
the residual costs are conservative on the residual network, and a conservative weight on
finitely many arrows has a potential.

## Main results

* `TauCeti.isMinCost_iff_isConservative`: minimum cost means that the residual costs are
  conservative on the residual network.
* `TauCeti.isMinCost_iff_exists_isPotential`: reduced-cost optimality.

## References

* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, §9.3 (reduced cost optimality conditions).
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*}
variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {lo hi : Assignment Q K}

variable [Fintype V] [∀ x y, Fintype (Q x y)] {b : V → K}

/-- A feasible assignment `f` of prescribed excess has minimum cost if and only if the residual
costs are conservative on the residual arrows of positive residual capacity: no closed walk along
them has negative residual cost. -/
theorem isMinCost_iff_isConservative (c : Assignment Q K) (f : ExcessFlow lo hi b) :
    IsMinCost c f ↔
      IsConservative (Q := PositiveHom (residualCapacity lo hi f.val))
        (fun _ _ a ↦ residualCost c a.val) := by
  rw [isMinCost_iff_forall_isCycle, isConservative_iff_forall_isCycle]
  -- Pushing a walk to the residual arrows keeps its residual cost.
  have hcost {v : V} (C : ArrowWalk (PositiveHom (residualCapacity lo hi f.val)) v v) :=
    @Prefunctor.addWeight_mapPath V ⟨PositiveHom (residualCapacity lo hi f.val)⟩ K _ V
      ⟨ResidualHom Q⟩ (PositiveHom.incl _) (fun {_ _} a ↦ residualCost c a) v v C
  refine ⟨fun h v C hC ↦ ?_, fun h v C hC hpos ↦ ?_⟩
  · -- A cycle along the arrows of positive capacity is a residual cycle of the same cost.
    exact (h _ (PositiveHom.isCycle_mapPath_incl_iff.2 hC)
      fun _ ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl C).trans_eq (hcost C)
  · -- A residual cycle of positive capacities is a cycle along those arrows.
    obtain ⟨C, rfl⟩ := PositiveHom.exists_mapPath_incl_eq C hpos
    exact (h C (PositiveHom.isCycle_mapPath_incl_iff.1 hC)).trans_eq (hcost C).symm

/-- **Reduced-cost optimality.** A feasible assignment `f` of prescribed excess has minimum cost if
and only if some function `p` on the vertices is a potential for the residual costs on the
residual arrows of positive residual capacity: `p y ≤ p x + residualCost c a` for every such
residual arrow `a` from `x` to `y`. -/
theorem isMinCost_iff_exists_isPotential (c : Assignment Q K) (f : ExcessFlow lo hi b) :
    IsMinCost c f ↔ ∃ p : V → K,
      IsPotential (Q := PositiveHom (residualCapacity lo hi f.val))
        (fun _ _ a ↦ residualCost c a.val) p := by
  rw [isMinCost_iff_isConservative, exists_isPotential_iff]

end TauCeti
