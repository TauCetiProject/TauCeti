/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Cycle.Weights
public import TauCeti.Combinatorics.Network.MinCost.NegativeCycle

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
* `TauCeti.IsPotential.eq_lo_of_reweight_pos`, `TauCeti.IsPotential.eq_hi_of_reweight_neg`: for
  such a potential, an arrow of positive reduced cost sits at its lower bound and one of negative
  reduced cost at its upper bound.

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
  refine ⟨fun h v C hC ↦ ?_, fun h v C hC hpos ↦ ?_⟩
  · -- A cycle along the arrows of positive capacity is a residual cycle of the same cost.
    exact (h _ (PositiveHom.isCycle_mapPath_incl_iff.2 hC)
      fun _ ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl C).trans_eq
        (PositiveHom.walkWeight_mapPath_incl _ C)
  · -- A residual cycle of positive capacities is a cycle along those arrows.
    obtain ⟨C, rfl⟩ := PositiveHom.exists_mapPath_incl_eq C hpos
    exact (h C (PositiveHom.isCycle_mapPath_incl_iff.1 hC)).trans_eq
      (PositiveHom.walkWeight_mapPath_incl _ C).symm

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

namespace TauCeti

/-! ### Complementary slackness on the original arrows -/

variable {V : Type*} {Q : V → V → Type*} {K : Type*} [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K] {lo hi f c : Assignment Q K} {p : V → K}

/-- If `p` is a potential for the residual costs on the residual arrows of positive residual
capacity of `f`, and `lo ≤ f`, then `f` sits at its lower bound on every arrow of positive reduced
cost: otherwise the reverse residual copy of the arrow has positive capacity and negative reduced
cost. -/
theorem IsPotential.eq_lo_of_reweight_pos
    (hp : IsPotential (Q := PositiveHom (residualCapacity lo hi f))
      (fun _ _ a ↦ residualCost c a.val) p)
    (hf : lo ≤ f) {x y : V} (e : Q x y) (h : 0 < reweight c p e) : f e = lo e := by
  by_contra hne
  have hcap : 0 < residualCapacity lo hi f (Sum.inr e : ResidualHom Q y x) := by
    rw [residualCapacity_inr, sub_pos]
    exact lt_of_le_of_ne (hf x y e) (Ne.symm hne)
  have hle := isPotential_def.1 hp (⟨Sum.inr e, hcap⟩ : PositiveHom _ y x)
  rw [residualCost_inr] at hle
  rw [reweight_apply] at h
  exact h.not_ge (sub_nonpos.2 ((add_comm _ _).trans_le (le_add_neg_iff_add_le.1 hle)))

/-- If `p` is a potential for the residual costs on the residual arrows of positive residual
capacity of `f`, and `f ≤ hi`, then `f` sits at its upper bound on every arrow of negative reduced
cost: otherwise the forward residual copy of the arrow has positive capacity and negative reduced
cost. -/
theorem IsPotential.eq_hi_of_reweight_neg
    (hp : IsPotential (Q := PositiveHom (residualCapacity lo hi f))
      (fun _ _ a ↦ residualCost c a.val) p)
    (hf : f ≤ hi) {x y : V} (e : Q x y) (h : reweight c p e < 0) : f e = hi e := by
  by_contra hne
  have hcap : 0 < residualCapacity lo hi f (Sum.inl e : ResidualHom Q x y) := by
    rw [residualCapacity_inl, sub_pos]
    exact lt_of_le_of_ne (hf x y e) hne
  have hle := isPotential_def.1 hp (⟨Sum.inl e, hcap⟩ : PositiveHom _ x y)
  rw [residualCost_inl] at hle
  rw [reweight_apply] at h
  exact h.not_ge (sub_nonneg.2 (hle.trans_eq (add_comm _ _)))

end TauCeti
