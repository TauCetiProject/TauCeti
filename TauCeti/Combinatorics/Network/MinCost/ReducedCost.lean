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

* `TauCeti.isMinCost_iff_exists_isPotential`: reduced-cost optimality.

## References

* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, §9.3 (reduced cost optimality conditions).
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*}
variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {lo hi : Assignment Q K}

/-- A potential for the residual costs on the residual network of `f` rises along a residual walk
of positive residual capacities by at most the residual cost of the walk. -/
private theorem le_add_walkWeight_of_isPotential {c f : Assignment Q K} {p : V → K}
    (hp : IsPotential (Q := PositiveHom (residualCapacity lo hi f))
      (fun _ _ a ↦ residualCost c a.val) p)
    {s t : V} (P : ArrowWalk (ResidualHom Q) s t)
    (hpos : ∀ a ∈ P.arrows, 0 < residualCapacity lo hi f a.2.2) :
    p t ≤ p s + walkWeight (residualCost c) P := by
  induction P with
  | nil => rw [walkWeight_nil, add_zero]
  | cons P a ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hpos
    rw [walkWeight_cons, ← add_assoc]
    exact (isPotential_def.1 hp ⟨a, hpos _ (.inr rfl)⟩).trans
      (add_le_add_left (ih fun a' ha' ↦ hpos a' (.inl ha')) _)

variable [Fintype V] [∀ x y, Fintype (Q x y)] {b : V → K}

/-- **Reduced-cost optimality.** A feasible assignment `f` of prescribed excess has minimum cost if
and only if some function `p` on the vertices is a potential for the residual costs on the
residual arrows of positive residual capacity: `p y ≤ p x + residualCost c a` for every such
residual arrow `a` from `x` to `y`. -/
theorem isMinCost_iff_exists_isPotential (c : Assignment Q K) (f : ExcessFlow lo hi b) :
    IsMinCost c f ↔ ∃ p : V → K,
      IsPotential (Q := PositiveHom (residualCapacity lo hi f.val))
        (fun _ _ a ↦ residualCost c a.val) p := by
  rw [isMinCost_iff_forall_isCycle]
  refine ⟨fun h ↦ exists_isPotential_iff.2 (isConservative_iff_forall_isCycle.2 fun v C hC ↦ ?_),
    fun ⟨p, hp⟩ v C _ hpos ↦ ?_⟩
  · -- A cycle along the arrows of positive capacity is a residual cycle of the same cost.
    let φ : @Prefunctor V ⟨PositiveHom (residualCapacity lo hi f.val)⟩ V ⟨ResidualHom Q⟩ :=
      @Prefunctor.mk V ⟨PositiveHom (residualCapacity lo hi f.val)⟩ V ⟨ResidualHom Q⟩ id
        fun a ↦ a.val
    let C' : ArrowWalk (ResidualHom Q) v v :=
      @Prefunctor.mapPath V ⟨PositiveHom (residualCapacity lo hi f.val)⟩ V ⟨ResidualHom Q⟩ φ v v C
    have harrows : C'.arrows = C.arrows.map fun a ↦ ⟨a.1, a.2.1, a.2.2.val⟩ :=
      Prefunctor.arrows_mapPath φ C
    have hcyc : C'.IsCycle := by
      rw [ArrowWalk.isCycle_def, ArrowWalk.vertices_mapPath_of_obj_eq_id φ rfl,
        ← ArrowWalk.length_arrows, harrows, List.length_map, ArrowWalk.length_arrows]
      exact (ArrowWalk.isCycle_def C).1 hC
    have hpos : ∀ a ∈ C'.arrows, 0 < residualCapacity lo hi f.val a.2.2 := by
      intro a ha
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 (harrows ▸ ha)
      exact a.2.2.property
    simpa only [walkWeight_eq_sum_arrows, harrows, List.map_map, Function.comp_def] using
      h C' hcyc hpos
  · -- Summing the potential inequalities around a cycle shows that its cost is nonnegative.
    exact le_add_iff_nonneg_right _ |>.1 (le_add_walkWeight_of_isPotential hp C hpos)

end TauCeti
