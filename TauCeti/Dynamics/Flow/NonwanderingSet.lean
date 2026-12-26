/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
import Mathlib.Dynamics.FixedPoints.Basic
import TauCeti.Dynamics.Flow.Basic

/-!
# Non-wandering points of a flow

A point is non-wandering if, for every neighbourhood and every time bound, some point of the
neighbourhood returns to it at or after that bound. The non-wandering set is closed and is
preserved by every time map when time is commutative. Under the appropriate order hypotheses, it
contains the ω-limit set of every point and every point with a positive period.
-/

public section

open Filter Set Topology

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X] [AddZero τ] [Preorder τ]
  {φ : Flow τ X} {x : X}

/-- The non-wandering set consists of points whose neighbourhoods admit arbitrarily late
returns. The point that returns can depend on the neighbourhood and the time bound. -/
def nonwanderingSet (φ : Flow τ X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ T : τ, ∃ t ≥ T, ∃ y ∈ U, φ t y ∈ U}

/-- The neighbourhood return criterion for membership in the non-wandering set. -/
theorem mem_nonwanderingSet_iff :
    x ∈ φ.nonwanderingSet ↔
      ∀ U ∈ 𝓝 x, ∀ T : τ, ∃ t ≥ T, ∃ y ∈ U, φ t y ∈ U :=
  (Iff.rfl)

/-- The non-wandering set of a flow is closed. -/
theorem isClosed_nonwanderingSet (φ : Flow τ X) : IsClosed φ.nonwanderingSet := by
  refine isClosed_of_closure_subset fun x hx ↦ mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hx V (hV.mem_nhds hxV)
  exact mem_nonwanderingSet_iff.1 hy U (mem_of_superset (hV.mem_nhds hyV) hVU) T

variable {σ : Type*} [TopologicalSpace σ] [AddCommMonoid σ]

/-- Every time map of a flow with commutative time preserves its non-wandering set. -/
theorem isInvariant_nonwanderingSet [Preorder σ] (ψ : Flow σ X) :
    IsInvariant ψ ψ.nonwanderingSet := by
  intro s x hx
  refine mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  obtain ⟨t, ht, y, hy, hret⟩ := mem_nonwanderingSet_iff.1 hx ((ψ s) ⁻¹' U)
    ((ψ.continuous_toFun s).continuousAt.preimage_mem_nhds hU) T
  exact ⟨t, ht, ψ s y, hy, ψ.apply_comm s t y ▸ hret⟩

/-- Every point of the ω-limit set of an orbit belongs to the flow's non-wandering set. -/
theorem omegaLimit_subset_nonwanderingSet [Preorder σ] [IsDirectedOrder σ]
    [ExistsAddOfLE σ] [AddLeftReflectLE σ] (ψ : Flow σ X) (z : X) :
    omegaLimit atTop ψ {z} ⊆ ψ.nonwanderingSet := by
  intro x hx
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hx
  refine mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  obtain ⟨s, hs⟩ := (hx U hU).exists
  obtain ⟨t, hst, ht⟩ := frequently_atTop.1 (hx U hU) (s + T)
  obtain ⟨d, rfl⟩ := exists_add_of_le hst
  refine ⟨T + d, ?_, ψ s z, hs, ?_⟩
  · exact le_of_add_le_add_left (by simpa only [add_assoc] using hst)
  · rwa [← map_add, add_comm (T + d) s, ← add_assoc]

/-- A point with a positive return time in a flow with Archimedean time is non-wandering. -/
theorem mem_nonwanderingSet_of_apply_eq_self [PartialOrder σ] [Archimedean σ]
    {ψ : Flow σ X} {p : σ}
    (hp : 0 < p) (hpx : ψ p x = x) : x ∈ ψ.nonwanderingSet := by
  refine mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  obtain ⟨n, hn⟩ := Archimedean.arch T hp
  refine ⟨n • p, hn, x, mem_of_mem_nhds hU, ?_⟩
  have hiterate : Function.IsFixedPt ((ψ p)^[n]) x := Function.IsFixedPt.iterate hpx n
  rw [ψ.map_nsmul, hiterate.eq]
  exact mem_of_mem_nhds hU

end Flow
