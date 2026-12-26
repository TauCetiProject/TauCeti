/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Dynamics.FixedPoints.Basic
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.Flow.Basic

/-!
# Non-wandering points of a semiflow

A point is non-wandering if, for every neighbourhood and every time bound, some point of the
neighbourhood returns to it at or after that bound. This holds at every point of an ω-limit set and
at every point with a positive period.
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

variable {ψ : Flow (AddSubmonoid.nonneg ℝ) X}

/-- Every point of the ω-limit set of a semiflow belongs to its non-wandering set. -/
theorem omegaLimit_subset_nonwanderingSet (z : X) :
    omegaLimit atTop ψ {z} ⊆ ψ.nonwanderingSet := by
  intro x hx
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hx
  refine mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  obtain ⟨s, hs⟩ := (hx U hU).exists
  obtain ⟨t, hst, ht⟩ := frequently_atTop.1 (hx U hU) (s + T)
  obtain ⟨d, rfl⟩ := exists_add_of_le hst
  refine ⟨T + d, ?_, ψ s z, hs, ?_⟩
  · exact le_add_of_nonneg_right (AddSubmonoid.mem_nonneg.1 d.property)
  · rwa [← map_add, add_comm (T + d) s, ← add_assoc]

/-- A point of a semiflow with a positive return time is non-wandering. -/
theorem mem_nonwanderingSet_of_apply_eq_self {p : AddSubmonoid.nonneg ℝ}
    (hp : 0 < p) (hpx : ψ p x = x) : x ∈ ψ.nonwanderingSet := by
  refine mem_nonwanderingSet_iff.2 fun U hU T ↦ ?_
  have hp' : 0 < (p : ℝ) := hp
  obtain ⟨n, hn⟩ := exists_lt_nsmul hp' (T : ℝ)
  refine ⟨n • p, Subtype.coe_le_coe.1 hn.le, x, mem_of_mem_nhds hU, ?_⟩
  have hiterate : Function.IsFixedPt ((ψ p)^[n]) x := Function.IsFixedPt.iterate hpx n
  rw [ψ.map_nsmul, hiterate.eq]
  exact mem_of_mem_nhds hU

end Flow
