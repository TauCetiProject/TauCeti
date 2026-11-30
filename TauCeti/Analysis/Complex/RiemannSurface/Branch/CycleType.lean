/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Cycle-type comparisons for fibres of finite holomorphic maps

Compares local multiplicities on a fibre with `fullCycleType` and `orbitCount` of a permutation.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {α : Type*} [Fintype α] [DecidableEq α]
  (f : FiniteHolomorphicMap X Y) {y : Y} {σ : Equiv.Perm α}

/-- If multiplicities over `y` match `fullCycleType σ`, the fibre has `orbitCount σ` points. -/
theorem card_finite_fiber_eq_orbitCount
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    (f.finite_fiber y).toFinset.card = orbitCount σ := by
  have hc := congrArg Multiset.card h; rwa [Multiset.card_map, Finset.card_val,
    Equiv.Perm.fullCycleType_def, ← Equiv.Perm.orbitCount_eq_card_parts_partition] at hc

/-- If local multiplicities over `y` match `fullCycleType σ`, `(f ⁻¹' {y}).ncard = orbitCount σ`. -/
theorem ncard_preimage_singleton_eq_orbitCount
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    (f ⁻¹' {y}).ncard = orbitCount σ :=
  (ncard_eq_toFinset_card _ (f.finite_fiber y)).trans (f.card_finite_fiber_eq_orbitCount h)

/-- If multiplicities match `fullCycleType σ`, ramification indices sum to `|α| - orbitCount σ`. -/
theorem sum_localMultiplicity_sub_one_fiber_eq
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    ∑ x ∈ (f.finite_fiber y).toFinset, (localMultiplicity f x - 1) =
      Fintype.card α - orbitCount σ := by
  have hpos : ∀ x ∈ (f.finite_fiber y).toFinset, 1 ≤ localMultiplicity f x := fun x hx ↦
    Equiv.Perm.pos_of_mem_fullCycleType <| by
      rw [← h]
      exact Multiset.mem_map_of_mem _ hx
  have hsum : ∑ x ∈ (f.finite_fiber y).toFinset, localMultiplicity f x = Fintype.card α := by
    rw [Finset.sum_eq_multiset_sum, congrArg Multiset.sum h, Equiv.Perm.sum_fullCycleType]
  have hadd : ∑ x ∈ (f.finite_fiber y).toFinset, (localMultiplicity f x - 1) +
      (f.finite_fiber y).toFinset.card =
      ∑ x ∈ (f.finite_fiber y).toFinset, localMultiplicity f x := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hpos x hx)
  rw [f.card_finite_fiber_eq_orbitCount h, hsum] at hadd
  omega

end TauCeti.RiemannSurface.FiniteHolomorphicMap
