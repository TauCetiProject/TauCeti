/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Cycle-type comparisons for fibres of finite holomorphic maps

Compares local multiplicities on a fibre with `fullCycleType` and `orbitCount` of a permutation.
-/

public section

open Set

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {α : Type*} [Fintype α] [DecidableEq α]
  (f : FiniteHolomorphicMap X Y) {y : Y} {σ : Equiv.Perm α}

/-- If multiplicities over `y` match `fullCycleType σ`, the fibre has `orbitCount σ` points. -/
theorem card_finite_fiber_eq_orbitCount
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    (f.finite_fiber y).toFinset.card = orbitCount σ :=
  Equiv.Perm.card_eq_orbitCount_of_map_eq_fullCycleType h

/-- If local multiplicities over `y` match `fullCycleType σ`, `(f ⁻¹' {y}).ncard = orbitCount σ`. -/
theorem ncard_preimage_singleton_eq_orbitCount
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    (f ⁻¹' {y}).ncard = orbitCount σ :=
  (ncard_eq_toFinset_card _ (f.finite_fiber y)).trans (f.card_finite_fiber_eq_orbitCount h)

/-- If multiplicities match `fullCycleType σ`, ramification indices sum to `|α| - orbitCount σ`. -/
theorem sum_localMultiplicity_sub_one_fiber_eq
    (h : (f.finite_fiber y).toFinset.val.map (localMultiplicity f) = Equiv.Perm.fullCycleType σ) :
    ∑ x ∈ (f.finite_fiber y).toFinset, (localMultiplicity f x - 1) =
      Fintype.card α - orbitCount σ :=
  Equiv.Perm.sum_sub_one_eq_card_sub_orbitCount_of_map_eq_fullCycleType h

end TauCeti.RiemannSurface.FiniteHolomorphicMap
