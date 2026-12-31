/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Algebra.Group.AlmostPeriodic

/-!
# Examples of almost periodic functions

On the discrete group `ℤ` the exponential `n ↦ e(nθ)` is almost periodic for every real `θ`: its
translates are its multiples by unimodular constants. In contrast, the indicator function of the
identity of an infinite discrete group is not almost periodic, because its translates are the
indicator functions of the points of the group, which lie at distance `1` from one another.

## Main results

* `BoundedContinuousFunction.isAddAlmostPeriodic_int_exp`: `n ↦ e(nθ)` is almost periodic on `ℤ`.
* `BoundedContinuousFunction.not_isAlmostPeriodic_indicator_singleton_one`,
  `BoundedContinuousFunction.not_isAddAlmostPeriodic_indicator_singleton_zero`: the indicator
  function of the identity of an infinite discrete group is not almost periodic.
-/

public section

open Set
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- The exponential `n ↦ e(nθ)` is almost periodic on `ℤ`. -/
theorem isAddAlmostPeriodic_int_exp (θ : ℝ) :
    (ofNormedAddCommGroupDiscrete (fun n : ℤ => (Circle.exp (2 * Real.pi * (n * θ)) : ℂ)) 1
      fun _ => (Circle.norm_coe _).le).IsAddAlmostPeriodic :=
  isAddAlmostPeriodic_of_map_add_eq_mul fun m n => by simp [add_mul, mul_add, Complex.exp_add]

/-- The indicator function of the identity of an infinite discrete group is not almost periodic. -/
@[to_additive not_isAddAlmostPeriodic_indicator_singleton_zero
  /-- The indicator function of the identity of an infinite discrete additive group is not almost
  periodic. -/]
theorem not_isAlmostPeriodic_indicator_singleton_one {G : Type*} [Group G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] :
    ¬(indicator ({1} : Set G) (isClopen_discrete _)).IsAlmostPeriodic := by
  intro h
  obtain ⟨s, hs, hnet⟩ := isAlmostPeriodic_iff_exists_finite.1 h 1 one_pos
  obtain ⟨x, hx⟩ := hs.exists_notMem
  obtain ⟨a, ha, hxa⟩ := hnet x
  have hne : a * x⁻¹ ≠ 1 := fun h => hx (mul_inv_eq_one.1 h ▸ ha)
  simpa [hne] using hxa x⁻¹

/-- The indicator function of `0` is not almost periodic on `ℤ`. -/
example : ¬(indicator ({0} : Set ℤ) (isClopen_discrete _)).IsAddAlmostPeriodic :=
  not_isAddAlmostPeriodic_indicator_singleton_zero

end BoundedContinuousFunction
