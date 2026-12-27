/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
import TauCeti.Topology.UnitInterval.Isometry

/-!
# Examples for the rooted Gromov–Hausdorff–Prokhorov space

The rooted class does not depend on the universe of the space. It remembers the root up to a
measure-preserving isometry of the carrier. On the points `0`, `1`, `3` of the line, the roots `0`
and `1` give different classes, whatever the measure. On the unit interval with Lebesgue measure,
the two ends give one class, by reflection, and an end and the midpoint give two. Forgetting the
root identifies the classes in each case.
-/

open MeasureTheory TauCeti
open unitInterval (half)
open scoped unitInterval

universe u w

/-- Lifting a space to a higher universe does not change its rooted class. -/
example (X : Type u) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X)
    (μ : ProbabilityMeasure X) :
    toRootedGHPSpace (ULift.{w} X) (ULift.up x₀) (μ.map ULift.up) = toRootedGHPSpace X x₀ μ := by
  let e : X ≃ᵢ ULift.{w} X := ⟨Equiv.ulift.symm, ULift.edist_up_up⟩
  symm
  rw [toRootedGHPSpace_eq_toRootedGHPSpace_iff, ProbabilityMeasure.toMeasure_map]
  exact ⟨e, e.continuous.measurable.measurePreserving _, rfl⟩

/-- On the points `0`, `1`, `3` of the line, whose mutual distances are distinct, the roots `0` and
`1` give two rooted classes at positive distance at most `1`, with the same unrooted class. This
holds for every probability measure, for instance the uniform one. -/
example (μ : ProbabilityMeasure ({0, 1, 3} : Set ℝ)) :
    let a : ({0, 1, 3} : Set ℝ) := ⟨0, by simp⟩
    let b : ({0, 1, 3} : Set ℝ) := ⟨1, by simp⟩
    0 < dist (toRootedGHPSpace _ a μ) (toRootedGHPSpace _ b μ) ∧
      dist (toRootedGHPSpace _ a μ) (toRootedGHPSpace _ b μ) ≤ 1 ∧
      (toRootedGHPSpace _ a μ).forgetRoot = (toRootedGHPSpace _ b μ).forgetRoot := by
  intro a b
  have : Nonempty ({0, 1, 3} : Set ℝ) := ⟨a⟩
  refine ⟨dist_pos.2 fun h ↦ ?_, ?_, by simp⟩
  · obtain ⟨e, -, he⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 h
    -- The point `3` is at distance `3` from `0`, and no point is at distance `3` from `1`.
    have h3 (z : ({0, 1, 3} : Set ℝ)) : dist b z ≤ 2 := by
      obtain ⟨z, rfl | rfl | rfl⟩ := z <;> norm_num [b, Subtype.dist_eq, Real.dist_eq]
    have h := h3 (e ⟨3, by simp⟩)
    rw [← he, e.dist_eq] at h
    norm_num [a, Subtype.dist_eq, Real.dist_eq] at h
  · refine (dist_toRootedGHPSpace _ _ _ _).trans_le <|
      (rootedGHPDist_le_dist_add_levyProkhorovDist (by simp) _ _).trans_eq ?_
    simp [levyProkhorovDist_self, Subtype.dist_eq, a, b]

/-- The unit interval with Lebesgue measure gives one rooted class when rooted at either end, by
reflection. -/
example :
    let μ : ProbabilityMeasure I := ⟨volume, inferInstance⟩
    toRootedGHPSpace I 0 μ = toRootedGHPSpace I 1 μ := by
  intro μ
  refine toRootedGHPSpace_eq_toRootedGHPSpace_iff.2 ⟨unitInterval.symmIsometryEquiv, ?_, by simp⟩
  simpa [μ] using unitInterval.measurePreserving_symm

/-- The unit interval rooted at an end and at its midpoint gives two rooted classes with the same
unrooted class. This holds for every probability measure, for instance Lebesgue measure. -/
example (μ : ProbabilityMeasure I) :
    toRootedGHPSpace I 0 μ ≠ toRootedGHPSpace I half μ ∧
      (toRootedGHPSpace I 0 μ).forgetRoot = (toRootedGHPSpace I half μ).forgetRoot := by
  refine ⟨fun h ↦ ?_, by simp⟩
  obtain ⟨e, -, he⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 h
  -- The end `0` is at distance `1` from the other end, and no point is that far from the midpoint.
  have h : dist half (e 1) ≤ 2⁻¹ := by
    simpa [Subtype.dist_eq] using
      Metric.mem_closedBall'.1 (unitInterval.eq_closedBall.subset (e 1).property)
  rw [← he, e.dist_eq] at h
  norm_num [Subtype.dist_eq, Real.dist_eq] at h
