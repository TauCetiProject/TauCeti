/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.ProductMeasure

/-!
# Invariance of infinite product measures

The product of an arbitrary family of left-invariant probability measures on groups is
left-invariant on the product group. For finite products of σ-finite measures this is Mathlib's
`MeasureTheory.Measure.pi.isMulLeftInvariant`. In particular the joint law of an arbitrary family
of independent Haar distributed random elements is left-invariant.
-/

public section

namespace MeasureTheory.Measure

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
  [∀ i, MeasurableMul (G i)]

/-- A product of left-invariant probability measures is left-invariant. -/
@[to_additive /-- A product of left-invariant probability measures is left-invariant. -/]
instance infinitePi.isMulLeftInvariant (μ : ∀ i, Measure (G i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, (μ i).IsMulLeftInvariant] : (infinitePi μ).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    refine (infinitePi_map_pi μ fun i ↦ measurable_const_mul (g i)).trans ?_
    simp only [map_mul_left_eq_self]

end MeasureTheory.Measure
