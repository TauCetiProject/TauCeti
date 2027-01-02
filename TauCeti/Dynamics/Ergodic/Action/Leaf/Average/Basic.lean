/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Measure
public import Mathlib.Probability.Kernel.Defs

/-!
# The average of normalized leaf measures

The normalized measures form a finite kernel. Integration of the kernel gives the
leaf average of the initial measure.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti

/-- Sample a point and then sample its normalized leaf law. -/
noncomputable def leafAverage {X V Y : Type*} [MeasurableSpace X]
    [Group V] [MulAction V X] [MeasurableSpace V] (μ : Measure X) (m : Measure V)
    (a : X → Y) : Measure X :=
  μ.bind (normalizedLeaf m a)

theorem leafAverage_def {X V Y : Type*} [MeasurableSpace X] [Group V] [MulAction V X]
    [MeasurableSpace V] (μ : Measure X) (m : Measure V) (a : X → Y) :
    leafAverage μ m a = μ.bind (normalizedLeaf m a) := (rfl)

theorem leafAverage_apply {X V Y : Type*} [MeasurableSpace X] [Group V] [MulAction V X]
    [MeasurableSpace V] [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) (m : Measure V) [SFinite m] {a : X → Y} (ha : Measurable a)
    {s : Set X} (hs : MeasurableSet s) :
    leafAverage μ m a s = ∫⁻ x, normalizedLeaf m a x s ∂μ :=
  Measure.bind_apply hs (measurable_normalizedLeaf m ha).aemeasurable

section Kernel

variable {V X Y : Type*} [Group V] [MulAction V X] [MeasurableSpace V]
  [MeasurableSpace X] [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]
  (m : Measure V) [SFinite m] {a : X → Y} (ha : Measurable a)

/-- The normalized leaf measures form a finite kernel. -/
noncomputable def leafKernel (ha : Measurable a) : Kernel X X :=
  ⟨normalizedLeaf m a, measurable_normalizedLeaf m ha⟩

@[simp] theorem leafKernel_apply (x : X) :
    leafKernel m ha x = normalizedLeaf m a x := (rfl)

theorem coe_leafKernel : ⇑(leafKernel m ha) = normalizedLeaf m a :=
  funext (leafKernel_apply m ha)

theorem bind_leafKernel (μ : Measure X) : μ.bind (leafKernel m ha) = leafAverage μ m a := by
  rw [coe_leafKernel, leafAverage_def]

instance : IsFiniteKernel (leafKernel m ha) where
  exists_univ_le := by
    refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
    rw [leafKernel_apply, normalizedLeaf_def]
    exact prob_le_one

end Kernel

end MeasureTheory.Measure
