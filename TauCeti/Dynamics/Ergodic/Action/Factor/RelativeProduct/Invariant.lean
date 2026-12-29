/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Relative products of an invariant measure

Suppose `T` preserves a finite measure and `a (T x) = a (T y)` holds exactly when
`a x = a y`. Then `Prod.map T T` preserves the relative product over the label `a`.
For a probability measure, this product is the law of two points sampled
independently given their common label.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → X} {a : X → Y}

/-- The relative product over an invariant partition is invariant. -/
theorem _root_.MeasureTheory.MeasurePreserving.relativeSelfJoining_measurePreserving
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    MeasurePreserving (Prod.map T T) (relativeSelfJoining a μ) (relativeSelfJoining a μ) := by
  rw [relativeSelfJoining_eq_compProd ha]
  refine hT.compProd hT.measurable ?_
  filter_upwards [MeasurePreserving.conditionalMeasure_equivariant hT ha hi] with x hx
  exact ⟨hT.measurable, by simpa only [conditionalMeasure_def, Kernel.comap_apply] using hx⟩

end TauCeti
