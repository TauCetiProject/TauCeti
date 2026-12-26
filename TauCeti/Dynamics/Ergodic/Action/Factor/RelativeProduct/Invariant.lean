/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Relative products of an invariant measure

Draw a point from the invariant probability. Then draw a second point
conditionally on the first label. If the dynamics preserve equality
of labels in both directions, the law of this pair is invariant.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X ≃ᵐ X} {a : X → Y}

/-- The relative product over an invariant partition is invariant. -/
theorem _root_.MeasureTheory.MeasurePreserving.relativeSelfJoining_measurePreserving
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    MeasurePreserving (Prod.map T T) (relativeSelfJoining a μ) (relativeSelfJoining a μ) := by
  rw [relativeSelfJoining_eq_compProd ha]
  let κ := (factorDisintegration a μ).comap a ha
  have hm : Measurable (Prod.map T T) := T.measurable.prodMap T.measurable
  refine ⟨hm, ?_⟩
  have he : κ.map T =ᵐ[μ] κ.comap T T.measurable := by
    filter_upwards [MeasurePreserving.conditionalMeasure_equivariant hT ha hi] with x hx
    rw [conditionalMeasure_def, conditionalMeasure_def] at hx
    simp only [κ, Kernel.map_apply _ T.measurable, Kernel.comap_apply]
    exact hx
  have hf : Prod.map T T = (Prod.map T id) ∘ (Prod.map id T) := rfl
  rw [hf, ← Measure.map_map (T.measurable.prodMap measurable_id)
    (measurable_id.prodMap T.measurable), ← Measure.compProd_map T.measurable,
    Measure.compProd_congr he, Measure.map_prodMap_compProd_comap, hT.map_eq]

end TauCeti
