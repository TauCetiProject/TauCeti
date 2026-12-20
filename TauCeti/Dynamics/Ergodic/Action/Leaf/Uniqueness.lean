/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Basic
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Entropy
import TauCeti.Probability.Kernel.Composition.Stationary

/-!
# Identifying the conditional Haar law

Two kernels that preserve a probability have the same joint law with
the base point if both are constant on the same atoms and supported
there. Equality of the kernels follows by uniqueness of disintegration.
-/

public section

open MeasureTheory ProbabilityTheory Set MulAction
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [MeasurableSpace V] [MeasurableMul V]
  [MeasurableSMul₂ V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] (m : Measure V) [SFinite m]
  (η : SubordinatePartition G μ V Y)

/-- The conditional law on almost every atom equals the normalized leaf law for `m`.
For Haar measure, this gives the Haar conditional law. -/
def HasNormalizedLeafConditionals : Prop :=
  ∀ᵐ x ∂μ, conditionalMeasure μ η.label x = normalizedLeaf m η.label x

omit [MeasurableMul V] [MeasurableSMul₂ V X] [SFinite m] in
theorem hasNormalizedLeafConditionals_iff :
    HasNormalizedLeafConditionals m η ↔
      ∀ᵐ x ∂μ, conditionalMeasure μ η.label x = normalizedLeaf m η.label x := Iff.rfl

omit [MeasurableMul V] [MeasurableSMul₂ V X] [SFinite m] in
/-- Normalized leaf conditional laws determine the average measure. -/
theorem HasNormalizedLeafConditionals.leafAverage_eq (h : HasNormalizedLeafConditionals m η) :
    Measure.leafAverage μ m η.label = μ := by
  rw [Measure.leafAverage_def]
  exact (Measure.bind_congr_right (Filter.EventuallyEq.symm
    ((hasNormalizedLeafConditionals_iff m η).mp h))).trans
    (Measurable.bind_conditionalMeasure η.measurable_label)

/-- If averaging over leaves returns the original measure, the conditional
laws themselves are normalized leaf laws. -/
theorem _root_.MeasureTheory.Measure.hasNormalizedLeafConditionals_of_leafAverage_eq
    [m.IsMulRightInvariant]
    (he : Measure.leafAverage μ m η.label = μ) : HasNormalizedLeafConditionals m η := by
  let κ := (factorDisintegration η.label μ).comap η.label η.measurable_label
  let ρ := Measure.leafKernel m η.measurable_label
  have hκ : μ.bind κ = μ := by
    have heq := Measurable.bind_conditionalMeasure (μ := μ) η.measurable_label
    rw [funext (conditionalMeasure_def μ η.label)] at heq
    exact heq
  have hrow : ⇑ρ = normalizedLeaf m η.label :=
    funext (Measure.leafKernel_apply m η.measurable_label)
  have hρ : μ.bind ρ = μ := by rwa [hrow, ← Measure.leafAverage_def]
  rw [hasNormalizedLeafConditionals_iff]
  simp_rw [conditionalMeasure_def, ← hrow]
  apply ae_eq_of_stationary_kernels hκ hρ
  · simp only [ρ, Measure.leafKernel_apply]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_normalizedLeaf_eq m η.measurable_label x] with y hy
    exact congrArg (factorDisintegration η.label μ) hy
  · filter_upwards [η.ae_atom_subset_orbit, ae_ae_conditionalMeasure_eq η.measurable_label μ]
      with x ho hmem
    rw [conditionalMeasure_def] at hmem
    simp only [ρ, Measure.leafKernel_apply]
    filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)
  · filter_upwards [ae_ae_conditionalMeasure_eq η.measurable_label μ] with x hmem
    rw [conditionalMeasure_def] at hmem
    filter_upwards [hmem] with y hy using congrArg (factorDisintegration η.label μ) hy

omit [MeasurableMul V] [SFinite m] [MeasurableSMul₂ V X] in
/-- Equality of full conditional laws gives equality on the refined label. -/
theorem HasNormalizedLeafConditionals.sameFineLaw (A : ExpandingAction μ V)
    (h : HasNormalizedLeafConditionals m η) : SameFineLaw A m η := by
  rw [sameFineLaw_iff]
  filter_upwards [(hasNormalizedLeafConditionals_iff m η).mp h] with x hx
  rw [hx]

end TauCeti
