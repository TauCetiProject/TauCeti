/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Basic
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Entropy

/-!
# Identifying the conditional Haar law

`Measure.HasNormalizedLeafConditionals` states that almost every conditional law
equals the normalized leaf law. For a right invariant measure `m`, this is
equivalent to `Measure.leafAverage μ m η.label = μ`. The converse uses
`ProbabilityTheory.Kernel.Invariant.ae_eq` to identify the two kernels.
-/

public section

open MeasureTheory ProbabilityTheory Set MulAction
open scoped ENNReal

open TauCeti

namespace MeasureTheory.Measure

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

variable {m η} in
omit [MeasurableMul V] [MeasurableSMul₂ V X] [SFinite m] in
/-- If the conditional laws are the normalized leaf laws, the leaf average of `μ` is `μ`. -/
theorem HasNormalizedLeafConditionals.leafAverage_eq (h : HasNormalizedLeafConditionals m η) :
    Measure.leafAverage μ m η.label = μ := by
  rw [Measure.leafAverage_def]
  rw [Measure.bind_congr_right (Filter.EventuallyEq.symm
    ((hasNormalizedLeafConditionals_iff m η).mp h)), funext (conditionalMeasure_def μ η.label)]
  simpa only [Kernel.coe_comap, Function.comp_def] using
    (η.measurable_label.invariant_factorDisintegration_comap μ).def

/-- If averaging over leaves returns the original measure, the conditional
laws themselves are normalized leaf laws. -/
theorem hasNormalizedLeafConditionals_of_leafAverage_eq
    [m.IsMulRightInvariant]
    (he : Measure.leafAverage μ m η.label = μ) : HasNormalizedLeafConditionals m η := by
  let κ := (factorDisintegration η.label μ).comap η.label η.measurable_label
  let ρ := Measure.leafKernel m η.measurable_label
  have hκ : κ.Invariant μ := η.measurable_label.invariant_factorDisintegration_comap μ
  have hrow : ⇑ρ = normalizedLeaf m η.label :=
    funext (Measure.leafKernel_apply m η.measurable_label)
  have hρ : ρ.Invariant μ := by rwa [Kernel.Invariant, hrow, ← Measure.leafAverage_def]
  rw [hasNormalizedLeafConditionals_iff]
  simp_rw [conditionalMeasure_def, ← hrow]
  apply Kernel.Invariant.ae_eq hκ hρ
  · simp only [ρ, Measure.leafKernel_apply]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_normalizedLeaf_eq m η.measurable_label x] with y hy
    simp only [κ, Kernel.comap_apply]
    exact congrArg (factorDisintegration η.label μ) hy
  · filter_upwards [η.ae_atom_subset_orbit, ae_ae_conditionalMeasure_eq η.measurable_label μ]
      with x ho hmem
    simp only [ρ, Measure.leafKernel_apply]
    rw [conditionalMeasure_def] at hmem
    simp only [κ, Kernel.comap_apply]
    filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)
  · exact η.measurable_label.ae_ae_factorDisintegration_comap_eq μ

variable {m η} in
omit [MeasurableMul V] [SFinite m] [MeasurableSMul₂ V X] in
/-- Equality of full conditional laws gives equality on the refined label. -/
theorem HasNormalizedLeafConditionals.sameFineLaw (A : ExpandingAction μ V)
    (h : HasNormalizedLeafConditionals m η) : SameFineLaw A m η := by
  rw [sameFineLaw_iff]
  filter_upwards [(hasNormalizedLeafConditionals_iff m η).mp h] with x hx
  rw [hx]

end MeasureTheory.Measure
