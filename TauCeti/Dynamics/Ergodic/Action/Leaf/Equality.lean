/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Invariant
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Equality
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Uniqueness
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Invariance
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Entropy and Haar measure on contracting leaves

Let `A` be an expanding action with almost everywhere free leaf action and `η` a subordinate
partition. For finite `μ`, the conditional measures are normalized Haar measures exactly when
`V` preserves `μ`. If `μ` is a probability and `η` is increasing, the entropy of `η.label ∘ A.T`
given `η.label` is at most the logarithm of `A.haarChar`, with equality exactly in this case.
`Leaf/Support.lean` bounds the conditional entropy of the restricted partition.
`Leaf/StableEntropy.lean` and `Leaf/TotalEntropy.lean` deduce bounds for the measure entropy.
See Margulis and Tomanov (1994), §9.
-/

public section

open MeasureTheory MulAction
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [IsTopologicalGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition G μ V Y) (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x))

include hfree

omit [LocallyCompactSpace X] [T2Space X] in
include A in
/-- If the leaf action is almost everywhere free, the conditional measures are
Haar exactly when the full leaf group preserves the measure. This does not require
an increasing partition. -/
theorem hasNormalizedLeafConditionals_iff_smulInvariantMeasure [IsFiniteMeasure μ] :
    Measure.HasNormalizedLeafConditionals m η ↔ SMulInvariantMeasure V X μ := by
  have := A.isMulRightInvariant m
  constructor
  · intro h
    exact smulInvariantMeasure_of_leafAverage_eq η A m h.leafAverage_eq
  · intro h
    have := Measure.isInvInvariant_of_isMulRightInvariant m
    exact Measure.hasNormalizedLeafConditionals_of_leafAverage_eq m η
      (Measure.leafAverage_eq_of_invariant m η.measurable_label (η.ae_leafVolume_ne_zero m)
        (η.ae_leafVolume_ne_top m hfree))

/-- **Leaf entropy bound and equality.** Suppose that the leaf action is almost everywhere
free and the subordinate partition is increasing. The entropy of the translated
partition given the current one is at most the logarithm of the expanding
Haar modulus. Equality holds precisely for Haar conditional probabilities,
or equivalently for probabilities invariant under the leaf group. -/
theorem leaf_entropy_bound_and_equality [IsProbabilityMeasure μ] [Nonempty Y]
    (hinc : η.Increasing A.T) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label ≤
      ENNReal.ofReal (Real.log A.haarChar.toReal) ∧
    (conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      ENNReal.ofReal (Real.log A.haarChar.toReal) ↔ Measure.HasNormalizedLeafConditionals m η) ∧
    (conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      ENNReal.ofReal (Real.log A.haarChar.toReal) ↔ SMulInvariantMeasure V X μ) := by
  obtain ⟨_, hx⟩ := hfree.exists
  have : T2Space V := T2Space.of_injective_continuous hx (continuous_id.smul continuous_const)
  obtain ⟨hle, he⟩ :=
    conditionalLabelEntropy_le_log_haarChar_and_eq_iff_sameFineLaw A m η hfree hinc
  have hfull : SameFineLaw A m η ↔ Measure.HasNormalizedLeafConditionals m η := by
    have := A.isMulRightInvariant m
    exact ⟨fun h ↦ Measure.hasNormalizedLeafConditionals_of_leafAverage_eq m η
      (leafAverage_eq_of_sameFineLaw A m η hfree hinc h), fun h ↦ h.sameFineLaw A⟩
  exact ⟨hle, he.trans hfull, (he.trans hfull).trans
    (hasNormalizedLeafConditionals_iff_smulInvariantMeasure A m η hfree)⟩

end TauCeti
