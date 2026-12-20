/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
public import TauCeti.Dynamics.Ergodic.Action.SubordinatePartition
public import TauCeti.Dynamics.Ergodic.Action.LeafMeasure
public import TauCeti.InformationTheory.ConditionalLabelEntropy.Comparison

/-!
# The contracting leaf entropy bound

A partition is increasing when the label after transformation refines
the original label almost everywhere.

The normalized Haar masses of the finer atoms have a prescribed mean
information. The logarithm inequality bounds the conditional entropy.
Equality determines the conditional distribution of the finer label.
-/

public section

open MeasureTheory Set MulAction
open scoped ENNReal

namespace TauCeti

namespace SubordinatePartition

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  {mX : MeasurableSpace X} [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} {V : Subgroup G}

/-- After applying `T`, the label refines the original partition almost everywhere. -/
def Increasing (η : SubordinatePartition G μ V Y) (T : X → X) : Prop :=
  ∀ᵐ x ∂μ, (η.label ∘ T) ⁻¹' {η.label (T x)} ⊆ η.label ⁻¹' {η.label x}

/-- The atom of the translated label lies in the original atom almost everywhere. -/
theorem increasing_iff {η : SubordinatePartition G μ V Y} {T : X → X} :
    η.Increasing T ↔ ∀ᵐ x ∂μ, (η.label ∘ T) ⁻¹' {η.label (T x)} ⊆ η.label ⁻¹' {η.label x} :=
  Iff.rfl

end SubordinatePartition

variable {X G Y : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [IsTopologicalGroup V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition G μ V Y)

/-- Conditional probabilities and conditional Haar probabilities have the
same fine label distribution on almost every coarse atom. -/
@[expose] def SameFineLaw : Prop :=
  ∀ᵐ x ∂μ, (conditionalMeasure μ η.label x).map (η.label ∘ A.T) =
    (normalizedLeaf m η.label x).map (η.label ∘ A.T)

/-- The conditional entropy is bounded by the logarithm of the Haar modulus.
Equality holds precisely when the labels have the same conditional laws. -/
theorem entropy_bound_and_equality_fine [Nonempty Y]
    [∀ x : X, DiscreteTopology (stabilizer V x)]
    (hinc : η.Increasing A.T) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label ≤ ENNReal.ofReal (Real.log A.factor.toReal) ∧
    (conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      ENNReal.ofReal (Real.log A.factor.toReal) ↔ SameFineLaw A m η) := by
  have := A.right_invariant m
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  apply conditionalLabelEntropy_le_log_and_eq_iff A.preserving ha hb
    (η.ae_isProbabilityMeasure_normalizedLeaf m A.ae_free) _
    (measurable_normalizedLeaf_preimage_singleton m ha hb) (measurable_leafVolume m ha).aemeasurable
    (η.ae_leafVolume_ne_zero m) (η.ae_leafVolume_ne_top m A.ae_free)
    A.factor_ne_top
  · filter_upwards [SubordinatePartition.increasing_iff.mp hinc] with x hx
      using A.normalizedLeaf_comp_atom m ha hx
  filter_upwards [η.ae_atom_subset_orbit, ae_ae_conditionalMeasure_eq ha μ] with x ho hmem
  filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)

end TauCeti
