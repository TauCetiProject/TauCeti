/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
public import TauCeti.InformationTheory.ConditionalLabelEntropy.Comparison

/-!
# The contracting leaf entropy bound

For a partition that satisfies `SubordinatePartition.Increasing`,
`conditionalLabelEntropy_le_log_haarChar_and_eq_iff_sameFineLaw` bounds the conditional entropy.
The equality criterion `SameFineLaw` compares the distributions of the
finer label under the conditional measure and the normalized leaf measure.

The normalized Haar masses of the finer atoms have a prescribed mean
information. The logarithm inequality bounds the conditional entropy.
Equality determines the conditional distribution of the finer label.
-/

public section

open MeasureTheory Set MulAction
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [MeasurableSpace V] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} (A : ExpandingAction μ V) (m : Measure V) (η : SubordinatePartition G μ V Y)

/-- Conditional probabilities and normalized leaf laws for `m` have the same
fine label distribution on almost every coarse atom. The application uses Haar measure. -/
def SameFineLaw [IsFiniteMeasure μ] : Prop :=
  ∀ᵐ x ∂μ, (conditionalMeasure μ η.label x).map (η.label ∘ A.T) =
    (normalizedLeaf m η.label x).map (η.label ∘ A.T)

theorem sameFineLaw_iff [IsFiniteMeasure μ] :
    SameFineLaw A m η ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ η.label x).map (η.label ∘ A.T) =
        (normalizedLeaf m η.label x).map (η.label ∘ A.T) := Iff.rfl

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
  [BorelSpace V] [ContinuousSMul V X] [m.IsHaarMeasure]

/-- Suppose the leaf action is almost everywhere free and the partition is increasing.
The conditional entropy is bounded by the logarithm of the Haar modulus.
Equality holds if and only if `SameFineLaw A m η` holds. The conditional measure and
the normalized Haar leaf measure then give the same distribution of the finer label
`η.label ∘ A.T` on almost every atom. -/
theorem conditionalLabelEntropy_le_log_haarChar_and_eq_iff_sameFineLaw
    [IsProbabilityMeasure μ] [Nonempty Y]
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x)) (hinc : η.Increasing A.T) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label ≤
      ENNReal.ofReal (Real.log A.haarChar.toReal) ∧
    (conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      ENNReal.ofReal (Real.log A.haarChar.toReal) ↔ SameFineLaw A m η) := by
  have := A.isMulRightInvariant m
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  apply conditionalLabelEntropy_le_log_and_eq_iff A.preserving ha hb
    (η.ae_isProbabilityMeasure_normalizedLeaf m hfree) _
    (measurable_normalizedLeaf_preimage_singleton m ha hb) (measurable_leafVolume m ha).aemeasurable
    (η.ae_leafVolume_ne_zero m) (η.ae_leafVolume_ne_top m hfree)
    A.haarChar_ne_top
  · filter_upwards [SubordinatePartition.increasing_iff.mp hinc] with x hx
      using A.normalizedLeaf_preimage_comp_singleton m ha hx
  filter_upwards [η.ae_atom_subset_orbit, ae_ae_conditionalMeasure_eq ha μ] with x ho hmem
  filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)

end TauCeti
