/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.UniformOn
import TauCeti.Algebra.Group.Subgroup.MulSup
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Convolution.Inv
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Haar directions

Let `G` be a measurable additive group. The *difference law* of a measure `ν` on `G` is
`ν ∗ ν.neg`: for a probability measure `ν` it is the law of `h' - h` for independent samples `h`,
`h'` of `ν`. A *Haar direction* is a measure equal to its own difference law.

Haar directions are the measures along which directional box norms can be computed from single
cubes `x + ω · h` instead of from pairs of points: averaging over pairs of points of `ν` is the same
as averaging over the differences, whose law is again `ν`. The main examples are

* an invariant probability measure `μ` of `G` itself, such as the uniform measure of a finite group
  or the Haar probability measure of a compact group;
* the image in `G` of an invariant probability measure of a subgroup, such as the uniform measure
  on a finite subgroup, or the Haar probability measure of a closed subgroup of a compact group.

Sums of subgroups correspond to convolutions: the image of the invariant probability measure of
`H ⊔ K` is the convolution of the images of those of `H` and `K` when `G` is commutative. So for
subgroups of a commutative group the uniform measures satisfy `ν_H ∗ ν_K = ν_{H ⊔ K}`. As the
uniform measure on an infinite set is zero, this has content only for finite subgroups.

## Main definitions

* `MeasureTheory.Measure.IsHaarDirection`: the measure `ν` satisfies `ν ∗ ν.neg = ν`.

## Main results

* `MeasureTheory.Measure.IsHaarDirection.neg_eq`, `MeasureTheory.Measure.IsHaarDirection.conv_self`:
  a Haar direction is invariant under negation and idempotent under convolution.
* `MeasureTheory.Measure.IsHaarDirection.conv`: in a commutative group, the convolution of two
  Haar directions is a Haar direction.
* `MeasureTheory.Measure.IsHaarDirection.conv_neg_eq_conv`: in a commutative group, if `ν` is a
  Haar direction, then `ν' ∗ ν.neg = ν ∗ ν'` for every s-finite measure `ν'`.
* `MeasureTheory.Measure.IsHaarDirection.map`: the image of a Haar direction under a measurable
  homomorphism is a Haar direction.
* `MeasureTheory.Measure.isHaarDirection_of_isAddRightInvariant`: an invariant probability measure
  is a Haar direction.
* `MeasureTheory.Measure.isHaarDirection_map_subtypeVal`: the image in `G` of an invariant
  probability measure of a subgroup is a Haar direction;
  `MeasureTheory.Measure.isHaarDirection_uniformOn`: so is the uniform measure on a subgroup.
* `MeasureTheory.Measure.map_subtypeVal_conv_map_subtypeVal`,
  `MeasureTheory.Measure.uniformOn_conv_uniformOn`: in a commutative group, the convolution of the
  images of the invariant probability measures of two subgroups `H` and `K` is the image of that
  of `H ⊔ K`; for the uniform measures, `ν_H ∗ ν_K = ν_{H ⊔ K}`.

## References

* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, §3.3,
  where the box norms along finite subgroups are computed through the difference multisets of
  the directions.
-/

public section

open ProbabilityTheory Set

namespace MeasureTheory.Measure

section AddGroup

variable {G : Type*} [AddGroup G] [MeasurableSpace G]

/-- A measure `ν` on an additive group is a **Haar direction** if it is equal to its
difference law `ν ∗ ν.neg`, the law of `h' - h` for independent samples `h`, `h'` of `ν`. -/
def IsHaarDirection (ν : Measure G) : Prop :=
  ν ∗ ν.neg = ν

/-- The defining property of a Haar direction. -/
theorem isHaarDirection_iff {ν : Measure G} : ν.IsHaarDirection ↔ ν ∗ ν.neg = ν :=
  Iff.rfl

/-- The difference law of a Haar direction is itself. -/
theorem IsHaarDirection.conv_neg {ν : Measure G} (h : ν.IsHaarDirection) : ν ∗ ν.neg = ν :=
  h

variable [MeasurableAdd₂ G] [MeasurableNeg G]

namespace IsHaarDirection

variable {ν : Measure G} [SFinite ν]

/-- A Haar direction is invariant under negation. -/
theorem neg_eq (h : ν.IsHaarDirection) : ν.neg = ν := by
  conv_lhs => rw [← h.conv_neg, neg_conv, Measure.neg_neg, h.conv_neg]

/-- A Haar direction is idempotent under convolution. -/
theorem conv_self (h : ν.IsHaarDirection) : ν ∗ ν = ν := by
  calc ν ∗ ν = ν ∗ ν.neg := by rw [h.neg_eq]
    _ = ν := h.conv_neg

/-- The image of a Haar direction under a measurable additive homomorphism is a Haar direction. -/
theorem map {H : Type*} [AddGroup H] [MeasurableSpace H] [MeasurableAdd₂ H] [MeasurableNeg H]
    (h : ν.IsHaarDirection) (φ : G →+ H) (hφ : Measurable φ) : (ν.map φ).IsHaarDirection := by
  have : ν.IsNegInvariant := ⟨h.neg_eq⟩
  have := isNegInvariant_map ν (f := φ) hφ.aemeasurable
  rw [isHaarDirection_iff, neg_eq_self, ← map_conv_addMonoidHom φ hφ, h.conv_self]

end IsHaarDirection

omit [MeasurableNeg G] in
/-- A right-invariant probability measure is a Haar direction. -/
theorem isHaarDirection_of_isAddRightInvariant (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsAddRightInvariant] : μ.IsHaarDirection :=
  conv_eq_left_of_isAddRightInvariant μ μ.neg

/-- The image in `G` of an invariant probability measure of a subgroup `H` is a Haar direction.
For a closed subgroup of a compact group this is its Haar probability measure, pushed into `G`. -/
theorem isHaarDirection_map_subtypeVal (H : AddSubgroup G) (m : Measure H) [IsProbabilityMeasure m]
    [m.IsAddRightInvariant] : (m.map ((↑) : H → G)).IsHaarDirection :=
  (isHaarDirection_of_isAddRightInvariant m).map H.subtype measurable_subtypeVal

/-- The uniform measure on a subgroup is a Haar direction. For an infinite subgroup this is the
zero measure. -/
theorem isHaarDirection_uniformOn [MeasurableSingletonClass G] (H : AddSubgroup G) :
    (uniformOn (H : Set G)).IsHaarDirection := by
  rcases finite_or_infinite H with _ | hH
  swap
  · rw [isHaarDirection_iff, uniformOn_eq_zero.2 (.inl (infinite_coe_iff.1 hH)), zero_conv]
  rw [← SetLike.map_subtypeVal_uniformOn_univ H]
  exact isHaarDirection_map_subtypeVal H _

end AddGroup

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

namespace IsHaarDirection

variable {ν ν' : Measure G} [SFinite ν] [SFinite ν']

/-- If `ν` is a Haar direction, then `ν' ∗ ν.neg = ν ∗ ν'` for every s-finite measure `ν'`. -/
theorem conv_neg_eq_conv (h : ν.IsHaarDirection) : ν' ∗ ν.neg = ν ∗ ν' := by
  rw [h.neg_eq, conv_comm]

/-- The convolution of two Haar directions is a Haar direction. -/
theorem conv (h : ν.IsHaarDirection) (h' : ν'.IsHaarDirection) : (ν ∗ ν').IsHaarDirection := by
  rw [isHaarDirection_iff, neg_conv, h.neg_eq, h'.neg_eq, conv_assoc, ← conv_assoc ν' ν' ν,
    h'.conv_self, conv_comm ν' ν, ← conv_assoc, h.conv_self]

end IsHaarDirection

/-- **Convolution of subgroups.** For subgroups `H` and `K` with invariant probability measures
`m_H` and `m_K`, the convolution of their images in `G` is the image of the invariant probability
measure `m` of `H ⊔ K`: the sum of independent samples of `m_H` and `m_K` is a sample of `m`. -/
theorem map_subtypeVal_conv_map_subtypeVal (H K : AddSubgroup G) (mH : Measure H) (mK : Measure K)
    (m : Measure (H ⊔ K : AddSubgroup G)) [IsProbabilityMeasure mH] [IsProbabilityMeasure mK]
    [IsProbabilityMeasure m] [mH.IsAddLeftInvariant] [mK.IsAddLeftInvariant]
    [m.IsAddLeftInvariant] :
    mH.map ((↑) : H → G) ∗ mK.map ((↑) : K → G) = m.map ((↑) : (H ⊔ K : AddSubgroup G) → G) := by
  -- The sum map `H × K → H ⊔ K` is a surjective homomorphism, so it carries the invariant
  -- probability measure `mH.prod mK` to `m`.
  have hmap := ((H.addSup K).measurePreserving_of_isProbabilityMeasure (μ := mH.prod mK) (ν := m)
    (H.measurable_addSup K) (H.addSup_surjective K)).map_eq
  rw [Measure.conv, map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    map_map (by fun_prop) (by fun_prop), ← hmap, map_map measurable_subtypeVal
    (H.measurable_addSup K)]
  simp [Function.comp_def]

/-- **Convolution of uniform measures on subgroups.** The convolution of the uniform measures on
the subgroups `H` and `K` is the uniform measure on `H ⊔ K`. If `H` or `K` is infinite, both sides
are the zero measure. -/
theorem uniformOn_conv_uniformOn [MeasurableSingletonClass G] (H K : AddSubgroup G) :
    uniformOn (H : Set G) ∗ uniformOn (K : Set G) =
      uniformOn ((H ⊔ K : AddSubgroup G) : Set G) := by
  rcases finite_or_infinite H with _ | hH
  swap
  · have hH := infinite_coe_iff.1 hH
    rw [uniformOn_eq_zero.2 (.inl hH), zero_conv,
      uniformOn_eq_zero.2 (.inl (hH.mono (le_sup_left (a := H) (b := K))))]
  rcases finite_or_infinite K with _ | hK
  swap
  · have hK := infinite_coe_iff.1 hK
    rw [uniformOn_eq_zero.2 (.inl hK), conv_zero,
      uniformOn_eq_zero.2 (.inl (hK.mono (le_sup_right (a := H) (b := K))))]
  rw [← SetLike.map_subtypeVal_uniformOn_univ H, ← SetLike.map_subtypeVal_uniformOn_univ K,
    ← SetLike.map_subtypeVal_uniformOn_univ (H ⊔ K)]
  exact map_subtypeVal_conv_map_subtypeVal H K _ _ _

end AddCommGroup

end MeasureTheory.Measure
