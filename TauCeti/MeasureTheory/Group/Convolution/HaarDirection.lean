/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Convolution.Inv
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Haar directions

Let `G` be a measurable commutative additive group. The *difference law* of a measure `ν` on `G` is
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
`H ⊔ K` is the convolution of the images of those of `H` and `K`. So for finite subgroups the
uniform measures satisfy `ν_H ∗ ν_K = ν_{H ⊔ K}`.

## Main definitions

* `MeasureTheory.Measure.IsHaarDirection`: the measure `ν` satisfies `ν ∗ ν.neg = ν`.

## Main results

* `MeasureTheory.Measure.IsHaarDirection.neg_eq`, `MeasureTheory.Measure.IsHaarDirection.conv_self`:
  a Haar direction is invariant under negation and idempotent under convolution.
* `MeasureTheory.Measure.IsHaarDirection.conv`,
  `MeasureTheory.Measure.IsHaarDirection.conv_neg_eq`: the convolution of two Haar directions is a
  Haar direction, and is also the difference law `ν' ∗ ν.neg` of the pair.
* `MeasureTheory.Measure.IsHaarDirection.map`: the image of a Haar direction under a measurable
  homomorphism is a Haar direction.
* `MeasureTheory.Measure.isHaarDirection_of_isAddRightInvariant`: an invariant probability measure
  is a Haar direction.
* `MeasureTheory.Measure.isHaarDirection_map_subtype`: the image in `G` of an invariant probability
  measure of a subgroup is a Haar direction; `MeasureTheory.Measure.isHaarDirection_uniformOn`: so
  is the uniform measure on a finite subgroup.
* `MeasureTheory.Measure.map_subtype_conv_map_subtype`,
  `MeasureTheory.Measure.uniformOn_conv_uniformOn`: the convolution of the images of the invariant
  probability measures of two subgroups `H` and `K` is the image of that of `H ⊔ K`; for finite
  subgroups, `ν_H ∗ ν_K = ν_{H ⊔ K}`.

## References

* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, §3.3,
  where the box norms along finite subgroups are computed through the difference multisets of
  the directions.
-/

public section

open ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {G : Type*} [AddCommGroup G]

/-- The sum map `H × K → H ⊔ K` of two subgroups. -/
private def addSup (H K : AddSubgroup G) : H × K →+ (H ⊔ K : AddSubgroup G) :=
  (H.subtype.coprod K.subtype).codRestrict _ fun p ↦
    AddSubgroup.add_mem_sup p.1.property p.2.property

private theorem coe_addSup (H K : AddSubgroup G) (p : H × K) :
    (addSup H K p : G) = p.1 + p.2 :=
  (rfl)

private theorem addSup_surjective (H K : AddSubgroup G) : Function.Surjective (addSup H K) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
  exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩

variable [MeasurableSpace G]

/-- A measure `ν` on a commutative additive group is a **Haar direction** if it is equal to its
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

variable {ν ν' : Measure G} [SFinite ν] [SFinite ν']

/-- A Haar direction is invariant under negation. -/
theorem neg_eq (h : ν.IsHaarDirection) : ν.neg = ν := by
  conv_lhs => rw [← h.conv_neg, neg_conv, Measure.neg_neg, h.conv_neg]

/-- A Haar direction is idempotent under convolution. -/
theorem conv_self (h : ν.IsHaarDirection) : ν ∗ ν = ν := by
  calc ν ∗ ν = ν ∗ ν.neg := by rw [h.neg_eq]
    _ = ν := h.conv_neg

/-- The difference law `ν' ∗ ν.neg` of two Haar directions is their convolution. -/
theorem conv_neg_eq (h : ν.IsHaarDirection) : ν' ∗ ν.neg = ν ∗ ν' := by
  rw [h.neg_eq, conv_comm]

/-- The convolution of two Haar directions is a Haar direction. -/
theorem conv (h : ν.IsHaarDirection) (h' : ν'.IsHaarDirection) : (ν ∗ ν').IsHaarDirection := by
  rw [isHaarDirection_iff, neg_conv, h.neg_eq, h'.neg_eq, conv_assoc, ← conv_assoc ν' ν' ν,
    h'.conv_self, conv_comm ν' ν, ← conv_assoc, h.conv_self]

/-- The image of a Haar direction under a measurable additive homomorphism is a Haar direction. -/
theorem map {H : Type*} [AddCommGroup H] [MeasurableSpace H] [MeasurableAdd₂ H] [MeasurableNeg H]
    (h : ν.IsHaarDirection) (φ : G →+ H) (hφ : Measurable φ) : (ν.map φ).IsHaarDirection := by
  have hneg : (ν.map φ).neg = ν.neg.map φ := by
    rw [Measure.neg, Measure.neg, map_map measurable_neg hφ, map_map hφ measurable_neg]
    congr 1
    ext x
    simp
  rw [isHaarDirection_iff, hneg, ← map_conv_addMonoidHom φ hφ, h.conv_neg]

end IsHaarDirection

omit [MeasurableNeg G] in
/-- An invariant probability measure is a Haar direction. Right invariance is assumed; by
uniqueness of invariant probability measures it follows from left invariance (an instance). -/
theorem isHaarDirection_of_isAddRightInvariant (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsAddRightInvariant] : μ.IsHaarDirection :=
  conv_eq_left_of_isAddRightInvariant μ μ.neg

/-- The image in `G` of an invariant probability measure of a subgroup `H` is a Haar direction.
For a closed subgroup of a compact group this is its Haar probability measure, pushed into `G`. -/
theorem isHaarDirection_map_subtype (H : AddSubgroup G) (m : Measure H) [IsProbabilityMeasure m]
    [m.IsAddRightInvariant] : (m.map ((↑) : H → G)).IsHaarDirection :=
  (isHaarDirection_of_isAddRightInvariant m).map H.subtype measurable_subtypeVal

/-- The uniform measure on a finite subgroup is a Haar direction. -/
theorem isHaarDirection_uniformOn [MeasurableSingletonClass G] (H : AddSubgroup G) [Finite H] :
    (uniformOn (H : Set G)).IsHaarDirection := by
  rw [← SetLike.map_subtypeVal_uniformOn_univ H]
  exact isHaarDirection_map_subtype H _

omit [MeasurableNeg G] in
private theorem measurable_addSup (H K : AddSubgroup G) : Measurable (addSup H K) := by
  refine Measurable.subtype_mk (f := fun p : H × K ↦ (p.1 + p.2 : G)) ?_
  fun_prop

/-- **Convolution of subgroups.** For subgroups `H` and `K` with invariant probability measures
`m_H` and `m_K`, the convolution of their images in `G` is the image of the invariant probability
measure `m` of `H ⊔ K`: the sum of independent samples of `m_H` and `m_K` is a sample of `m`. -/
theorem map_subtype_conv_map_subtype (H K : AddSubgroup G) (mH : Measure H) (mK : Measure K)
    (m : Measure (H ⊔ K : AddSubgroup G)) [IsProbabilityMeasure mH] [IsProbabilityMeasure mK]
    [IsProbabilityMeasure m] [mH.IsAddLeftInvariant] [mK.IsAddLeftInvariant]
    [m.IsAddLeftInvariant] :
    mH.map ((↑) : H → G) ∗ mK.map ((↑) : K → G) = m.map ((↑) : (H ⊔ K : AddSubgroup G) → G) := by
  -- The sum map `H × K → H ⊔ K` is a surjective homomorphism, so it carries the invariant
  -- probability measure `mH.prod mK` to `m`.
  have hmap := ((addSup H K).measurePreserving_of_isProbabilityMeasure (μ := mH.prod mK) (ν := m)
    (measurable_addSup H K) (addSup_surjective H K)).map_eq
  rw [Measure.conv, map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    map_map (by fun_prop) (by fun_prop), ← hmap, map_map measurable_subtypeVal
    (measurable_addSup H K)]
  simp [Function.comp_def, coe_addSup]

/-- **Convolution of uniform measures on finite subgroups.** For finite subgroups `H` and `K`, the
convolution of the uniform measures on `H` and on `K` is the uniform measure on `H ⊔ K`. -/
theorem uniformOn_conv_uniformOn [MeasurableSingletonClass G] (H K : AddSubgroup G) [Finite H]
    [Finite K] :
    uniformOn (H : Set G) ∗ uniformOn (K : Set G) =
      uniformOn ((H ⊔ K : AddSubgroup G) : Set G) := by
  have : Finite (H ⊔ K : AddSubgroup G) := .of_surjective _ (addSup_surjective H K)
  rw [← SetLike.map_subtypeVal_uniformOn_univ H, ← SetLike.map_subtypeVal_uniformOn_univ K,
    ← SetLike.map_subtypeVal_uniformOn_univ (H ⊔ K)]
  exact map_subtype_conv_map_subtype H K _ _ _

end MeasureTheory.Measure
