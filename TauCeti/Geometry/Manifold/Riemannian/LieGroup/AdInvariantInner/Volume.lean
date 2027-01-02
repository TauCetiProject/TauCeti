/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdInvariantInner.Metric
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.InvariantVolume.Basic

/-!
# The volume of a compact Lie group for an invariant inner product

An `Ad`-invariant inner product `B` on the Lie algebra of a Lie group `G` determines the
bi-invariant Riemannian metric `TauCeti.AdInvariantInner.metric`. Its total Riemannian volume is
`TauCeti.AdInvariantInner.volume B`, a real number. On a compact group, connected or not, it is
positive, and the Riemannian measure is `B.volume` times the normalized Haar measure
`TauCeti.haarProb G`. On a group of dimension zero the volume is the number of elements.

The Riemannian measure itself is `TauCeti.Lie.invariantVolume` of the form of `B`.

## Main definitions

* `TauCeti.AdInvariantInner.volume`: the total Riemannian volume for the metric of `B`.

## Main results

* `TauCeti.AdInvariantInner.volume_eq_riemannianVolume`: the volume is the mass of the Riemannian
  measure of `TauCeti.AdInvariantInner.metric`.
* `TauCeti.AdInvariantInner.riemannianVolume_eq_smul_haarProb`: on a compact group, the Riemannian
  measure is the total volume times the normalized Haar measure.
* `TauCeti.AdInvariantInner.volume_pos`: the volume of a compact group is positive.
* `TauCeti.AdInvariantInner.volume_eq_card_of_subsingleton`: in dimension zero the volume is the
  number of elements.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 2 and 3.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G]

section Lindelof

variable [LindelofSpace G] (B : AdInvariantInner I G)

/-- The **total Riemannian volume** of a Lie group for the bi-invariant metric of an
`Ad`-invariant inner product, as a real number. It is `0` if the Riemannian measure is infinite,
which does not happen on a compact group. -/
def volume : ℝ :=
  (Lie.invariantVolume B.form B.symm B.pos).real univ

/-- The total volume is the mass of the invariant volume of the form of `B`. -/
theorem volume_def : B.volume = (Lie.invariantVolume B.form B.symm B.pos).real univ :=
  (rfl)

/-- The total volume is the mass of the Riemannian measure of the bi-invariant metric of `B`. -/
theorem volume_eq_riemannianVolume :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle B.metric.toContinuousRiemannianMetric
    B.volume = (riemannianVolume I G).real univ := by
  rw [Lie.riemannianVolume_leftInvariantMetric, volume_def]

/-- **In dimension zero the volume is the number of elements**, for instance on a finite group. -/
theorem volume_eq_card_of_subsingleton [Subsingleton E] : B.volume = Nat.card G := by
  rw [volume_def, Lie.invariantVolume_eq_count_of_subsingleton, Measure.count_real_univ]

end Lindelof

section Compact

variable [CompactSpace G] (B : AdInvariantInner I G)

/-- The total Riemannian volume of a compact Lie group is positive. -/
theorem volume_pos : 0 < B.volume := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [volume_def]
  exact measureReal_univ_pos

/-- **The Riemannian measure of a compact Lie group**, for the bi-invariant metric of an
`Ad`-invariant inner product, is the total volume times the normalized Haar measure. The group need
not be connected. -/
theorem riemannianVolume_eq_smul_haarProb [IsTopologicalGroup G] :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle B.metric.toContinuousRiemannianMetric
    riemannianVolume I G = ENNReal.ofReal B.volume • haarProb G := by
  rw [Lie.riemannianVolume_leftInvariantMetric, volume_def, ofReal_measureReal]
  exact Lie.invariantVolume_eq_smul_haarProb B.form B.symm B.pos

end Compact

end TauCeti.AdInvariantInner
