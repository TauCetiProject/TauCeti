/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar

/-!
# The invariant volume of a Lie group

An inner product `b` on the Lie algebra `T₁G` of a Lie group `G` extends to a left-invariant
Riemannian metric. Its Riemannian volume `TauCeti.Lie.invariantVolume b` is a left Haar measure,
and it is also right invariant if `b` is invariant under the adjoint action. A compact Lie group
has such an inner product, and there the volume divided by its total mass is the normalized Haar
measure `TauCeti.haarProb G`, for every `b`.

## Main definitions

* `TauCeti.Lie.invariantVolume`: the Riemannian volume of the left-invariant metric of an inner
  product on the Lie algebra.

## Main results

* `TauCeti.Lie.riemannianVolume_leftInvariantMetric`: the Riemannian volume of the left-invariant
  metric in every regularity class is the invariant volume.
* `TauCeti.Lie.invariantVolume_eq_count_of_subsingleton`: in dimension zero the invariant volume is
  the counting measure.
* `TauCeti.Lie.isHaarMeasure_invariantVolume`: the invariant volume is a left Haar measure.
* `TauCeti.Lie.isMulRightInvariant_invariantVolume`: it is right invariant if the inner product is
  invariant under the adjoint action.
* `TauCeti.Lie.invariantVolume_eq_smul_haarProb`,
  `TauCeti.Lie.inv_invariantVolume_univ_smul_eq_haarProb`: on a compact Lie group, the invariant
  volume is its total mass times the normalized Haar measure.
* `TauCeti.Lie.exists_isMulRightInvariant_invariantVolume`: a compact Lie group has a bi-invariant
  volume that comes from an adjoint-invariant inner product.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 2 and 3.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, §5, and Chapter IV, §1.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [MeasurableSpace G] [BorelSpace G]

section Lindelof

variable [LieGroup I 1 G] [LindelofSpace G]
  (b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
  (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)

/-- The **invariant volume** of a Lie group for an inner product `b` on its Lie algebra: the
Riemannian volume of the left-invariant metric that `b` determines. -/
def invariantVolume : Measure G :=
  let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
  letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  riemannianVolume I G

/-- The invariant volume is the Riemannian volume for the Riemannian bundle structure of the
left-invariant metric. -/
theorem invariantVolume_def :
    invariantVolume b hsymm hpos =
      let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
      letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      riemannianVolume I G := (rfl)

/-- The left-invariant metric of `b` has the same Riemannian volume, the invariant volume of `b`,
in every regularity class `C^m` in which the metric is considered. -/
theorem riemannianVolume_leftInvariantMetric {m n : ℕ∞ω} [LieGroup I n G] (hmn : m + 1 ≤ n) :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
      ⟨(leftInvariantMetric hmn b hsymm hpos).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle
        (leftInvariantMetric hmn b hsymm hpos).toContinuousRiemannianMetric
    riemannianVolume I G = invariantVolume b hsymm hpos := by
  let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have h : (leftInvariantMetric hmn b hsymm hpos).toRiemannianMetric = g.toRiemannianMetric :=
    RiemannianMetric.ext fun x v w ↦ (leftInvariantMetric_inner hmn b hsymm hpos x v w).trans
      (leftInvariantMetric_inner _ b hsymm hpos x v w).symm
  exact (riemannianVolume_eq_of_riemannianBundle_eq (I := I) (M := G) _
    (congrArg RiemannianBundle.mk h) _).trans (invariantVolume_def b hsymm hpos).symm

/-- On a Lie group of dimension zero, the invariant volume is the counting measure. -/
theorem invariantVolume_eq_count_of_subsingleton [Subsingleton E] :
    invariantVolume b hsymm hpos = Measure.count := by
  let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact (invariantVolume_def b hsymm hpos).trans riemannianVolume_eq_count_of_subsingleton

/-- The invariant volume is a left Haar measure. -/
instance isHaarMeasure_invariantVolume : (invariantVolume b hsymm hpos).IsHaarMeasure := by
  let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left
    (leftInvariantMetric_inner_mfderiv_mul_left _ b hsymm hpos)

/-- The invariant volume of an inner product that is invariant under the adjoint action is right
invariant, hence bi-invariant. -/
theorem isMulRightInvariant_invariantVolume
    (had : ∀ (g : G) (v w : GroupLieAlgebra I G),
      b (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = b v w) :
    (invariantVolume b hsymm hpos).IsMulRightInvariant := by
  let g := leftInvariantMetric (I := I) (G := G) (m := 0) (n := 1) (by simp) b hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact isMulRightInvariant_riemannianVolume_of_inner_mfderiv_mul_right
    (leftInvariantMetric_inner_mfderiv_mul_right _ b hsymm hpos had)

end Lindelof

section Compact

variable [LieGroup I 1 G] [CompactSpace G] [IsTopologicalGroup G]
  (b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
  (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)

/-- On a compact Lie group, the invariant volume is its total mass times the normalized Haar
measure. -/
theorem invariantVolume_eq_smul_haarProb :
    invariantVolume b hsymm hpos = invariantVolume b hsymm hpos univ • haarProb G :=
  eq_measure_univ_smul_haarProb _

/-- On a compact Lie group, the invariant volume divided by its total mass is the normalized Haar
measure. -/
theorem inv_invariantVolume_univ_smul_eq_haarProb :
    (invariantVolume b hsymm hpos univ)⁻¹ • invariantVolume b hsymm hpos = haarProb G :=
  inv_measure_univ_smul_eq_haarProb _

/-- On a compact Lie group, the integral for the invariant volume is the total volume times the
integral for the normalized Haar measure. -/
theorem integral_invariantVolume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : G → F) :
    ∫ x, f x ∂invariantVolume b hsymm hpos =
      (invariantVolume b hsymm hpos).real univ • ∫ x, f x ∂haarProb G := by
  conv_lhs => rw [invariantVolume_eq_smul_haarProb, integral_smul_measure]
  rw [measureReal_def]

end Compact

variable (I G) in
/-- **The bi-invariant volume of a compact Lie group.** A compact Lie group has an inner product on
its Lie algebra that is invariant under the adjoint action, and the invariant volume of such an
inner product is right invariant as well. -/
theorem exists_isMulRightInvariant_invariantVolume [LieGroup I ∞ G] [CompactSpace G] :
    ∃ (b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
      (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v),
      (∀ (g : G) (v w : GroupLieAlgebra I G),
        b (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = b v w) ∧
      (invariantVolume b hsymm hpos).IsMulRightInvariant := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨b, hsymm, hpos, had⟩ :=
    exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  exact ⟨b, hsymm, hpos, had, isMulRightInvariant_invariantVolume b hsymm hpos had⟩

end TauCeti.Lie
