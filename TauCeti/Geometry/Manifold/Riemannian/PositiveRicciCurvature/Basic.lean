/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sum
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

/-!
# Positive Ricci curvature

Let `g` be a smooth Riemannian metric on a manifold `M`. Its Ricci tensor
`Bundle.ContMDiffRiemannianMetric.ricciTensor` is the Ricci tensor of its Levi-Civita connection,
with the metric installed on the tangent fibres. We say that `g` has **positive Ricci curvature**,
`Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature`, when
`Ricₓ(v, v) > 0` for every point `x` and every nonzero tangent vector `v`. Equivalently, the
quadratic form of the Ricci tensor at every point is positive definite
(`Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff_posDef`).

The constant-rescaling law for the Ricci tensor makes positive Ricci curvature invariant under
positive constant rescaling: unlike scalar curvature, the Ricci tensor of a metric does not
change when the metric is multiplied by a positive constant. Pulling back a metric along a smooth
map whose differential is invertible preserves positive Ricci curvature, and in particular
pullback along a diffeomorphism preserves and reflects it. A local Riemannian isometry preserves
and reflects positivity of the Ricci tensor at each point, so positivity pulls back along a local
Riemannian isometry and, when the map is surjective, is equivalent to positivity of the target
metric. The restriction to an open submanifold has positive Ricci curvature when the original
metric does. On a disjoint union, the metric has positive Ricci curvature exactly when the
metrics on both summands do.

Which round spheres and circles have positive Ricci curvature is determined in
`TauCeti.Geometry.Manifold.Riemannian.PositiveRicciCurvature.Sphere`; the Ricci tensor of the round
sphere is computed in `TauCeti.ricciTensor_sphereRoundMetricOfRadius` in
`TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic`.

## Main definitions and results

* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature`: positivity of the Ricci tensor at
  every point.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff_posDef`: equivalently, the
  quadratic form of the Ricci tensor is positive definite at every point.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_rescale_const_iff`: positive
  constant rescaling preserves and reflects positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry`: a local
  Riemannian isometry preserves and reflects positivity of the Ricci tensor at each point.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.pullback_of_isLocalRiemannianIsometry`
  and `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff_of_isLocalRiemannianIsometry`:
  positivity pulls back along a local Riemannian isometry, and it is equivalent to positivity of
  the target metric for a surjective local Riemannian isometry.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_pullback_iff`: pullback along a
  diffeomorphism preserves and reflects positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.pullback_of_isInvertible`: pullback
  along a smooth map with invertible differential preserves positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.pullback`: pullback along a
  diffeomorphism preserves positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.restrictOpenTangentSpace`: the
  restriction of a metric of positive Ricci curvature to an open submanifold has positive Ricci
  curvature.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_sumTangentSpace_iff`: the disjoint
  union of two metrics has positive Ricci curvature exactly when both metrics do.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.exists_pos_mul_inner_le`: on a compact
  manifold, positive Ricci curvature has a uniform positive lower bound against the metric.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff_exists_pos_mul_inner_le`: on a
  compact manifold, positive Ricci curvature is equivalent to such a bound.
* `Bundle.ContMDiffRiemannianMetric.not_hasPositiveRicciCurvature_of_finrank_eq_one`: a metric on
  a nonempty one-dimensional manifold does not have positive Ricci curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- A smooth Riemannian metric has positive Ricci curvature if its Ricci tensor is positive on
every nonzero tangent vector at every point. -/
def HasPositiveRicciCurvature : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g.ricciTensor x v v

/-- A metric has positive Ricci curvature exactly when its Ricci tensor is positive on every
nonzero tangent vector. -/
theorem hasPositiveRicciCurvature_iff :
    g.HasPositiveRicciCurvature ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g.ricciTensor x v v :=
  Iff.rfl

/-- Positive Ricci curvature is equivalent to the family of Ricci quadratic forms being positive
definite at every point. -/
theorem hasPositiveRicciCurvature_iff_posDef :
    g.HasPositiveRicciCurvature ↔
      ∀ x : M, (LinearMap.BilinMap.toQuadraticMap (g.ricciTensor x)).PosDef := by
  simp only [hasPositiveRicciCurvature_iff, QuadraticMap.PosDef,
    LinearMap.BilinMap.toQuadraticMap_apply]

variable {g} in
/-- For a metric of positive Ricci curvature, its Ricci tensor is positive on every nonzero
tangent vector. -/
theorem HasPositiveRicciCurvature.ricciTensor_pos (h : g.HasPositiveRicciCurvature)
    (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < g.ricciTensor x v v :=
  h x v hv

variable {g} in
/-- For a metric of positive Ricci curvature, its Ricci tensor is nonnegative on every tangent
vector. -/
theorem HasPositiveRicciCurvature.ricciTensor_nonneg (h : g.HasPositiveRicciCurvature)
    (x : M) (v : TangentSpace I x) :
    0 ≤ g.ricciTensor x v v := by
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
    ((g.hasPositiveRicciCurvature_iff_posDef.mp h) x).nonneg v

/-- A metric on a zero-dimensional manifold has positive Ricci curvature vacuously: every tangent
vector is zero. -/
theorem hasPositiveRicciCurvature_of_finrank_eq_zero (h : Module.finrank ℝ E = 0) :
    g.HasPositiveRicciCurvature := by
  intro x v hv
  have hzero : Module.finrank ℝ (TangentSpace I x) = 0 := by
    rw [TauCeti.finrank_tangentSpace, h]
  exact (hv (finrank_zero_iff_forall_zero.mp hzero v)).elim

variable {g} in
/-- A metric on a nonempty one-dimensional manifold does not have positive Ricci curvature,
since its Ricci tensor vanishes in dimension at most one. -/
theorem not_hasPositiveRicciCurvature_of_finrank_eq_one [Nonempty M]
    (h : Module.finrank ℝ E = 1) : ¬ g.HasPositiveRicciCurvature := by
  intro hpos
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) := inferInstance
  have hzero : g.ricciTensor x = 0 := by
    rw [ricciTensor_def]
    exact CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one
      (CovariantDerivative.leviCivitaConnection I M) x (le_of_eq h)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ (TangentSpace I x) by
      rw [TauCeti.finrank_tangentSpace, h]
      norm_num)
  have hzero' : g.ricciTensor x v v = 0 := by
    rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
  exact (hpos x v hv).ne' hzero'

variable {g} in
/-- On a compact manifold, a metric of positive Ricci curvature has a uniform positive lower
bound against the metric quadratic form. -/
theorem HasPositiveRicciCurvature.exists_pos_mul_inner_le [CompactSpace M]
    (h : g.HasPositiveRicciCurvature) :
    ∃ k > 0, ∀ (x : M) (v : TangentSpace I x),
      k * g.inner x v v ≤ g.ricciTensor x v v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) := inferInstance
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨k, hk, hle⟩ :=
    CovariantDerivative.exists_pos_mul_norm_sq_le_ricciTensor_of_compactSpace
      (CovariantDerivative.leviCivitaConnection I M)
      (fun x v hv ↦ by simpa only [ricciTensor_def] using h x v hv)
  refine ⟨k, hk, fun x v ↦ ?_⟩
  have hle' := hle x v
  rw [← real_inner_self_eq_norm_sq v, inner_riemannianBundle g] at hle'
  simpa only [ricciTensor_def] using hle'

/-- On a compact manifold, positive Ricci curvature is equivalent to a uniform positive lower
bound against the metric quadratic form. -/
theorem hasPositiveRicciCurvature_iff_exists_pos_mul_inner_le [CompactSpace M] :
    g.HasPositiveRicciCurvature ↔
      ∃ k > 0, ∀ (x : M) (v : TangentSpace I x),
        k * g.inner x v v ≤ g.ricciTensor x v v := by
  constructor
  · exact HasPositiveRicciCurvature.exists_pos_mul_inner_le
  · rintro ⟨k, hk, hle⟩ x v hv
    have hinner : 0 < g.inner x v v := g.pos x v hv
    have hpos : 0 < k * g.inner x v v := mul_pos hk hinner
    exact hpos.trans_le (hle x v)

section Rescale

/-- Rescaling a metric by a positive constant preserves and reflects positive Ricci curvature:
a constant rescaling does not change the Levi-Civita connection or the Ricci tensor. -/
@[simp]
theorem hasPositiveRicciCurvature_rescale_const_iff {c : ℝ} (hc : 0 < c) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).HasPositiveRicciCurvature ↔
      g.HasPositiveRicciCurvature := by
  simp only [hasPositiveRicciCurvature_iff, ricciTensor_rescale_const]

variable {g} in
/-- Positive constant rescaling preserves positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.rescale_const (h : g.HasPositiveRicciCurvature) {c : ℝ}
    (hc : 0 < c) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).HasPositiveRicciCurvature :=
  (hasPositiveRicciCurvature_rescale_const_iff g hc).2 h

end Rescale

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A local Riemannian isometry preserves and reflects positivity of the Ricci tensor at each
point. -/
theorem ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {f : M → N}
    (hf : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
          letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g'.toRiemannianMetric⟩
          TauCeti.IsLocalRiemannianIsometry I J f) (x : M) :
    (∀ v : TangentSpace J (f x), v ≠ 0 → 0 < g'.ricciTensor (f x) v v) ↔
      (∀ u : TangentSpace I x, u ≠ 0 → 0 < g.ricciTensor x u u) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g'.toRiemannianMetric⟩
  constructor
  · intro h u hu
    have hmu : mfderiv I J f x u ≠ 0 :=
      (map_ne_zero_iff (mfderiv I J f x) (hf.isInvertible_mfderiv x).injective).2 hu
    have h1 := h _ hmu
    rw [ricciTensor_def] at h1 ⊢
    rwa [← hf.ricciTensor_mfderiv x u u]
  · intro h v hv
    obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x v
    have hu : u ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    have h1 := h u hu
    rw [ricciTensor_def] at h1 ⊢
    rwa [hf.ricciTensor_mfderiv x u u]

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {g' : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)}
  {f : M → N} in
/-- Positivity of the Ricci tensor pulls back along a local Riemannian isometry. -/
theorem HasPositiveRicciCurvature.pullback_of_isLocalRiemannianIsometry
    (h : g'.HasPositiveRicciCurvature)
    (hf : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
          letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g'.toRiemannianMetric⟩
          TauCeti.IsLocalRiemannianIsometry I J f) :
    g.HasPositiveRicciCurvature :=
  fun x ↦ (ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry g g' hf x).1 (h (f x))

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {g' : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)}
  {f : M → N} in
/-- A surjective local Riemannian isometry preserves and reflects positive Ricci curvature. -/
theorem hasPositiveRicciCurvature_iff_of_isLocalRiemannianIsometry
    (hf : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
          letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g'.toRiemannianMetric⟩
          TauCeti.IsLocalRiemannianIsometry I J f)
    (hsurj : Function.Surjective f) :
    g.HasPositiveRicciCurvature ↔ g'.HasPositiveRicciCurvature := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry g g' hf x).2 (h x)
  · exact fun h ↦ h.pullback_of_isLocalRiemannianIsometry hf

/-- The pullback of a metric along a diffeomorphism has positive Ricci curvature exactly when the
metric does. -/
@[simp]
theorem hasPositiveRicciCurvature_pullback_iff
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hf : ContMDiff I J (∞ + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) :
    (g.pullback Φ hf hinj).HasPositiveRicciCurvature ↔ g.HasPositiveRicciCurvature :=
  hasPositiveRicciCurvature_iff_of_isLocalRiemannianIsometry
    (g := g.pullback Φ hf hinj) (g' := g) (f := Φ)
    (g.isLocalRiemannianIsometry_pullback_of_isInvertible hf
      (fun x ↦ Φ.isInvertible_mfderiv (by simp)))
    Φ.surjective

variable {g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)} in
/-- Pulling a metric of positive Ricci curvature back along a smooth map whose differential is
invertible at every point gives a metric of positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.pullback_of_isInvertible (h : g.HasPositiveRicciCurvature)
    {f : M → N} (hf : ContMDiff I J (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible) :
    (g.pullback f hf fun x ↦ (hinv x).injective).HasPositiveRicciCurvature :=
  h.pullback_of_isLocalRiemannianIsometry
    (g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv)

variable {g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)} in
/-- Pulling a metric of positive Ricci curvature back along a diffeomorphism gives a metric of
positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.pullback (h : g.HasPositiveRicciCurvature)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    (g.pullback Φ (by simpa using Φ.contMDiff)
      (fun x ↦ (Φ.isInvertible_mfderiv (by simp)).injective)).HasPositiveRicciCurvature :=
  (hasPositiveRicciCurvature_pullback_iff g Φ (by simpa using Φ.contMDiff)
    (fun x ↦ (Φ.isInvertible_mfderiv (by simp)).injective)).2 h

end Pullback

section Restrict

variable {g} in
/-- The restriction of a metric of positive Ricci curvature to an open submanifold has positive
Ricci curvature. -/
theorem HasPositiveRicciCurvature.restrictOpenTangentSpace (h : g.HasPositiveRicciCurvature)
    (U : TopologicalSpace.Opens M) :
    (g.restrictOpenTangentSpace U).HasPositiveRicciCurvature :=
  (g.restrictOpenTangentSpace_eq_pullback U) ▸
    h.pullback_of_isInvertible contMDiff_subtypeVal
      (fun x ↦ TauCeti.Manifold.isInvertible_mfderiv_subtype_val (I := I) x)

end Restrict

section Sum

variable {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M']
  [IsManifold I ∞ M']

/-- The disjoint union of two metrics has positive Ricci curvature exactly when both metrics
do. -/
@[simp]
theorem hasPositiveRicciCurvature_sumTangentSpace_iff
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y)) :
    (g.sumTangentSpace g₂).HasPositiveRicciCurvature ↔
      g.HasPositiveRicciCurvature ∧ g₂.HasPositiveRicciCurvature := by
  simp only [hasPositiveRicciCurvature_iff, Sum.forall]
  exact and_congr
    (forall_congr' fun x ↦
      ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry g (g.sumTangentSpace g₂)
        (g.isLocalRiemannianIsometry_sumInl g₂) x)
    (forall_congr' fun y ↦
      ricciTensor_pos_on_iff_of_isLocalRiemannianIsometry g₂ (g.sumTangentSpace g₂)
        (g.isLocalRiemannianIsometry_sumInr g₂) y)

variable {g} in
/-- The disjoint union of two metrics of positive Ricci curvature has positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.sumTangentSpace
    {g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y)}
    (h : g.HasPositiveRicciCurvature) (h₂ : g₂.HasPositiveRicciCurvature) :
    (g.sumTangentSpace g₂).HasPositiveRicciCurvature :=
  (hasPositiveRicciCurvature_sumTangentSpace_iff g g₂).2 ⟨h, h₂⟩

end Sum

end Bundle.ContMDiffRiemannianMetric
