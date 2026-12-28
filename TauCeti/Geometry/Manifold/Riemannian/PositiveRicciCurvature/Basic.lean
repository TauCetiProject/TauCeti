/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sum
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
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
pullback along a diffeomorphism preserves it. The restriction to an open submanifold has positive
Ricci curvature. On a disjoint union, the metric has positive Ricci curvature exactly when both
factors do.

On the round `n`-sphere of radius `r > 0`, the Ricci tensor is `(n - 1) r⁻² g`, so for `n ≥ 2`
the round sphere has positive Ricci curvature, while the round circle has Ricci curvature zero
and is a negative control. These statements supply the geometric part of StringOrientation S6.1;
the Witten genus and Stolz's conjecture there await S4.2.

## Main definitions and results

* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature`: positivity of the Ricci tensor at
  every point.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff_posDef`: equivalently, the
  quadratic form of the Ricci tensor is positive definite at every point.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_rescale_const_iff`: positive
  constant rescaling preserves and reflects positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.pullback_of_isInvertible`: pullback
  along a smooth map with invertible differential preserves positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.pullback`: pullback along a
  diffeomorphism preserves positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_restrictOpenTangentSpace`: the Ricci tensor of the
  restriction to an open submanifold is the restriction of the Ricci tensor.
* `Bundle.ContMDiffRiemannianMetric.HasPositiveRicciCurvature.restrictOpenTangentSpace`: the
  restriction to an open submanifold has positive Ricci curvature.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_sumTangentSpace_inl` and
  `Bundle.ContMDiffRiemannianMetric.ricciTensor_sumTangentSpace_inr`: the Ricci tensor of a
  disjoint union metric on each summand is that of the summand metric.
* `Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_sumTangentSpace_iff`: the disjoint
  union of two metrics has positive Ricci curvature exactly when both metrics do.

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
  constructor
  · intro h x v hv
    exact h x v hv
  · intro h x v hv
    exact h x v hv

variable {g} in
/-- A metric of positive Ricci curvature is positive on every nonzero vector. -/
theorem HasPositiveRicciCurvature.ricciTensor_pos (h : g.HasPositiveRicciCurvature)
    (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < g.ricciTensor x v v :=
  h x v hv

variable {g} in
/-- A metric of positive Ricci curvature is nonnegative on every vector. -/
theorem HasPositiveRicciCurvature.ricciTensor_nonneg (h : g.HasPositiveRicciCurvature)
    (x : M) (v : TangentSpace I x) :
    0 ≤ g.ricciTensor x v v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact (h x v hv).le

/-- A metric on a zero-dimensional manifold has positive Ricci curvature vacuously: every
tangent vector is zero. In particular the Ricci positivity condition is vacuous on the
positively oriented point of StringOrientation S6.1, which lies outside its positive-dimensional
statement. -/
theorem hasPositiveRicciCurvature_of_finrank_eq_zero (h : Module.finrank ℝ E = 0) :
    g.HasPositiveRicciCurvature := by
  intro x v hv
  have hzero : Module.finrank ℝ (TangentSpace I x) = 0 := by
    rw [TauCeti.finrank_tangentSpace, h]
  have hsub : Subsingleton (TangentSpace I x) :=
    (Module.finrank_zero_iff (R := ℝ)).mp hzero
  exact (hv (Subsingleton.elim v 0)).elim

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

variable {g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)} in
/-- Pulling a metric of positive Ricci curvature back along a smooth map whose differential is
invertible at every point gives a metric of positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.pullback_of_isInvertible (h : g.HasPositiveRicciCurvature)
    {f : M → N} (hf : ContMDiff I J (∞ + 1) f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible) :
    (g.pullback f hf fun x ↦ (hinv x).injective).HasPositiveRicciCurvature := by
  intro x v hv
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  simp only [ricciTensor_def]
  rw [ricciTensor_pullback_of_isInvertible g hf hinv x v v]
  have hmv : mfderiv I J f x v ≠ 0 := by
    intro hzero
    apply hv
    have h0 : mfderiv I J f x v = mfderiv I J f x 0 := by simp [hzero]
    exact (hinv x).injective h0
  simpa only [ricciTensor_def] using h (f x) _ hmv

variable {g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)} in
/-- Pulling a metric of positive Ricci curvature back along a diffeomorphism gives a metric of
positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.pullback (h : g.HasPositiveRicciCurvature)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    (g.pullback Φ (by simpa using Φ.contMDiff)
      (fun x ↦ (Φ.isInvertible_mfderiv (by simp)).injective)).HasPositiveRicciCurvature :=
  h.pullback_of_isInvertible (by simpa using Φ.contMDiff)
    (fun x ↦ Φ.isInvertible_mfderiv (by simp))

end Pullback

section Restrict

/-- The Ricci tensor of the restriction of a metric to an open submanifold is the restriction of
the Ricci tensor. -/
theorem ricciTensor_restrictOpenTangentSpace (U : TopologicalSpace.Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).ricciTensor x v w =
      g.ricciTensor (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  have hmet : g.restrictOpenTangentSpace U =
      g.pullback (Subtype.val : U → M) contMDiff_subtypeVal
        (TauCeti.Manifold.mfderiv_subtype_val_injective (I := I)) :=
    g.restrictOpenTangentSpace_eq_pullback U
  rw [hmet]
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.pullback (Subtype.val : U → M) contMDiff_subtypeVal
      (TauCeti.Manifold.mfderiv_subtype_val_injective (I := I))).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  simp only [ricciTensor_def]
  rw [ricciTensor_pullback_of_isInvertible g contMDiff_subtypeVal
    (fun y ↦ TauCeti.Manifold.isInvertible_mfderiv_subtype_val (I := I) y) x v w]

variable {g} in
/-- The restriction of a metric of positive Ricci curvature to an open submanifold has positive
Ricci curvature. -/
theorem HasPositiveRicciCurvature.restrictOpenTangentSpace (h : g.HasPositiveRicciCurvature)
    (U : TopologicalSpace.Opens M) :
    (g.restrictOpenTangentSpace U).HasPositiveRicciCurvature := by
  intro x v hv
  rw [ricciTensor_restrictOpenTangentSpace]
  refine h (x : M) _ ?_
  intro hzero
  apply hv
  have hval : mfderiv I I (Subtype.val : U → M) x v = 0 := hzero
  exact (TauCeti.Manifold.isInvertible_mfderiv_subtype_val (I := I) x).injective
    (hval.trans (map_zero (mfderiv I I (Subtype.val : U → M) x)).symm)

end Restrict

section Sum

variable {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M']
  [IsManifold I ∞ M']

/-- The Ricci tensor of the disjoint union of metrics `g₁` and `g₂` at a point of `M` is the Ricci
tensor of `g₁` there. -/
@[simp]
theorem ricciTensor_sumTangentSpace_inl
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y))
    (x : M) (u v : TangentSpace I x) :
    (g.sumTangentSpace g₂).ricciTensor (Sum.inl x) u v = g.ricciTensor x u v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g.sumTangentSpace g₂).toRiemannianMetric⟩
  simp only [ricciTensor_def]
  have h := (g.isLocalRiemannianIsometry_sumInl g₂).ricciTensor_mfderiv x u v
  have hu : mfderiv I I (Sum.inl : M → M ⊕ M') x u = u := by
    rw [mfderiv_sumInl (p := Sum.inl x)]
    rfl
  have hv : mfderiv I I (Sum.inl : M → M ⊕ M') x v = v := by
    rw [mfderiv_sumInl (p := Sum.inl x)]
    rfl
  rw [hu, hv] at h
  exact h

/-- The Ricci tensor of the disjoint union of metrics `g₁` and `g₂` at a point of `M'` is the
Ricci tensor of `g₂` there. -/
@[simp]
theorem ricciTensor_sumTangentSpace_inr
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y))
    (y : M') (u v : TangentSpace I y) :
    (g.sumTangentSpace g₂).ricciTensor (Sum.inr y) u v = g₂.ricciTensor y u v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g.sumTangentSpace g₂).toRiemannianMetric⟩
  simp only [ricciTensor_def]
  have h := (g.isLocalRiemannianIsometry_sumInr g₂).ricciTensor_mfderiv y u v
  have hu : mfderiv I I (Sum.inr : M' → M ⊕ M') y u = u := by
    rw [mfderiv_sumInr (M := M) (q' := y)]
    rfl
  have hv : mfderiv I I (Sum.inr : M' → M ⊕ M') y v = v := by
    rw [mfderiv_sumInr (M := M) (q' := y)]
    rfl
  rw [hu, hv] at h
  exact h

/-- The disjoint union of two metrics has positive Ricci curvature exactly when both metrics
do. -/
@[simp]
theorem hasPositiveRicciCurvature_sumTangentSpace_iff
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y)) :
    (g.sumTangentSpace g₂).HasPositiveRicciCurvature ↔
      g.HasPositiveRicciCurvature ∧ g₂.HasPositiveRicciCurvature := by
  constructor
  · intro h
    refine ⟨fun x v hv ↦ ?_, fun y v hv ↦ ?_⟩
    · simpa only [ricciTensor_sumTangentSpace_inl g g₂ x v v] using h (Sum.inl x) v hv
    · simpa only [ricciTensor_sumTangentSpace_inr g g₂ y v v] using h (Sum.inr y) v hv
  · rintro ⟨h₁, h₂⟩ p v hv
    rcases p with x | y
    · simpa only [ricciTensor_sumTangentSpace_inl g g₂ x v v] using h₁ x v hv
    · simpa only [ricciTensor_sumTangentSpace_inr g g₂ y v v] using h₂ y v hv

variable {g} in
/-- The disjoint union of two metrics of positive Ricci curvature has positive Ricci curvature. -/
theorem HasPositiveRicciCurvature.sumTangentSpace
    {g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M' ↦ TangentSpace I y)}
    (h : g.HasPositiveRicciCurvature) (h₂ : g₂.HasPositiveRicciCurvature) :
    (g.sumTangentSpace g₂).HasPositiveRicciCurvature :=
  (hasPositiveRicciCurvature_sumTangentSpace_iff g g₂).2 ⟨h, h₂⟩

end Sum



end Bundle.ContMDiffRiemannianMetric
