/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TangentialComponent
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.Immersion.InducedConnection
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Tangential and normal terms in the first variation of volume

For an immersion with its induced metric, the adjoint differential pulls the tangential
component of an ambient field back to the source. It preserves compact support. The mixed
first variation of relative volume density separates into the ambient tangential trace and
the pairing of the mean curvature with the normal component. The tangential trace is the
intrinsic divergence of the field pulled back by the adjoint differential
(`TauCeti.sum_inner_alongMap_mfderiv_eq_divergence`), so

`∑ᵢ ⟪∇_{eᵢ} X, df eᵢ⟫ = div (df^* X) - m ⟪H, X⟫`

for an orthonormal basis `(eᵢ)` of the tangent space of the `m`-dimensional source and the averaged
mean curvature vector `H` (`TauCeti.sum_inner_alongMap_eq_divergence_sub_meanCurvature`). The
divergence theorem applies to the first term.
-/

public section

open Bundle Filter Function Module
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {x : M} {X : ∀ y, TangentSpace J (f y)}

section Trace

variable [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

/-- The diagonal trace of the ambient derivative of a field along an isometric immersion
splits into its tangential trace and the normal mean-curvature term. -/
theorem sum_inner_alongMap_eq_tangential_sub_meanCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x)
    (hX : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (X y)) x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J f y v, mfderiv I J f y w⟫_ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let Xtan (y : M) := mfderiv I J f y ((mfderiv I J f y).adjoint (X y))
    let Xnor (y : M) := (orthogonalNormalSpace I J f y).starProjection (X y)
    ∑ i, ⟪cov.alongMap I f X x (b i), mfderiv I J f x (b i)⟫_ℝ =
      (∑ i, ⟪cov.alongMap I f Xtan x (b i), mfderiv I J f x (b i)⟫_ℝ) -
        (finrank ℝ E : ℝ) * ⟪immersionMeanCurvatureVector (I := I) cov f x, Xnor x⟫_ℝ := by
  intro Xtan Xnor
  have hsum : Xtan + Xnor =ᶠ[𝓝 x] X :=
    hg.mono fun y hy ↦ mfderiv_adjoint_add_starProjection_orthogonalNormalSpace hy (X y)
  have hfn : Injective (mfderiv I J f x) :=
    ((mfderiv I J f x).toLinearMap.isometryOfInner
      fun v w ↦ (hg.self_of_nhds v w).symm).injective
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hXt : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (Xtan y)) x :=
    hf.mfderiv_apply_sectionAlong (hf.mfderiv_adjoint_apply hX) le_rfl
  have hXn : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (Xnor y)) x := by
    simpa only [Xnor, starProjection_orthogonalNormalSpace] using
      hf.starProjection_orthogonal_range_mfderiv_apply le_rfl hfn hX
  have hXnn : ∀ᶠ y in 𝓝 x, Xnor y ∈ orthogonalNormalSpace I J f y :=
    .of_forall fun y ↦ Submodule.starProjection_apply_mem _ _
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hXd := mdifferentiableAt_sectionCoord f Xtan (hXt.mdifferentiableAt (by simp)) hbase
  have hXnd := mdifferentiableAt_sectionCoord f Xnor (hXn.mdifferentiableAt (by simp)) hbase
  have hadd := cov.alongMap_add f Xtan Xnor hXd hXnd
  rw [cov.alongMap_congr f (Xtan + Xnor) hsum] at hadd
  simp only [hadd, add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ inner_alongMap_mfderiv_of_eventually_mem hcov hf
      hXnd hXnn (b i) (b i),
    immersionMeanCurvatureVector_eq_sum b, Finset.sum_neg_distrib, ← sum_inner,
    real_inner_smul_left]
  by_cases hm : (finrank ℝ E : ℝ) = 0
  · have hcard := (finrank_eq_card_basis b.toBasis).symm
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans (by exact_mod_cast hm))
    simp [hm]
  · field_simp
    ring

/-- The tangential trace of the ambient derivative of a tangent field `df Y` along an isometric
immersion is the intrinsic divergence of `Y`. -/
theorem sum_inner_alongMap_mfderiv_eq_divergence
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J f y v, mfderiv I J f y w⟫_ℝ)
    {Y : ∀ y, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x (b i), mfderiv I J f x (b i)⟫_ℝ =
      divergence I Y x := by
  rw [divergence_eq_sum_inner I Y x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using ((CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
    I).inner_apply_eq_inner_alongMap hcov ht hf hg
      (FiberBundle.mdifferentiableAt_extend I E (b i)) hY (b i)).symm

/-- **Tangential and normal terms of the first variation.** The diagonal trace of the ambient
derivative of a field along an isometric immersion is the intrinsic divergence of its tangential
component minus the pairing of the field with the mean curvature vector, multiplied by the
dimension of the source. -/
theorem sum_inner_alongMap_eq_divergence_sub_meanCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hX : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (X y)) x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J f y v, mfderiv I J f y w⟫_ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪cov.alongMap I f X x (b i), mfderiv I J f x (b i)⟫_ℝ =
      divergence I (fun y ↦ (mfderiv I J f y).adjoint (X y)) x -
        (finrank ℝ E : ℝ) * ⟪immersionMeanCurvatureVector (I := I) cov f x, X x⟫_ℝ := by
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hnormal : ⟪immersionMeanCurvatureVector (I := I) cov f x,
      (orthogonalNormalSpace I J f x).starProjection (X x)⟫_ℝ =
        ⟪immersionMeanCurvatureVector (I := I) cov f x, X x⟫_ℝ := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr immersionMeanCurvatureVector_mem]
  rw [sum_inner_alongMap_eq_tangential_sub_meanCurvature hcov hf hX hg b, hnormal,
    sum_inner_alongMap_mfderiv_eq_divergence hcov ht hf hg
      ((hf.mfderiv_adjoint_apply hX).mdifferentiableAt one_ne_zero) b]

end Trace

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M} {n : ℕ∞ω}

/-- The first variation of relative volume density for a mixed variation is the tangential
derivative trace minus the dimension times the mean-curvature pairing with the normal part. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_family_tangential_sub_meanCurvature
    (h : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x)) (hx : I.IsInteriorPoint x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) y v, mfderiv I J (Φ t₀) y w⟫_ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let Xtan (y : M) := mfderiv I J (Φ t₀) y
      ((mfderiv I J (Φ t₀) y).adjoint (familyVariationField J Φ t₀ y))
    let Xnor (y : M) :=
      (orthogonalNormalSpace I J (Φ t₀) y).starProjection (familyVariationField J Φ t₀ y)
    HasDerivAt (fun t ↦ relativeVolumeDensity
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)) x)
      ((∑ i, ⟪cov.alongMap I (Φ t₀) Xtan x (b i), mfderiv I J (Φ t₀) x (b i)⟫_ℝ) -
        (finrank ℝ E : ℝ) * ⟪immersionMeanCurvatureVector (I := I) cov (Φ t₀) x, Xnor x⟫_ℝ) t₀ := by
  classical
  intro Xtan Xnor
  have hb (i j : ι) :
      ⟪mfderiv I J (Φ t₀) x (b.toBasis i), mfderiv I J (Φ t₀) x (b.toBasis j)⟫_ℝ =
        if i = j then 1 else 0 := by
    rw [OrthonormalBasis.coe_toBasis, ← hg.self_of_nhds]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hΦ₂ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x) :=
    (hΦ _).of_le (add_le_add_left hn 1)
  have hsplit := sum_inner_alongMap_eq_tangential_sub_meanCurvature hcov hΦ₂.curry_right
    (contMDiffAt_familyVariationField hΦ₂ (by norm_num)) hg b
  rw [← hsplit]
  simpa only [OrthonormalBasis.coe_toBasis] using
    hasDerivAt_relativeVolumeDensity_pullback_family h hh hcov ht hn hΦ hinj hx b.toBasis hb

end Bundle.ContMDiffRiemannianMetric
