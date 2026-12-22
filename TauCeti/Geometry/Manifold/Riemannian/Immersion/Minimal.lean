/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.AmbientIsometry
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SourceIsometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Minimal immersions

A minimal immersion is a `C²` isometric immersion whose mean curvature vector vanishes.
The source carries the induced metric, expressed by preservation of the tangent inner products.
The ambient Levi-Civita connection is given explicitly, as in the mean curvature construction.

Minimality is preserved under restriction and local isometries, and for Euclidean targets is
equivalent to harmonicity of the coordinate functions of a `C²` isometric immersion.
On a boundaryless manifold a minimal immersion is stationary along the compactly supported
normal variations of the relative-volume construction.
-/

public section

open Bundle Filter Function Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

namespace TauCeti

open TauCeti.Manifold

section General

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- A `C²` map with the induced source metric is a **minimal immersion** if its mean curvature
vector for the ambient Levi-Civita connection vanishes everywhere. -/
structure IsMinimalImmersion
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (f : M → N) : Prop where
  /-- The ambient connection is Levi-Civita. -/
  isLeviCivitaConnection : cov.IsLeviCivitaConnection
  /-- The immersion is twice continuously differentiable. -/
  contMDiff : ContMDiff I J 2 f
  /-- The differential is isometric for the given source metric. -/
  inner_mfderiv (x : M) (v w : TangentSpace I x) :
    ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ
  /-- The mean curvature vector vanishes. -/
  meanCurvatureVector_eq_zero (x : M) :
    immersionMeanCurvatureVector (I := I) cov f x = 0

variable {I} {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {f : M → N}

namespace IsMinimalImmersion

/-- The differential of a minimal immersion is injective. -/
theorem mfderiv_injective (hf : IsMinimalImmersion I cov f) (x : M) :
    Injective (mfderiv I J f x) :=
  ((mfderiv I J f x).toLinearMap.isometryOfInner (hf.inner_mfderiv x)).injective

/-- Precomposition with a local Riemannian isometry preserves minimality. -/
theorem comp_source {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)] {ψ : M' → M}
    (hf : IsMinimalImmersion I cov f) (hψ : IsLocalRiemannianIsometry I' I ψ) :
    IsMinimalImmersion I' cov (f ∘ ψ) := by
  refine ⟨hf.isLeviCivitaConnection, hf.contMDiff.comp (hψ.contMDiff.of_le (by simp)), ?_, ?_⟩
  · intro x v w
    simp only [mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt x),
      ContinuousLinearMap.comp_apply, hf.inner_mfderiv, hψ.inner_mfderiv]
  · intro x
    rw [hψ.immersionMeanCurvatureVector_comp (hf.contMDiff (ψ x)),
      hf.meanCurvatureVector_eq_zero]

/-- Restricting the source of a minimal immersion to an open subset preserves minimality. -/
theorem restrict (hf : IsMinimalImmersion I cov f) (U : TopologicalSpace.Opens M) :
    IsMinimalImmersion I cov (f ∘ Subtype.val : U → N) :=
  hf.comp_source (IsLocalRiemannianIsometry.subtype_val U)

end IsMinimalImmersion

/-- A `C²` isometric immersion with zero second fundamental form is minimal. -/
theorem isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (hcov : cov.IsLeviCivitaConnection) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hB : ∀ x, immersionSecondFundamentalFormAt (I := I) cov f x = 0) :
    IsMinimalImmersion I cov f :=
  ⟨hcov, hf, hg, fun x ↦
    immersionMeanCurvatureVector_eq_zero_of_immersionSecondFundamentalFormAt_eq_zero (hB x)⟩

/-- Postcomposition with a local Riemannian isometry preserves and reflects minimality of a
`C²` map equipped with Levi-Civita connections on the two ambient manifolds. -/
theorem IsLocalRiemannianIsometry.isMinimalImmersion_comp_iff {F' G' N' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
    {J' : ModelWithCorners ℝ F' G'} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 2 N']
    [RiemannianBundle (fun y : N' ↦ TangentSpace J' y)]
    [IsContMDiffRiemannianBundle J' 1 F' (fun y : N' ↦ TangentSpace J' y)]
    {cov' : CovariantDerivative J' F' (fun y : N' ↦ TangentSpace J' y)} {Φ : N → N'}
    (hΦ : IsLocalRiemannianIsometry J J' Φ) (hcov : cov.IsLeviCivitaConnection)
    (hcov' : cov'.IsLeviCivitaConnection) (hf : ContMDiff I J 2 f) :
    IsMinimalImmersion I cov' (Φ ∘ f) ↔ IsMinimalImmersion I cov f := by
  have hinner (x : M) (v w : TangentSpace I x) :
      ⟪mfderiv I J' (Φ ∘ f) x v, mfderiv I J' (Φ ∘ f) x w⟫_ℝ =
        ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ := by
    simp only [mfderiv_comp x (hΦ.mdifferentiableAt (f x)) (hf.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hΦ.inner_mfderiv]
  constructor
  · intro h
    refine ⟨hcov, hf, fun x v w ↦ (hinner x v w).symm.trans (h.inner_mfderiv x v w), ?_⟩
    exact fun x ↦
      (hΦ.immersionMeanCurvatureVector_comp_eq_zero_iff hcov hcov' (hf x)).mp
        (h.meanCurvatureVector_eq_zero x)
  · intro h
    refine ⟨hcov', (hΦ.contMDiff.of_le (by simp)).comp hf,
      fun x v w ↦ (hinner x v w).trans (h.inner_mfderiv x v w), ?_⟩
    exact fun x ↦
      (hΦ.immersionMeanCurvatureVector_comp_eq_zero_iff hcov hcov' (hf x)).mpr
        (h.meanCurvatureVector_eq_zero x)

end General

section Euclidean

open CovariantDerivative

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}

/-- A `C²` isometric immersion into Euclidean space is minimal iff its coordinate functions
are harmonic. -/
theorem isMinimalImmersion_iff_forall_laplaceBeltrami_inner_eq_zero
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪v, w⟫_ℝ = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ) :
    IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f ↔
      ∀ e : F, laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) = 0 := by
  rw [← forall_immersionMeanCurvatureVector_eq_zero_iff_forall_laplaceBeltrami_inner_eq_zero hf hg]
  refine ⟨fun h ↦ h.meanCurvatureVector_eq_zero, fun h ↦
    ⟨isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F), hf, ?_, h⟩⟩
  intro x v w
  exact (hg x v w).symm

/-- For a positive-dimensional Euclidean minimal immersion, a continuous function on the compact
closure of an open set of manifold-interior points is bounded below by its frontier values if it
is `C²` and superharmonic on the open set. -/
theorem IsMinimalImmersion.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : Module.finrank ℝ E ≠ 0)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUint : ∀ x ∈ U, I.IsInteriorPoint x)
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, laplaceBeltrami I w x ≤ 0)
    {m : ℝ} (hm : ∀ x ∈ frontier U, m ≤ w x) {x : M} (hx : x ∈ closure U) : m ≤ w x := by
  have hφ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  refine TauCeti.Manifold.ge_of_laplaceBeltrami_nonpos_of_forall_mem_frontier_ge hU hUc hUint
    hwc hφ.continuous.continuousOn hw (fun y _ ↦ hφ y) hΔ (fun y _ ↦ ?_) hm hx
  rw [(h.contMDiff y).laplaceBeltrami_norm_sq_eq_of_meanCurvatureVector_eq_zero
    (.of_forall fun z v w ↦ (h.inner_mfderiv z v w).symm.trans
      (inner_mfderiv_eq_inner_mvfderiv f z v w)) (h.meanCurvatureVector_eq_zero y)]
  exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))

end Euclidean

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [LindelofSpace M] [T2Space M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {Φ : ℝ → M → N} {t₀ : ℝ} {n : ℕ∞ω}

/-- A minimal immersion is stationary under compactly supported normal variations of the
relative volume, with respect to the metric of the initial immersion. -/
theorem hasDerivAt_relativeVolume_pullback_of_isMinimalImmersion
    (h : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hn : 1 ≤ n) (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hmin : IsMinimalImmersion I cov (Φ t₀))
    (hX : ∀ y, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y)
    {K : Set M} (hK : IsCompact K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ y ∉ K, Φ t y = Φ t₀ y) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolume
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t))) 0 t₀ :=
  hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal_of_minimal h hh
    hmin.isLeviCivitaConnection.isMetricCompatible
    ((cov.isTorsionFree_iff_torsion_eq_zero).mpr hmin.isLeviCivitaConnection.torsion)
    hn hΦ hinj (fun y v w ↦ (hmin.inner_mfderiv y v w).symm) hX hK hΦK
    hmin.meanCurvatureVector_eq_zero

end Bundle.ContMDiffRiemannianMetric
