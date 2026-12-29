/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Sphere.Great
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Sphere.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.ImmersedSheet
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean

/-!
# Checks for the first variation of a submanifold

The first variation of a `C²` submanifold is `δ[Σ](X) = -k ∫ ⟪H, X⟫`, with `H` the average of the
second fundamental form
(`TauCeti.grassmannBundle.firstVariation_immersionMeasure_eq_integral_inner_meanCurvature`),
and a closed embedded submanifold is stationary exactly when it is minimal
(`TauCeti.grassmannBundle.isStationary_immersionMeasure_iff_isMinimalImmersion`). This file
evaluates both statements on spheres.

* *The unit sphere* `S^n` of Euclidean space has `H = -x`, so `δ[S^n](X) = n ∫ ⟪x, X⟫`
  (`firstVariation_sphere`). On a field with `X x = x` on the sphere this is `n vol(S^n)`
  (`firstVariation_sphere_of_forall_eq`), the derivative at `r = 1` of the area `r^n vol(S^n)` of
  the sphere of radius `r`; so `S^n` is not stationary for `n ≠ 0` (`not_isStationary_sphere`).
* *Great spheres*, the images of the unit sphere of `E` under a linear isometry `E → F`, are totally
  geodesic in the unit sphere of `F`, hence minimal
  (`LinearIsometry.isMinimalImmersion_unitSphereMap`) and stationary there
  (`isStationary_unitSphereMap`), in every codimension.
* *A product of spheres* `S^p(|a|) × S^q(|b|)` in the unit sphere, with `a² + b² = 1`, is stationary
  exactly when `p b² = q a²` (`isStationary_sphereProdMap_iff`). For `p = q = 1` the stationary one
  is the Clifford torus `a² = b²`.
* *The whole manifold* `N`, as a submanifold of itself, has no normal directions, so it is minimal
  (`TauCeti.isMinimalImmersion_id`) and stationary (`isStationary_id`).
-/

public noncomputable section

open Bundle CovariantDerivative Function MeasureTheory Metric Module Set TauCeti.Manifold
open TauCeti.grassmannBundle Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Examples.VarifoldMeanCurvature

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n N : ℕ}

/-! ### The unit sphere of Euclidean space -/

section Sphere

variable [Fact (finrank ℝ E = n + 1)]

local notation "SE" => sphere (0 : E) 1

-- Mathlib's injectivity of the differential of the inclusion, for the `mfderiv` of
-- `immersionMeasure`.
local notation "injSE" =>
  fun x : SE ↦ Iff.mp injective_mvfderiv_iff (injective_mvfderiv_subtypeVal_sphere x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The first variation of the unit sphere** `S^n` of Euclidean space, with `m` sheets, is
`δ[S^n](X) = m n ∫ ⟪x, X x⟫`. -/
theorem firstVariation_sphere (m : ℕ) {X : E → E} (hX : ContDiff ℝ 1 X) :
    firstVariation 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) injSE
      (riemannianVolume (𝓡 n) SE) m) X =
      m * n * ∫ x : SE, ⟪(x : E), X x⟫_ℝ ∂riemannianVolume (𝓡 n) SE := by
  rw [firstVariation_immersionMeasure_eq_integral_inner_meanCurvature
    injSE contMDiff_coe_sphere
    (fun x v w ↦ (inner_tangentSpace_sphere x v w).symm)
    (contMDiff_vectorSpace_iff_contDiff.2 hX) (.of_compactSpace _), finrank_euclideanSpace_fin,
    ← mul_neg, ← integral_neg]
  obtain rfl | hn := eq_or_ne n 0
  · simp
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  -- The goal is stated with the inner product of `TangentSpace 𝓘(ℝ, E) x`, where the mean curvature
  -- vector lies. This space and its inner product are `E` and its inner product by definition, but
  -- `inner_neg_left` does not rewrite across that, so compute in `E` and conclude by `exact`.
  have h := congrArg (fun u : E ↦ -⟪u, X x⟫_ℝ) (immersionMeanCurvatureVector_subtypeVal_sphere hn x)
  exact h.trans (by rw [inner_neg_left, neg_neg])

/-- The first variation of the unit sphere `S^n`, with one sheet, at a field with `X x = x` on the
sphere is `n vol(S^n)`: the derivative at `r = 1` of the area of the sphere of radius `r`. -/
theorem firstVariation_sphere_of_forall_eq {X : E → E} (hX : ContDiff ℝ 1 X)
    (h : ∀ x : SE, X x = x) :
    firstVariation 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) injSE
      (riemannianVolume (𝓡 n) SE) 1) X = n * roundSphereVolume n := by
  rw [firstVariation_sphere 1 hX, ← riemannianTotalVolume_sphere (E := E),
    riemannianTotalVolume_def]
  simp [h, measureReal_def]

/-- The unit sphere `S^n` of Euclidean space is not stationary for `n ≠ 0`. -/
theorem not_isStationary_sphere (hn : n ≠ 0) :
    ¬IsStationary 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) injSE
      (riemannianVolume (𝓡 n) SE) 1) := by
  rw [isStationary_immersionMeasure_iff_isMinimalImmersion _ contMDiff_coe_sphere
    (fun x v w ↦ (inner_tangentSpace_sphere x v w).symm)
    (isClosed_sphere.isClosedEmbedding_subtypeVal) one_ne_zero]
  intro h
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [Fact.out (p := finrank ℝ E = n + 1)]; exact n.succ_pos)
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1).2 zero_le_one
  have h0 := h.meanCurvatureVector_eq_zero ⟨x, hx⟩
  rw [immersionMeanCurvatureVector_subtypeVal_sphere hn] at h0
  -- `h0` is now `-x = 0` in `TangentSpace 𝓘(ℝ, E) x`, which is `E` by definition.
  exact ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : SE) (neg_eq_zero.1 h0)

end Sphere

/-! ### Great spheres -/

section GreatSphere

variable [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = N + 1)] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Great spheres are stationary** in the unit sphere. -/
theorem isStationary_unitSphereMap (L : E →ₗᵢ[ℝ] F) (m : ℕ) :
    IsStationary (𝓡 N) (immersionMeasure (𝓡 n) (𝓡 N)
      (L.isMinimalImmersion_unitSphereMap (n := n) (N := N)).mfderiv_injective
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) m) :=
  L.isMinimalImmersion_unitSphereMap.isStationary_immersionMeasure
    L.continuous_unitSphereMap.isProperMap m

end GreatSphere

/-! ### Products of spheres -/

section SphereProd

variable {p q : ℕ} [Fact (finrank ℝ E = p + 1)] [Fact (finrank ℝ F = q + 1)]
  [Fact (finrank ℝ (WithLp 2 (E × F)) = n + 1)] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {a b : ℝ}

/-- The product of the round metrics of radii `|a|` and `|b|` on `S^p × S^q`. -/
abbrev sphereProdRiemannianBundle (ha : a ≠ 0) (hb : b ≠ 0) :
    RiemannianBundle (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦
      TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
  ⟨(ContMDiffRiemannianMetric.prodTangentSpace (sphereRoundMetricOfRadius |a| (abs_pos.2 ha))
    (sphereRoundMetricOfRadius |b| (abs_pos.2 hb))).toRiemannianMetric⟩

/-- **The product of spheres `S^p(|a|) × S^q(|b|)` is stationary in the unit sphere exactly when
`p b² = q a²`.** The source `S^p × S^q` carries the product of the round metrics of radii `|a|` and
`|b|`, which is the induced metric. -/
theorem isStationary_sphereProdMap_iff (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) {m : ℕ}
    (hm : m ≠ 0) :
    letI := sphereProdRiemannianBundle (E := E) (F := F) (p := p) (q := q) ha hb
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
        (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦ TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := (𝓡 p).prod (𝓡 q)) (n := ∞)
    IsStationary (𝓡 n) (immersionMeasure ((𝓡 p).prod (𝓡 q)) (𝓡 n)
      (mfderiv_sphereProdMap_injective (n := n) hab ha hb)
      (riemannianVolume ((𝓡 p).prod (𝓡 q)) (sphere (0 : E) 1 × sphere (0 : F) 1)) m) ↔
      p * b ^ 2 = q * a ^ 2 := by
  let := sphereProdRiemannianBundle (E := E) (F := F) (p := p) (q := q) ha hb
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
        (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦ TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := (𝓡 p).prod (𝓡 q)) (n := ∞)
  rw [isStationary_immersionMeasure_iff_isMinimalImmersion _ (contMDiff_sphereProdMap hab)
    (fun z v w ↦ (inner_mfderiv_sphereProdMap hab ha hb z v w).trans
      (ContMDiffRiemannianMetric.inner_riemannianBundle _ z v w).symm)
    ((contMDiff_sphereProdMap (E := E) (F := F) (p := p) (q := q) (n := n) (k := 1)
      hab).continuous.isClosedEmbedding
      (sphereProdMap_injective hab ha hb)) hm]
  exact isMinimalImmersion_sphereProdMap_iff hab ha hb

end SphereProd

/-! ### The whole manifold -/

section Whole

variable {V H N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {J : ModelWithCorners ℝ V H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y)]

/-- **A Riemannian manifold without boundary is stationary** as a varifold in itself, with any
number of sheets. -/
theorem isStationary_id [J.Boundaryless] [T2Space N] [LindelofSpace N] [MeasurableSpace N]
    [BorelSpace N] [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y)] (m : ℕ) :
    IsStationary J (immersionMeasure J J (isMinimalImmersion_id (J := J) (N := N)).mfderiv_injective
      (riemannianVolume J N) m) :=
  isMinimalImmersion_id.isStationary_immersionMeasure isProperMap_id m

end Whole

end TauCeti.Examples.VarifoldMeanCurvature
