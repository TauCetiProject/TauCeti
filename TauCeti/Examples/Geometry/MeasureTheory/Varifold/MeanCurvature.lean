/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Sphere.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.ImmersedSheet
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten.Sphere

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
  geodesic in the unit sphere of `F`, hence minimal (`isMinimalImmersion_greatSphere`) and
  stationary there (`isStationary_greatSphere`), in every codimension.
* *A product of spheres* `S^p(|a|) × S^q(|b|)` in the unit sphere, with `a² + b² = 1`, is stationary
  exactly when `p b² = q a²` (`isStationary_sphereProdMap_iff`). For `p = q = 1` the stationary one
  is the Clifford torus `a² = b²`.
* *The whole manifold* `N`, as a submanifold of itself, has no normal directions, so it is minimal
  (`isMinimalImmersion_id`) and stationary (`isStationary_id`).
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

/-- The inclusion of the unit sphere has injective differential. This is Mathlib's
`injective_mvfderiv_subtypeVal_sphere` for `mfderiv`, in which `immersionMeasure` is stated. -/
theorem injective_mfderiv_subtypeVal (x : SE) :
    Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x) :=
  injective_mfderiv_of_inner_mfderiv fun v ↦ (inner_tangentSpace_sphere x v v).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The first variation of the unit sphere** `S^n` of Euclidean space, with `m` sheets, is
`δ[S^n](X) = m n ∫ ⟪x, X x⟫`. -/
theorem firstVariation_sphere (m : ℕ) {X : E → E} (hX : ContDiff ℝ 1 X) :
    firstVariation 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) (injective_mfderiv_subtypeVal (E := E))
      (riemannianVolume (𝓡 n) SE) m) X =
      m * n * ∫ x : SE, ⟪(x : E), X x⟫_ℝ ∂riemannianVolume (𝓡 n) SE := by
  rw [firstVariation_immersionMeasure_eq_integral_inner_meanCurvature
    (injective_mfderiv_subtypeVal (E := E)) contMDiff_coe_sphere
    (fun x v w ↦ (inner_tangentSpace_sphere x v w).symm)
    (contMDiff_vectorSpace_iff_contDiff.2 hX) (.of_compactSpace _), finrank_euclideanSpace_fin,
    ← mul_neg, ← integral_neg]
  obtain rfl | hn := eq_or_ne n 0
  · simp
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h := congrArg (fun u : E ↦ -⟪u, X x⟫_ℝ) (immersionMeanCurvatureVector_subtypeVal_sphere hn x)
  exact h.trans (by rw [inner_neg_left, neg_neg])

/-- The first variation of the unit sphere `S^n`, with one sheet, at a field with `X x = x` on the
sphere is `n vol(S^n)`: the derivative at `r = 1` of the area of the sphere of radius `r`. -/
theorem firstVariation_sphere_of_forall_eq {X : E → E} (hX : ContDiff ℝ 1 X)
    (h : ∀ x : SE, X x = x) :
    firstVariation 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) (injective_mfderiv_subtypeVal (E := E))
      (riemannianVolume (𝓡 n) SE) 1) X = n * roundSphereVolume n := by
  rw [firstVariation_sphere 1 hX, ← riemannianTotalVolume_sphere (E := E),
    riemannianTotalVolume_def]
  simp [h, measureReal_def]

/-- The unit sphere `S^n` of Euclidean space is not stationary for `n ≠ 0`. -/
theorem not_isStationary_sphere (hn : n ≠ 0) :
    ¬IsStationary 𝓘(ℝ, E) (immersionMeasure (𝓡 n) 𝓘(ℝ, E) (injective_mfderiv_subtypeVal (E := E))
      (riemannianVolume (𝓡 n) SE) 1) := by
  rw [isStationary_immersionMeasure_iff_isMinimalImmersion _ contMDiff_coe_sphere
    (fun x v w ↦ (inner_tangentSpace_sphere x v w).symm)
    (isClosed_sphere.isClosedEmbedding_subtypeVal) one_ne_zero]
  intro h
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [Fact.out (p := finrank ℝ E = n + 1)]; exact n.succ_pos)
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1).2 zero_le_one
  have h0 := (immersionMeanCurvatureVector_subtypeVal_sphere hn ⟨x, hx⟩).symm.trans
    (h.meanCurvatureVector_eq_zero ⟨x, hx⟩)
  exact ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : SE) (neg_eq_zero.1 h0)

end Sphere

/-! ### Great spheres -/

section GreatSphere

/-- The great sphere given by a linear isometry `L : E → F`: the restriction of `L` to the unit
spheres. -/
def greatSphere (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨L x, by simp⟩

@[simp]
theorem coe_greatSphere (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    (greatSphere L x : F) = L x := (rfl)

variable [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = N + 1)]

/-- A great sphere is a smooth map. -/
theorem contMDiff_greatSphere (L : E →ₗᵢ[ℝ] F) {k : ℕ∞ω} :
    ContMDiff (𝓡 n) (𝓡 N) k (greatSphere L) :=
  -- `codRestrict_sphere` returns `fun x ↦ ⟨L x, _⟩`, which is `greatSphere L` by definition.
  (L.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
    fun x ↦ (greatSphere L x).property

private theorem mvfderiv_coe_comp_greatSphere (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (((↑) : sphere (0 : F) 1 → F) ∘ greatSphere L) x v =
      L (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v) := by
  have h : ((↑) : sphere (0 : F) 1 → F) ∘ greatSphere L =
      L.toContinuousLinearMap ∘ ((↑) : sphere (0 : E) 1 → E) := rfl
  rw [h, mvfderiv_comp x
    ((L.toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable one_ne_zero _)
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero x),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv_apply, ContinuousLinearMap.fderiv]
  rfl

/-- A great sphere is an isometric immersion. -/
theorem inner_mfderiv_greatSphere (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    ⟪mfderiv (𝓡 n) (𝓡 N) (greatSphere L) x v, mfderiv (𝓡 n) (𝓡 N) (greatSphere L) x w⟫_ℝ =
      ⟪v, w⟫_ℝ := by
  rw [inner_mfderiv_sphere ((contMDiff_greatSphere L).mdifferentiable one_ne_zero x),
    mvfderiv_coe_comp_greatSphere, mvfderiv_coe_comp_greatSphere, L.inner_map_map,
    inner_tangentSpace_sphere]

variable [FiniteDimensional ℝ E]

/-- **Great spheres are totally geodesic**: their second fundamental form in the unit sphere is
zero. -/
theorem immersionSecondFundamentalFormAt_greatSphere (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    immersionSecondFundamentalFormAt (I := 𝓡 n) (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1))
      (greatSphere L) x = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  set B := immersionSecondFundamentalFormAt (I := 𝓡 n)
    (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1)) (greatSphere L) x v w with hB
  set b : F := mvfderiv (𝓡 N) ((↑) : sphere (0 : F) 1 → F) (greatSphere L x) B with hb
  have hd : MDifferentiableAt (𝓡 n) (𝓡 N) (greatSphere L) x :=
    (contMDiff_greatSphere L).mdifferentiable one_ne_zero x
  -- `B` read in `F` is orthogonal to the image of `L`: to `L x`, since `B` is tangent to the
  -- sphere, and to `L (x^⊥)`, since `B` is normal to the great sphere.
  have hL (e : E) : ⟪b, L e⟫_ℝ = 0 := by
    have hx : ⟪b, L x⟫_ℝ = 0 := by
      rw [← coe_greatSphere, real_inner_comm, hb]
      exact inner_coe_mvfderiv_subtypeVal_sphere _ _
    set e' : E := e - ⟪(x : E), e⟫_ℝ • (x : E) with he'
    have h1 : ⟪(x : E), e'⟫_ℝ = 0 := by
      rw [he', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere]
      ring
    have h2 : ⟪b, L e'⟫_ℝ = 0 := by
      rw [← mvfderiv_subtypeVal_sphereTangentProj_of_inner_eq_zero (n := n) h1,
        ← mvfderiv_coe_comp_greatSphere, mvfderiv_comp x
          ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _) hd,
        ContinuousLinearMap.comp_apply, hb, ← inner_tangentSpace_sphere, real_inner_comm]
      exact mem_orthogonalNormalSpace_iff.1 (immersionSecondFundamentalFormAt_mem v w) _
    have h3 : L e = L e' + ⟪(x : E), e⟫_ℝ • L x := by
      rw [← map_smul, ← map_add, he', sub_add_cancel]
    rw [h3, inner_add_right, h2, real_inner_smul_right, hx, mul_zero, add_zero]
  -- It is orthogonal to the constant normal fields, by the Weingarten equation.
  have hN {u : F} (hu : ∀ e, ⟪L e, u⟫_ℝ = 0) : ⟪b, u⟫_ℝ = 0 := by
    have h := inner_mvfderiv_immersionSecondFundamentalFormAt_sphere
      (contMDiff_greatSphere (N := N) L).contMDiffAt (N := fun _ : sphere (0 : E) 1 ↦ u)
      mdifferentiableAt_const (.of_forall fun y ↦ hu y)
      (.of_forall fun y a ↦ by rw [mvfderiv_coe_comp_greatSphere, hu]) v w
    rw [← hB, ← hb] at h
    have h0 : mvfderiv (𝓡 n) (fun _ : sphere (0 : E) 1 ↦ u) x v = 0 := by
      rw [mvfderiv_const]
      exact zero_apply v
    rwa [h0, inner_zero_left, neg_zero] at h
  -- The two families span `F`.
  have hb0 : b = 0 := by
    obtain ⟨p, ⟨e, rfl⟩, q, hq, hpq⟩ :=
      (LinearMap.range L.toLinearMap).exists_add_mem_mem_orthogonal b
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [hpq]
    rw [inner_add_right, LinearIsometry.coe_toLinearMap, hL,
      hN fun e ↦ (Submodule.mem_orthogonal _ _).1 hq _ (LinearMap.mem_range_self _ e), add_zero]
  have hB0 : B = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_tangentSpace_sphere, ← hb, hb0, inner_zero_left]
  simpa only [zero_apply] using hB0

/-- **Great spheres are minimal** in the unit sphere. -/
theorem isMinimalImmersion_greatSphere (L : E →ₗᵢ[ℝ] F) :
    IsMinimalImmersion (𝓡 n) (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1)) (greatSphere L) :=
  isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 N)) (contMDiff_greatSphere L)
    (inner_mfderiv_greatSphere L) (immersionSecondFundamentalFormAt_greatSphere L)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Great spheres are stationary** in the unit sphere. -/
theorem isStationary_greatSphere (L : E →ₗᵢ[ℝ] F) (m : ℕ) :
    IsStationary (𝓡 N) (immersionMeasure (𝓡 n) (𝓡 N)
      (isMinimalImmersion_greatSphere (N := N) L).mfderiv_injective
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) m) :=
  (isMinimalImmersion_greatSphere L).isStationary_immersionMeasure
    (contMDiff_greatSphere (n := n) (N := N) (k := 1) L).continuous.isProperMap m

end GreatSphere

/-! ### Products of spheres -/

section SphereProd

variable {p q : ℕ} [Fact (finrank ℝ E = p + 1)] [Fact (finrank ℝ F = q + 1)]
  [Fact (finrank ℝ (WithLp 2 (E × F)) = n + 1)] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {a b : ℝ}

/-- **The product of spheres `S^p(|a|) × S^q(|b|)` is stationary in the unit sphere exactly when
`p b² = q a²`.** The source `S^p × S^q` carries the product of the round metrics of radii `|a|` and
`|b|`, which is the induced metric. -/
theorem isStationary_sphereProdMap_iff (hab : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) {m : ℕ}
    (hm : m ≠ 0) :
    letI : RiemannianBundle (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦
        TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
      ⟨(ContMDiffRiemannianMetric.prodTangentSpace (sphereRoundMetricOfRadius |a| (abs_pos.2 ha))
        (sphereRoundMetricOfRadius |b| (abs_pos.2 hb))).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
        (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦ TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := (𝓡 p).prod (𝓡 q)) (n := ∞)
    IsStationary (𝓡 n) (immersionMeasure ((𝓡 p).prod (𝓡 q)) (𝓡 n)
      (mfderiv_sphereProdMap_injective (n := n) hab ha hb)
      (riemannianVolume ((𝓡 p).prod (𝓡 q)) (sphere (0 : E) 1 × sphere (0 : F) 1)) m) ↔
      p * b ^ 2 = q * a ^ 2 := by
  let g := ContMDiffRiemannianMetric.prodTangentSpace
    (sphereRoundMetricOfRadius (E := E) (n := p) |a| (abs_pos.2 ha))
    (sphereRoundMetricOfRadius (E := F) (n := q) |b| (abs_pos.2 hb))
  let : RiemannianBundle (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦
      TangentSpace ((𝓡 p).prod (𝓡 q)) z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
        (fun z : sphere (0 : E) 1 × sphere (0 : F) 1 ↦ TangentSpace ((𝓡 p).prod (𝓡 q)) z) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := (𝓡 p).prod (𝓡 q)) (n := ∞)
  rw [isStationary_immersionMeasure_iff_isMinimalImmersion _ (contMDiff_sphereProdMap hab)
    (fun z v w ↦ (inner_mfderiv_sphereProdMap hab ha hb z v w).trans
      (g.inner_riemannianBundle z v w).symm)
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

/-- **A Riemannian manifold is a minimal submanifold of itself**: it has no normal directions. -/
theorem isMinimalImmersion_id : IsMinimalImmersion J (leviCivitaConnection J N) id := by
  refine isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (isLeviCivitaConnection_leviCivitaConnection J) contMDiff_id
    (fun x v w ↦ by simp [mfderiv_id]) fun x ↦
      ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have h := mem_orthogonalNormalSpace_iff.1 (immersionSecondFundamentalFormAt_mem
    (I := J) (cov := leviCivitaConnection J N) (f := id) (x := x) v w)
      (immersionSecondFundamentalFormAt (I := J) (leviCivitaConnection J N) id x v w)
  rw [mfderiv_id] at h
  exact inner_self_eq_zero.1 h

/-- **A Riemannian manifold without boundary is stationary** as a varifold in itself, with any
number of sheets. -/
theorem isStationary_id [J.Boundaryless] [T2Space N] [LindelofSpace N] [MeasurableSpace N]
    [BorelSpace N] [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y)] (m : ℕ) :
    IsStationary J (immersionMeasure J J (isMinimalImmersion_id (J := J) (N := N)).mfderiv_injective
      (riemannianVolume J N) m) :=
  isMinimalImmersion_id.isStationary_immersionMeasure isProperMap_id m

end Whole

end TauCeti.Examples.VarifoldMeanCurvature
