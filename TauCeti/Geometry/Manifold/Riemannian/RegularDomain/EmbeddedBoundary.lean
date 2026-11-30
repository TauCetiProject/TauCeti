/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Embedding
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Outward

/-!
# Boundary atlas and outward normals of an embedded regular level

Let `a` be a regular value of a `C¹` function `φ` that is `C^m`, with `1 ≤ m`, at every point of
the level `{φ = a}`. A `C^m` embedding onto that level is a `C^m` diffeomorphism onto the native
boundary of the regular sublevel `{φ ≤ a}`.

If the tangent image of a map at `x` is the kernel of `dφ` at its image point, a unit vector `ν`
orthogonal to that tangent image satisfies `grad φ = dφ(ν) • ν` there. So for a smooth `φ` and a
unit vector `ν` orthogonal to an embedded level with `dφ(ν) > 0`, the differential of inclusion
sends the native outward unit normal of the sublevel `{φ ≤ a}` to `ν`, and that of the superlevel
`{-φ ≤ -a}` to `-ν`.

The regular sublevel construction uses J. M. Lee, *Introduction to Smooth Manifolds*,
2nd ed., Proposition 5.47. See also J. M. Lee, *Introduction to Riemannian Manifolds*,
2nd ed., Chapter 2, for the outward unit normal.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [J.Boundaryless]

/-- Let `a` be a regular value of a `C¹` function `φ` that is `C^m`, with `1 ≤ m`, at every point
of the level `{φ = a}`. If that level is the image of a `C^m` embedding `f`, the regular-sublevel
boundary atlas makes `f` a `C^m` diffeomorphism onto the boundary of `{φ ≤ a}`. -/
theorem SmoothEmbedding.exists_diffeomorph_scalarRegularSublevelBoundary {m : ℕ∞ω}
    [IsManifold J m N] (f : SmoothEmbedding I J m M N) (hm : 1 ≤ m) {φ : N → ℝ} {a : ℝ}
    (hφ : ContMDiff J 𝓘(ℝ, ℝ) 1 φ) (hφm : ∀ y, φ y = a → ContMDiffAt J 𝓘(ℝ, ℝ) m φ y)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ a) (hlevel : {y | φ y = a} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1) :
    letI := scalarRegularSublevelChartedSpace hφ hreg hn
    ∃ e : M ≃ₘ^m⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
        (𝓡∂ (n + 1)).boundary {y | φ y ≤ a},
      ∀ x, (((e x : {y | φ y ≤ a}) : N)) = f x := by
  have : IsManifold J 1 N := IsManifold.of_le hm
  let := scalarRegularSublevelChartedSpace hφ hreg hn
  let := regularLevelChartedSpace (fun _ _ ↦ hφ.contMDiffAt) hreg (finrank_sub_finrank_real_eq hn)
  obtain ⟨e, he⟩ := f.exists_diffeomorph_regularLevel hm hφm hreg hlevel
    (finrank_sub_finrank_real_eq hn)
  refine ⟨e.trans (scalarRegularSublevelBoundaryDiffeomorph hφ hreg hn m).symm, fun x ↦ ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply,
    coe_scalarRegularSublevelBoundaryDiffeomorph_symm_apply, he x]

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

omit [J.Boundaryless] in
/-- If the tangent image of a map `f` at `x` is the kernel of the differential of `φ` at `f x`, then
for a unit vector `ν` at `f x` orthogonal to that tangent image, the gradient of `φ` at `f x` is
`dφ(ν) • ν`. -/
theorem mgradient_eq_mvfderiv_smul_of_range_mfderiv_eq_ker [IsManifold J 1 N] {f : M → N}
    {φ : N → ℝ} {x : M} (hker : (mfderiv I J f x).range = (mfderiv J 𝓘(ℝ, ℝ) φ (f x)).ker)
    {ν : TangentSpace J (f x)} (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x) :
    Manifold.mgradient J φ (f x) = mvfderiv J φ (f x) ν • ν := by
  refine (Manifold.eq_mgradient_iff.2 fun w ↦ ?_).symm
  rw [← ker_mvfderiv] at hker
  set d := mvfderiv J φ (f x)
  -- `dφ(ν) • w - dφ(w) • ν` is tangent to the level, so it is orthogonal to `ν`.
  have hz : d ν • w - d w • ν ∈ d.ker := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul]
    ring
  rw [← hker] at hz
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hz
  have h0 := mem_orthogonalNormalSpace_iff.1 horth u
  rw [ContinuousLinearMap.coe_coe] at hu
  rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hν, sub_eq_zero] at h0
  rw [real_inner_smul_left, real_inner_comm, h0, one_pow, mul_one]

variable [IsManifold J ∞ N] [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- Let `a` be a regular value of a smooth `φ`, whose level `{φ = a}` is the image of a `C¹`
embedding `f`. Let `ν` be a unit vector at `f x` orthogonal to the image of the differential of `f`
with `dφ(ν) > 0`. At the boundary point of the sublevel `{φ ≤ a}` over `f x`, the differential of
the inclusion sends the native outward unit normal for the pullback metric to `ν`. -/
theorem SmoothEmbedding.mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel_eq
    (f : SmoothEmbedding I J 1 M N) {φ : N → ℝ} {a : ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ a) (hlevel : {y | φ y = a} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : 0 < mvfderiv J φ (f x) ν)
    (q : letI := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
      (𝓡∂ (n + 1)).boundary {y | φ y ≤ a})
    (hq : ((q.val : {y | φ y ≤ a}) : N) = f x) :
    letI := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hφ
    letI : RiemannianBundle (fun y : {y | φ y ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨(scalarRegularSublevelMetric hφ hreg hn).toRiemannianMetric⟩
    mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {y | φ y ≤ a} → N) q (outwardUnitNormal q) = ν := by
  let := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hφ
  let : RiemannianBundle (fun y : {y | φ y ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    ⟨(scalarRegularSublevelMetric hφ hreg hn).toRiemannianMetric⟩
  have hker := f.range_mfderiv_eq_ker_mfderiv_of_regularLevel le_rfl
    (fun _ _ ↦ (hφ.of_le (by simp)).contMDiffAt) hreg hlevel x
  rw [mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel hφ hreg hn q, hq,
    mgradient_eq_mvfderiv_smul_of_range_mfderiv_eq_ker hker hν horth,
    NormedSpace.normalize_smul_of_pos hderiv, NormedSpace.normalize_eq_self_of_norm_eq_one hν]

/-- Let `a` be a regular value of a smooth `φ`, whose level `{φ = a}` is the image of a `C¹`
embedding `f`. Let `ν` be a unit vector at `f x` orthogonal to the image of the differential of `f`
with `dφ(ν) > 0`, for the original `φ`. Present the superlevel `{φ ≥ a}` as the sublevel
`{-φ ≤ -a}`. At its boundary point over `f x`, the differential of the inclusion sends the native
outward unit normal for the pullback metric to `-ν`. -/
theorem SmoothEmbedding.mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSuperlevel_eq
    (f : SmoothEmbedding I J 1 M N) {φ : N → ℝ} {a : ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ a) (hlevel : {y | φ y = a} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : 0 < mvfderiv J φ (f x) ν)
    (q : let hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) (-a) :=
        isRegularValue_neg_iff.mpr (by rwa [neg_neg])
      letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hneg hn
      (𝓡∂ (n + 1)).boundary {y | -φ y ≤ -a})
    (hq : ((q.val : {y | -φ y ≤ -a}) : N) = f x) :
    let hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) (-a) :=
      isRegularValue_neg_iff.mpr (by rwa [neg_neg])
    letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hneg hn
    haveI := isManifold_scalarRegularSublevel hneg hn ENat.LEInfty.out hφ.neg
    letI : RiemannianBundle (fun y : {y | -φ y ≤ -a} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨(scalarRegularSublevelMetric hφ.neg hneg hn).toRiemannianMetric⟩
    mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {y | -φ y ≤ -a} → N) q (outwardUnitNormal q) = -ν := by
  have hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) (-a) :=
    isRegularValue_neg_iff.mpr (by rwa [neg_neg])
  have hz : {y | (-φ) y = -a} = range f := by simpa only [Pi.neg_apply, neg_inj] using hlevel
  have hd : 0 < mvfderiv J (-φ) (f x) (-ν) := by
    rwa [mvfderiv_neg, neg_apply, map_neg, neg_neg]
  exact f.mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel_eq hφ.neg hneg hz hn x (-ν)
    (by simpa only [norm_neg] using hν) (Submodule.neg_mem _ horth) hd q hq

end TauCeti
