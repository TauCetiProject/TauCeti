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

An embedding onto a smooth regular level is a diffeomorphism onto the native boundary of
the corresponding regular sublevel. If a chosen unit normal differentiates the defining
function to one, that normal is the ambient gradient. It agrees with the native outward
unit normal for the sublevel after applying the differential of inclusion. For the
superlevel, the outward unit normal has the opposite sign.

The regular sublevel construction uses J. M. Lee, *Introduction to Smooth Manifolds*,
2nd ed., Proposition 5.47. See also J. M. Lee, *Introduction to Riemannian Manifolds*,
2nd ed., Chapter 2, for the outward unit normal.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] in
/-- If the zero level of a smooth regular function is the image of an embedding, the
regular-sublevel boundary atlas makes the embedding a diffeomorphism onto that boundary. -/
theorem exists_diffeomorph_scalarRegularSublevelBoundary
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1) :
    letI := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
    ∃ e : M ≃ₘ^∞⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
        (𝓡∂ (n + 1)).boundary {y | φ y ≤ 0},
      ∀ x, (((e x : {y | φ y ≤ 0}) : N)) = f x := by
  have h₁ : (1 : ℕ∞ω) ≤ ∞ := by simp
  let hf₁ := hφ.of_le h₁
  let := scalarRegularSublevelChartedSpace hf₁ hreg hn
  let := regularLevelChartedSpace (fun _ _ ↦ hf₁.contMDiffAt) hreg (finrank_sub_finrank_real_eq hn)
  obtain ⟨e, he⟩ := f.exists_diffeomorph_regularLevel (by simp)
    (fun _ _ ↦ hφ.contMDiffAt) hreg hzero (finrank_sub_finrank_real_eq hn)
  let b := scalarRegularSublevelBoundaryDiffeomorph hf₁ hreg hn ∞
  refine ⟨e.trans b.symm, fun x ↦ ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply]
  have hb := toHomeomorph_scalarRegularSublevelBoundaryDiffeomorph hf₁ hreg hn ∞
  have hb' := congrArg (fun e' ↦ e'.symm (e x)) hb
  exact (congrArg (fun q : (𝓡∂ (n + 1)).boundary {y | φ y ≤ 0} ↦ (q.val : N)) hb').trans
    ((coe_scalarRegularSublevelBoundaryHomeomorph_symm_apply hf₁ hreg hn _).trans (he x))

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- If the zero level of a regular defining function is the image of the embedding and the
derivative on a unit vector orthogonal to the embedding is one, the gradient is that vector. -/
theorem mgradient_eq_unitNormal_of_zeroLevel
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : mvfderiv J φ (f x) ν = 1) : Manifold.mgradient J φ (f x) = ν := by
  have hker := f.range_mfderiv_eq_ker_mfderiv_of_regularLevel (by simp)
    (fun _ _ ↦ hφ.contMDiffAt) hreg hzero (finrank_sub_finrank_real_eq hn) x
  rw [← ker_mvfderiv] at hker
  have hort (w : TangentSpace J (f x)) (hw : mvfderiv J φ (f x) w = 0) :
      inner ℝ ν w = 0 := by
    have hwker : w ∈ (mvfderiv J φ (f x)).ker := LinearMap.mem_ker.mpr hw
    rw [← hker] at hwker
    obtain ⟨u, rfl⟩ := hwker
    rw [real_inner_comm]
    exact mem_orthogonalNormalSpace_iff.1 horth u
  symm
  apply Manifold.eq_mgradient_iff.2
  intro w
  let d := mvfderiv J φ (f x)
  have hd : d ν = 1 := hderiv
  have hz : d (w - d w • ν) = 0 := by
    simp only [map_sub, map_smul, hd, smul_eq_mul, mul_one, sub_self]
  have hi : inner ℝ ν w = d w := by
    simpa [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, sub_eq_zero]
      using hort (w - d w • ν) hz
  exact hi

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] in
/-- On the sublevel `{φ ≤ 0}`, the native outward unit normal for the pullback metric is the
chosen positive unit normal, read through the differential of the inclusion. -/
theorem mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel_eq
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : mvfderiv J φ (f x) ν = 1)
    (q : letI := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
      (𝓡∂ (n + 1)).boundary {y | φ y ≤ 0})
    (hq : ((q.val : {y | φ y ≤ 0}) : N) = f x) :
    letI := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hφ
    letI : RiemannianBundle (fun y : {y | φ y ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨(scalarRegularSublevelMetric hφ hreg hn).toRiemannianMetric⟩
    mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {y | φ y ≤ 0} → N) q (outwardUnitNormal q) = ν := by
  let := scalarRegularSublevelChartedSpace (hφ.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hφ
  let : RiemannianBundle (fun y : {y | φ y ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    ⟨(scalarRegularSublevelMetric hφ hreg hn).toRiemannianMetric⟩
  have hg := f.mgradient_eq_unitNormal_of_zeroLevel hφ hreg hzero hn x ν hν horth hderiv
  rw [mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel hφ hreg hn q, hq, hg]
  simp [NormedSpace.normalize, hν]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] in
/-- On the superlevel `{φ ≥ 0}`, the outward unit normal for the pullback metric is the negative
of the chosen normal, read through the differential of the inclusion. -/
theorem mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSuperlevel_eq
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : mvfderiv J φ (f x) ν = 1)
    (q : let hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) 0 :=
        isRegularValue_neg_iff.mpr (by simpa using hreg)
      letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hneg hn
      (𝓡∂ (n + 1)).boundary {y | -φ y ≤ 0})
    (hq : ((q.val : {y | -φ y ≤ 0}) : N) = f x) :
    let hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) 0 :=
      isRegularValue_neg_iff.mpr (by simpa using hreg)
    letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hneg hn
    haveI := isManifold_scalarRegularSublevel hneg hn ENat.LEInfty.out hφ.neg
    letI : RiemannianBundle (fun y : {y | -φ y ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨(scalarRegularSublevelMetric hφ.neg hneg hn).toRiemannianMetric⟩
    mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {y | -φ y ≤ 0} → N) q (outwardUnitNormal q) = -ν := by
  have hneg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) 0 :=
    isRegularValue_neg_iff.mpr (by simpa using hreg)
  have hz : {y | (-φ) y = 0} = range f := by simpa only [Pi.neg_apply, neg_eq_zero] using hzero
  have hd : mvfderiv J (-φ) (f x) (-ν) = 1 := by
    rw [mvfderiv_neg, neg_apply, map_neg, neg_neg, hderiv]
  exact f.mfderiv_subtypeVal_outwardUnitNormal_scalarRegularSublevel_eq hφ.neg hneg hz hn x (-ν)
    (by simpa only [norm_neg] using hν) (Submodule.neg_mem _ horth) hd q hq

end TauCeti.SmoothEmbedding
