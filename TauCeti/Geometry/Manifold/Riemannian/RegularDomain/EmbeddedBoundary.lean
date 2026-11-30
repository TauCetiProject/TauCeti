/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Outward
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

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
private theorem exists_diffeomorph_regularLevel_zero
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1) :
    letI := regularLevelChartedSpace (fun _ _ ↦ hφ.contMDiffAt.of_le (by simp)) hreg
      (finrank_sub_finrank_real_eq hn)
    ∃ e : M ≃ₘ^∞⟮I, 𝓘(ℝ, Fin n → ℝ)⟯ {y : N // φ y = 0}, ∀ x, (e x : N) = f x := by
  let := regularLevelChartedSpace (fun _ _ ↦ hφ.contMDiffAt.of_le (by simp)) hreg
    (finrank_sub_finrank_real_eq hn)
  have hL : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) J ∞
      (Subtype.val : {y : N // φ y = 0} → N) :=
    isSmoothEmbedding_coe_regularLevel (by simp) (fun _ _ ↦ hφ.contMDiffAt) hreg
      (finrank_sub_finrank_real_eq hn)
  have hrange : range f = range (Subtype.val : {y : N // φ y = 0} → N) :=
    hzero.symm.trans Subtype.range_coe.symm
  exact f.isSmoothEmbedding.exists_diffeomorph_of_range_eq hL hrange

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
  obtain ⟨e, he⟩ := f.exists_diffeomorph_regularLevel_zero hφ hreg hzero hn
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
/-- When a regular defining function has derivative one on a unit normal, its gradient is that
unit normal. The tangent space of the embedded level is the kernel of the differential. -/
theorem mgradient_eq_unitNormal_of_zeroLevel
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) φ 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : mvfderiv J φ (f x) ν = 1) : Manifold.mgradient J φ (f x) = ν := by
  let L := {y : N // φ y = 0}
  let := regularLevelChartedSpace (fun _ _ ↦ hφ.contMDiffAt.of_le (by simp)) hreg
    (finrank_sub_finrank_real_eq hn)
  obtain ⟨e, he⟩ := f.exists_diffeomorph_regularLevel_zero hφ hreg hzero hn
  let ι : L → N := Subtype.val
  have hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) J ∞ ι :=
    isSmoothEmbedding_coe_regularLevel (by simp) (fun _ _ ↦ hφ.contMDiffAt) hreg
      (finrank_sub_finrank_real_eq hn)
  have hdι := hι.contMDiff.mdifferentiableAt (x := e x) (by simp)
  have hde := e.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hcomp : ι ∘ e = f := funext he
  have hort (w : TangentSpace J (f x)) (hw : mvfderiv J φ (f x) w = 0) :
      inner ℝ ν w = 0 := by
    have hker : w ∈ (mvfderiv J φ (e x)).ker := by
      rw [he]
      exact hw
    rw [ker_mvfderiv, ← range_mfderiv_coe_regularLevel
      (fun _ _ ↦ hφ.contMDiffAt.of_le (by simp)) hreg (finrank_sub_finrank_real_eq hn)] at hker
    obtain ⟨v, hv⟩ := hker
    obtain ⟨u, hu⟩ := (e.isInvertible_mfderiv (x := x) (by simp)).surjective v
    have hu' : mfderiv I J f x u = w := by
      rw [← hcomp, mfderiv_comp x hdι hde, ContinuousLinearMap.comp_apply, hu]
      exact hv
    rw [← hu', real_inner_comm]
    exact mem_orthogonalNormalSpace_iff.1 horth u
  symm
  apply Manifold.eq_mgradient_iff.2
  intro w
  let d := mvfderiv J φ (f x)
  have hz : d (w - d w • ν) = 0 := by
    rw [map_sub, map_smul, hderiv, smul_eq_mul, mul_one, sub_self]
  have hi := hort (w - d w • ν) hz
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hν, one_pow, mul_one] at hi
  exact sub_eq_zero.1 hi

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space N] in
/-- On the negative sublevel, the native outward unit normal for the pullback metric is the
chosen positive unit normal, read through the differential of the inclusion. -/
theorem mfderiv_outwardUnitNormal_scalarRegularSublevel_eq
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
/-- On the positive sublevel, the outward unit normal for the pullback metric is the negative
of the chosen normal, read through the differential of the inclusion. -/
theorem mfderiv_outwardUnitNormal_scalarRegularSuperlevel_eq
    (f : SmoothEmbedding I J ∞ M N) {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : IsRegularValue J 𝓘(ℝ, ℝ) (-φ) 0) (hzero : {y | φ y = 0} = range f)
    {n : ℕ} (hn : Module.finrank ℝ V = n + 1)
    (x : M) (ν : TangentSpace J (f x))
    (hν : ‖ν‖ = 1) (horth : ν ∈ orthogonalNormalSpace I J f x)
    (hderiv : mvfderiv J φ (f x) ν = 1)
    (q : letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hreg hn
      (𝓡∂ (n + 1)).boundary {y | -φ y ≤ 0})
    (hq : ((q.val : {y | -φ y ≤ 0}) : N) = f x) :
    letI := scalarRegularSublevelChartedSpace (hφ.neg.of_le (by simp)) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hφ.neg
    letI : RiemannianBundle (fun y : {y | -φ y ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨(scalarRegularSublevelMetric hφ.neg hreg hn).toRiemannianMetric⟩
    mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {y | -φ y ≤ 0} → N) q (outwardUnitNormal q) = -ν := by
  have hz : {y | (-φ) y = 0} = range f := by simpa only [Pi.neg_apply, neg_eq_zero] using hzero
  have hd : mvfderiv J (-φ) (f x) (-ν) = 1 := by
    rw [mvfderiv_neg, neg_apply, map_neg, neg_neg, hderiv]
  exact f.mfderiv_outwardUnitNormal_scalarRegularSublevel_eq hφ.neg hreg hz hn x (-ν)
    (by simpa only [norm_neg] using hν) (Submodule.neg_mem _ horth) hd q hq

end TauCeti.SmoothEmbedding
