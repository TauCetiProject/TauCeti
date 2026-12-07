/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap

/-!
# Local `H^{s,p}` regularity of pseudodifferential operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose,
`T ↦ T ∘ Pᵗ` (`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth
sections (`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`).
This file proves that this action loses `m` orders of local `H^{s,p}` regularity, and no more when
`P` is elliptic, for every real `s` and `1 < p < ∞`:

* `IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` (in the
  namespace `TauCeti.BundleTest`): if a distributional section `u` of `E` is `H^{s,p}` near `x`,
  then `P u` is `H^{s - m,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_of_extendBundleDistributionCLM`
  (**local elliptic regularity**): if `P` is elliptic and `P u` is `H^{s - m,p}` near `x`, then `u`
  is `H^{s,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_extendBundleDistributionCLM_iff`: the
  two together.

The corresponding statements for the transpose action `T ↦ T ∘ P` on functionals on the bundle
tests of `F` are `TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff`.
They transfer to the action on distributional sections as follows. Choose smooth fibre metrics on
`E` and `F` invariant under multiplication by `i` and a Riemannian metric on `M`, with Riemannian
density `ρ`, and let `Q : Γ(F) → Γ(E)` be the formal adjoint of `P`, a classical pseudodifferential
operator of order `m`, elliptic when `P` is
(`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`).
The density transpose of `P` is `Q` read through the bundle isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and
`F` with their dual-density bundles
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`), so
`P u` is the transpose `S ↦ S ∘ Q` applied to `u` read as a functional on the tests of `E`, read
back as a distributional section of `F`. Smooth bundle isomorphisms do not change local `H^{s,p}`
regularity (`TauCeti.BundleTest.isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates and elliptic regularity).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti.BundleTest

/-! ### The action on distributional sections through a formal adjoint -/

section Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}

-- A smooth Riemannian metric on `M` is continuous.
local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

variable (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
  (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
  (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
    (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))

include hgE hgF hPQ in
/-- Under the hypotheses of `densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`,
`P` acts on a distributional section `u` of `E` as follows: read `u` as the functional
`t ↦ u (⟪t, ·⟫ ρ)` on the tests of `E`, transpose it by the formal adjoint `Q`, and read the result
back as a distributional section of `F`. -/
private theorem extendBundleDistributionCLM_eq_localOperatorDualCLM_of_isFormalAdjoint
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap
          (fun x ↦ (dualDensityEquiv gF riemannianDensitySection_ne_zero x).symm.toLinearMap)
          (contMDiff_bundle_symm (dualDensityEquiv gF riemannianDensitySection_ne_zero)
            (contMDiff_dualDensityEquiv gF riemannianDensitySection_ne_zero)))
        (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
        (sectionPseudodifferentialDualCLM Q hQ (localOperatorDualCLM (ContMDiffSection.mapLinearMap
            (fun x ↦ (dualDensityEquiv gE riemannianDensitySection_ne_zero x).toLinearMap)
            (contMDiff_dualDensityEquiv gE riemannianDensitySection_ne_zero))
          (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) u)) := by
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  ext φ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply,
    densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gF hgE hgF hP hQ hPQ,
    localOperatorDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
    localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM, ← mapCLM_eq_localOperatorCLM]
  -- The identification of the tests with the dual-density tests is the bundle map itself.
  have hE (t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M) :
      dualDensityCLE gE hρ t x = dualDensityEquiv gE hρ x (t x) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [dualDensityCLE_apply_apply, dualDensityEquiv_apply_apply]
  have hF (t : BundleTest 𝓘(ℝ, CoordinateSpace n) W F) (x : M) :
      dualDensityCLE gF hρ t x = dualDensityEquiv gF hρ x (t x) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [dualDensityCLE_apply_apply, dualDensityEquiv_apply_apply]
  obtain ⟨w, rfl⟩ := (dualDensityCLE gF hρ).surjective φ
  have hw : mapCLM (fun x ↦ (dualDensityEquiv gF hρ x).symm.toLinearMap)
      (contMDiff_bundle_symm (dualDensityEquiv gF hρ) (contMDiff_dualDensityEquiv gF hρ))
      (dualDensityCLE gF hρ w) = w :=
    BundleTest.ext fun y ↦ by simp [mapCLM_apply, hF]
  rw [hw]
  congr 1
  refine BundleTest.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, hE, mapCLM_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

include hgE hgF hPQ in
/-- Under the hypotheses of `densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`,
a distributional section `u` of `E` is `H^{s,p}` near `x` exactly when `u` read as a functional
`t ↦ u (⟪t, ·⟫ ρ)` on the tests of `E` is, and `P u` is `H^{s,p}` near `x` exactly when the
transpose by the formal adjoint `Q` of that functional is. -/
private theorem isLocallyMemSobolevAt_iff_and_extendBundleDistributionCLM_iff_of_isFormalAdjoint
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
      (∀ u s x, IsLocallyMemSobolevAt s p (e u) x ↔ IsLocallyMemSobolevAt s p u x) ∧
      ∀ u s x, IsLocallyMemSobolevAt s p
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
        IsLocallyMemSobolevAt s p (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  -- The bundle isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` with their dual-density bundles.
  have hϕE := contMDiff_dualDensityEquiv gE hρ
  have hϕF := contMDiff_dualDensityEquiv gF hρ
  refine ⟨_, fun u s x ↦ isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff hϕE
      (contMDiff_bundle_symm (dualDensityEquiv gE hρ) hϕE)
      (fun x v ↦ (dualDensityEquiv gE hρ x).apply_symm_apply v) hp hp_top, fun u s x ↦ ?_⟩
  rw [extendBundleDistributionCLM_eq_localOperatorDualCLM_of_isFormalAdjoint gE gF hgE hgF hP hQ
    hPQ]
  exact isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff
    (contMDiff_bundle_symm (dualDensityEquiv gF hρ) hϕF) hϕF
    (fun x v ↦ (dualDensityEquiv gF hρ x).symm_apply_apply v) hp hp_top

end Riemannian

/-! ### The general case -/

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the local `H^{s,p}` scale, the action of `P` on distributional sections of `E` behaves like
the transpose by an operator `Q : Γ(F) → Γ(E)` of the same order, elliptic when `P` is, on
functionals on the tests of `E` corresponding to the distributional sections. -/
private theorem exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      (IsSectionClassicalElliptic m P → IsSectionClassicalElliptic m Q) ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        (∀ u s x, IsLocallyMemSobolevAt s p (e u) x ↔ IsLocallyMemSobolevAt s p u x) ∧
        ∀ u s x, IsLocallyMemSobolevAt s p
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
          IsLocallyMemSobolevAt s p (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : ∀ x, ContinuousConstSMul ℂ (F x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ W F x
    inferInstance
  -- Choose fibre metrics invariant under `i` and a Riemannian metric on `M`.
  obtain ⟨gE, hgE⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  obtain ⟨gF, hgF⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := W) (V := F)
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : RiemannianBundle F := ⟨gF.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle gE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F :=
    Bundle.instIsContMDiffRiemannianBundle gF
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  borelize M
  -- The formal adjoint `Q` of `P`, for the fibre inner products just installed from `gE` and `gF`
  -- and the Riemannian volume.
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume hgE hgF hP
  obtain ⟨e, he, hPe⟩ :=
    isLocallyMemSobolevAt_iff_and_extendBundleDistributionCLM_iff_of_isFormalAdjoint gE gF
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hP hQ hPQ hp hp_top
  exact ⟨Q, hQ, fun h ↦ (isSectionClassicalElliptic_iff_of_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume hgE hgF hP
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 hPQ).2 h, e, he, hPe⟩

/-- **Pseudodifferential operators lose their order on distributional sections.** Let
`1 < p < ∞`. If a distributional section `u` of `E` is `H^{s,p}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `H^{s - m,p}` near
`x`. -/
theorem IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt s p u x) :
    IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x := by
  obtain ⟨Q, hQ, -, e, he, hPe⟩ := exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    hP hp hp_top
  exact (hPe u (s - m) x).2 (((he u s x).2 h).sectionPseudodifferentialDualCLM hQ hp hp_top)

end TauCeti.BundleTest

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local elliptic regularity of distributional sections.** On a σ-compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`,
and let `1 < p < ∞`. If the image `P u` of a distributional section `u` of `E` is `H^{s - m,p}`
near a point `x`, then `u` is `H^{s,p}` near `x`. -/
theorem isLocallyMemSobolevAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyMemSobolevAt s p u x := by
  obtain ⟨Q, hQ, hQe, e, he, hPu⟩ := exists_isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    hP hp hp_top
  exact (he u s x).1 ((hQe hPe).isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM hQ hp
    hp_top ((hPu u (s - m) x).1 h))

/-- **Elliptic operators lose exactly their order on distributional sections.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `1 < p < ∞`. A distributional section `u` of `E` is `H^{s,p}` near
`x` exactly when `P u` is `H^{s - m,p}` near `x`. -/
theorem isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyMemSobolevAt (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
      IsLocallyMemSobolevAt s p u x :=
  ⟨hPe.isLocallyMemSobolevAt_of_extendBundleDistributionCLM hP hp hp_top,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top⟩

end TauCeti.IsSectionClassicalElliptic
