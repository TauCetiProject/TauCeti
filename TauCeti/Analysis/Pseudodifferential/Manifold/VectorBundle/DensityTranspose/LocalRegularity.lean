/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap

/-!
# Local regularity of pseudodifferential operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose, `u ↦ u ∘ Pᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth sections
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`).

This file reduces every invariant notion of local regularity of `P u`
(`Distribution.IsInvariantLocalRegularity`, read on bundles through
`TauCeti.BundleTest.IsLocallyAt`), such as being `H^{s,p}` or `B^s_{p,q}` near a point, to the same
notion for a transpose `T ↦ T ∘ Q` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) by a
classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of the same order, elliptic when `P` is,
applied to a functional on the tests of `E` with the regularity of `u`
(`TauCeti.BundleTest.exists_isLocallyAt_extendBundleDistributionCLM_iff`). Mapping and elliptic
regularity theorems for the transpose action, such as
`TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM`, thereby transfer to
the action on distributional sections
(`TauCeti.BundleTest.IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyAt_of_extendBundleDistributionCLM`).

## The argument

Choose smooth fibre metrics on `E` and `F` invariant under multiplication by `i` and a Riemannian
metric on `M`, with Riemannian density `ρ`, and let `Q : Γ(F) → Γ(E)` be the formal adjoint of `P`,
a classical pseudodifferential operator of order `m`, elliptic when `P` is
(`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`). The density transpose of `P` is `Q`
read through the bundle isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` with their dual-density bundles
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`), so
`P u` is the transpose `S ↦ S ∘ Q` applied to `u` read as a functional on the tests of `E`, read
back as a distributional section of `F`
(`TauCeti.BundleTest.extendBundleDistributionCLM_eq_localOperatorDualCLM_of_isFormalAdjoint`).
Smooth bundle isomorphisms change no invariant notion of local regularity
(`TauCeti.BundleTest.isLocallyAt_localOperatorDualCLM_mapLinearMap_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
-/

public section

noncomputable section

open Bundle MeasureTheory Distribution
open scoped ContDiff Manifold RealInnerProductSpace CompactConvergenceCLM Distributions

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
for every invariant notion of local regularity `R`, a distributional section `u` of `E` satisfies
`R` near `x` exactly when `u` read as a functional `t ↦ u (⟪t, ·⟫ ρ)` on the tests of `E` does, and
`P u` satisfies `R` near `x` exactly when the transpose by the formal adjoint `Q` of that functional
does. -/
private theorem isLocallyAt_iff_and_extendBundleDistributionCLM_iff_of_isFormalAdjoint :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
      ∀ R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop,
        IsInvariantLocalRegularity R →
        (∀ u x, IsLocallyAt R (e u) x ↔ IsLocallyAt R u x) ∧
        ∀ u x, IsLocallyAt R ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
          IsLocallyAt R (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  -- The bundle isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` with their dual-density bundles.
  have hϕE := contMDiff_dualDensityEquiv gE hρ
  have hϕF := contMDiff_dualDensityEquiv gF hρ
  refine ⟨_, fun R hR ↦ ⟨fun u x ↦ isLocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕE
      (contMDiff_bundle_symm (dualDensityEquiv gE hρ) hϕE)
      (fun x v ↦ (dualDensityEquiv gE hρ x).apply_symm_apply v) hR, fun u x ↦ ?_⟩⟩
  rw [extendBundleDistributionCLM_eq_localOperatorDualCLM_of_isFormalAdjoint gE gF hgE hgF hP hQ
    hPQ]
  exact isLocallyAt_localOperatorDualCLM_mapLinearMap_iff
    (contMDiff_bundle_symm (dualDensityEquiv gF hρ) hϕF) hϕF
    (fun x v ↦ (dualDensityEquiv gF hρ x).symm_apply_apply v) hR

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

/-- **Local regularity of `P u` through a transpose.** For a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` there are a classical pseudodifferential operator
`Q : Γ(F) → Γ(E)` of order `m`, elliptic when `P` is, and a continuous linear map `e` from the
distributional sections of `E` to the functionals on the tests of `E` such that, for every
invariant notion of local regularity `R` and every point `x`, `e u` satisfies `R` near `x` exactly
when `u` does, and `P u` satisfies `R` near `x` exactly when the transpose `e u ∘ Q` does.

Mapping and regularity theorems for the transpose action
`TauCeti.BundleTest.sectionPseudodifferentialDualCLM` therefore hold for the action of `P` on
distributional sections. -/
theorem exists_isLocallyAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      (IsSectionClassicalElliptic m P → IsSectionClassicalElliptic m Q) ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        ∀ R : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) →
            CoordinateSpace n → Prop,
          IsInvariantLocalRegularity R →
          (∀ u x, IsLocallyAt R (e u) x ↔ IsLocallyAt R u x) ∧
          ∀ u x, IsLocallyAt R
              ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
            IsLocallyAt R (sectionPseudodifferentialDualCLM Q hQ (e u)) x := by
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
  obtain ⟨e, he⟩ :=
    isLocallyAt_iff_and_extendBundleDistributionCLM_iff_of_isFormalAdjoint gE gF
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hP hQ hPQ
  exact ⟨Q, hQ, fun h ↦ (isSectionClassicalElliptic_iff_of_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume hgE hgF hP
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 hPQ).2 h, e, he⟩

/-- **Mapping theorems transfer to distributional sections.** Let `R` and `R'` be invariant notions
of local regularity such that, near `x`, the transpose `T ↦ T ∘ Q` by every classical
pseudodifferential operator `Q : Γ(F) → Γ(E)` of order `m` sends `R` to `R'`. If a distributional
section `u` of `E` satisfies `R` near `x`, then `P u` satisfies `R'` near `x`. -/
theorem IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {R R' : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : IsInvariantLocalRegularity R) (hR' : IsInvariantLocalRegularity R') {x : M}
    (hRR' : ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) T,
      IsLocallyAt R T x → IsLocallyAt R' (sectionPseudodifferentialDualCLM Q hQ T) x)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (h : IsLocallyAt R u x) :
    IsLocallyAt R' ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x := by
  obtain ⟨Q, hQ, -, e, he⟩ := exists_isLocallyAt_extendBundleDistributionCLM_iff hP
  exact ((he R' hR').2 u x).2 (hRR' Q hQ _ (((he R hR).1 u x).2 h))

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

/-- **Elliptic regularity theorems transfer to distributional sections.** Let `P` be elliptic, and
let `R` and `R'` be invariant notions of local regularity such that, near `x`, a functional `T`
satisfies `R` whenever its transpose `T ∘ Q` by an elliptic classical pseudodifferential operator
`Q : Γ(F) → Γ(E)` of order `m` satisfies `R'`. If `P u` satisfies `R'` near `x` for a
distributional section `u` of `E`, then `u` satisfies `R` near `x`. -/
theorem isLocallyAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {R R' : (Ω : TopologicalSpace.Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → Prop}
    (hR : IsInvariantLocalRegularity R) (hR' : IsInvariantLocalRegularity R') {x : M}
    (hRR' : ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m), IsSectionClassicalElliptic m Q →
      ∀ T, IsLocallyAt R' (sectionPseudodifferentialDualCLM Q hQ T) x → IsLocallyAt R T x)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    (h : IsLocallyAt R' ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyAt R u x := by
  obtain ⟨Q, hQ, hQe, e, he⟩ := exists_isLocallyAt_extendBundleDistributionCLM_iff hP
  exact ((he R hR).1 u x).1 (hRR' Q hQ (hQe hPe) _ (((he R' hR').2 u x).1 h))

end TauCeti.IsSectionClassicalElliptic
