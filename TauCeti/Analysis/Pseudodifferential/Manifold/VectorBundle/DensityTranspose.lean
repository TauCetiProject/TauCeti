/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# Density transposes of pseudodifferential operators between bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E` and `F` be smooth complex vector
bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`). It acts on the
bundle tests (`TauCeti.BundleTest.sectionPseudodifferentialCLM`). The distributional sections of
`E` (`TauCeti.BundleDistribution`) are the functionals on the tests of the dual-density bundle
`Hom(E, |Λ|)`, where `|Λ|` is the density line of `M`, and `P` acts on them through its **density
transpose** `Pᵗ : Γ_c(Hom(F, |Λ|)) → Γ_c(Hom(E, |Λ|))`, the continuous linear map with

`∫ φ (P u) = ∫ (Pᵗ φ) (u)`

for every dual-density test `φ` of `F` (`ContinuousLinearMap.IsDensityTranspose`). The integrals are
integrals of densities, with no choice of measure or metric.

This file proves that `P` has a density transpose
(`TauCeti.BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM`), and that
the identity holds for every smooth section `u` of `E`, compactly supported or not
(`TauCeti.BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply`). So the
action `T ↦ T ∘ Pᵗ` of `P` on distributional sections
(`ContinuousLinearMap.extendBundleDistributionCLM`) extends `P` from smooth sections
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`), and it
is compatible with composition
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp`). The Schwartz
kernel of `Pᵗ` is the Schwartz kernel of `P` with its two variables swapped
(`TauCeti.BundleTest.sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM`).

## The construction

Choose smooth fibre metrics on `E` and `F` invariant under multiplication by `i`, the real parts of
Hermitian metrics (`TauCeti.exists_contMDiffRiemannianMetric_inner_smul_I`), and a smooth
Riemannian metric on `M` (`TauCeti.of_forall_riemannianBundle`), with Riemannian density `ρ` and
volume `dV`. These choices enter only the construction, not the statements. The fibre isomorphism
`v ↦ ⟪v, ·⟫ ρ` of `E` onto `Hom(E, |Λ|)` (`TauCeti.dualDensityEquiv`) acts on tests, and so does
its inverse. Let `Q : Γ(F) → Γ(E)` be the
formal adjoint of `P` for the fibre inner products and `dV`, a classical pseudodifferential
operator of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). Writing a
dual-density test of `F` as `φ = ⟪w, ·⟫ ρ` with `w` a test of `F`,

`∫ φ (P u) = ∫ ⟪w, P u⟫ dV = ∫ ⟪Q w, u⟫ dV = ∫ (⟪Q w, ·⟫ ρ) (u)`,

since integrating against `dV` is integrating the density `ρ`
(`TauCeti.integral_riemannianVolume_eq_integralDensity`). So `φ ↦ ⟪Q w, ·⟫ ρ` is a density
transpose of `P`; it is the only one (`ContinuousLinearMap.IsDensityTranspose.unique`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (distributional sections of vector
  bundles, and the transpose of an operator acting on them).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their adjoints and their action
  on distributional sections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti.BundleTest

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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-! ### Reading tests as dual-density tests through a fibre metric -/

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

variable (M E) in
/-- The tests of `E` read as dual-density tests through the fibre metric and the Riemannian
density `ρ`: `s ↦ ⟪s, ·⟫ ρ`. -/
private def innerDensityCLM :
    BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L[ℝ] DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E :=
  mapCLM (fun x ↦ (dualDensityEquiv (IsContMDiffRiemannianBundle.contMDiffRiemannianMetric
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E))
      (riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)) x).toLinearMap)
    (contMDiff_dualDensityEquiv _ _)

omit [T2Space M] [SigmaCompactSpace M] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ V E] in
private theorem innerDensityCLM_apply_apply (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M)
    (v : E x) :
    innerDensityCLM M E s x v =
      ⟪s x, v⟫ • riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x := by
  simp [innerDensityCLM]

variable (M E) in
/-- The inverse reading: a dual-density test `φ` of `E` is `⟪s, ·⟫ ρ` for the test `s` it is sent
to. -/
private def innerDensitySymmCLM :
    DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) V E :=
  mapCLM (fun x ↦ (dualDensityEquiv (IsContMDiffRiemannianBundle.contMDiffRiemannianMetric
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E))
      (riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M))
      x).symm.toLinearMap)
    (contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv _ _))

omit [T2Space M] [SigmaCompactSpace M] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ V E] in
private theorem inner_innerDensitySymmCLM_apply_smul
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) (x : M) (v : E x) :
    ⟪innerDensitySymmCLM M E φ x, v⟫ • riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x =
      φ x v := by
  simpa [innerDensitySymmCLM] using inner_dualDensityEquiv_symm_apply_smul
    (IsContMDiffRiemannianBundle.contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (F := V) (V := E))
    (riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)) x (φ x) v

variable [MeasurableSpace M] [BorelSpace M]

/-- **A density transpose from a formal adjoint.** If `Q : Γ(F) → Γ(E)` is a classical
pseudodifferential operator and a formal adjoint of `P` for the fibre inner products and the
Riemannian volume, then `φ ↦ ⟪Q w, ·⟫ ρ`, for `φ = ⟪w, ·⟫ ρ`, satisfies
`∫ φ (P u) = ∫ (⟪Q w, ·⟫ ρ) (u)` for every smooth section `u` of `E`. -/
private theorem integralDensity_apply_eq_of_isFormalAdjoint {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    integralDensity (fun x ↦ φ x (P u x)) = integralDensity fun x ↦
      innerDensityCLM M E (sectionPseudodifferentialCLM Q hQ (innerDensitySymmCLM M F φ)) x
        (u x) := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  -- Write `φ = ⟪w, ·⟫ ρ` for a test `w` of `F`, and let `q = Q w`, again a test.
  set w := innerDensitySymmCLM M F φ
  set q := sectionPseudodifferentialCLM Q hQ w
  set w' := ((ofCompactlySupported _ W F).symm w).val
  set q' := ((ofCompactlySupported _ V E).symm q).val
  have hw' : IsCompact w'.tsupport :=
    ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ W F).symm w).property
  have hq' : IsCompact q'.tsupport :=
    ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ V E).symm q).property
  have hq (x : M) : q' x = Q w' x := sectionPseudodifferentialCLM_apply hQ w x
  calc integralDensity (fun x ↦ φ x (P u x))
      = integralDensity (fun x ↦ ⟪w' x, P u x⟫ •
          riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x) := by
        congr 1
        funext x
        exact (inner_innerDensitySymmCLM_apply_smul φ x (P u x)).symm
    _ = ∫ x, ⟪w' x, P u x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integralDensity_inner_smul_riemannianDensitySection (.inl hw')
    _ = ∫ x, ⟪P u x, w' x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    _ = ∫ x, ⟪u x, Q w' x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        hPQ.integral_inner_eq (s := u) (t := w') (.inr hw')
    _ = ∫ x, ⟪q' x, u x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hq, real_inner_comm])
    _ = integralDensity (fun x ↦ ⟪q' x, u x⟫ •
          riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x) :=
        (integralDensity_inner_smul_riemannianDensitySection (.inl hq')).symm
    _ = _ := by
        congr 1
        funext x
        exact (innerDensityCLM_apply_apply q x (u x)).symm

end Riemannian

/-! ### Existence of density transposes, for bundles with fibre metrics -/

/-- For bundles whose fibre inner products are invariant under `i`, every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` has a density transpose
`B : Γ_c(Hom(F, |Λ|)) → Γ_c(Hom(E, |Λ|))`, with `∫ φ (P u) = ∫ (B φ) (u)` for every dual-density
test `φ` of `F` and every smooth section `u` of `E`. -/
private theorem exists_forall_integralDensity_apply_eq_of_inner [NeZero n]
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
        DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      ∀ φ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        integralDensity (fun x ↦ φ x (P u x)) = integralDensity fun x ↦ B φ x (u x) := by
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  borelize M
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume hE hF hP
  exact ⟨(innerDensityCLM M E).comp ((sectionPseudodifferentialCLM Q hQ).comp
    (innerDensitySymmCLM M F)), integralDensity_apply_eq_of_isFormalAdjoint hQ hPQ⟩

end TauCeti.BundleTest

/-! ### Density transposes of pseudodifferential operators -/

namespace TauCeti.BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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

/-- **Density transposes of pseudodifferential operators between bundles.** On a σ-compact
manifold of positive dimension, every classical pseudodifferential operator `P : Γ(E) → Γ(F)` has
a density transpose `B : Γ_c(Hom(F, |Λ|)) → Γ_c(Hom(E, |Λ|))`, with `∫ φ (P u) = ∫ (B φ) (u)` for
every dual-density test `φ` of `F` and every smooth section `u` of `E`, compactly supported or not.
The proof installs smooth fibre metrics invariant under `i`. -/
private theorem exists_forall_integralDensity_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
        DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      ∀ φ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        integralDensity (fun x ↦ φ x (P u x)) = integralDensity fun x ↦ B φ x (u x) := by
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : ∀ x, ContinuousConstSMul ℂ (F x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ W F x
    inferInstance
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
  exact exists_forall_integralDensity_apply_eq_of_inner hgE hgF hP

/-- **Pseudodifferential operators between bundles have density transposes.** On a σ-compact
manifold of positive dimension, the action on bundle tests of a classical pseudodifferential
operator `P : Γ(E) → Γ(F)` has a density transpose: `∫ φ (P u) = ∫ (Pᵗ φ) (u)` for every
dual-density test `φ` of `F` and test `u` of `E`, for `Pᵗ` its density transpose
`ContinuousLinearMap.densityTranspose`. -/
theorem isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).IsDensityTranspose
      (sectionPseudodifferentialCLM P hP).densityTranspose := by
  obtain ⟨B, hB⟩ := exists_forall_integralDensity_apply_eq hP
  refine ContinuousLinearMap.IsDensityTranspose.isDensityTranspose_densityTranspose (B := B)
    (ContinuousLinearMap.isDensityTranspose_iff.2 fun φ u ↦ ?_)
  simpa only [sectionPseudodifferentialCLM_apply] using
    hB φ ((ofCompactlySupported _ V E).symm u).val

/-- **The density transpose identity on all smooth sections.** On a σ-compact manifold of positive
dimension, the density transpose `Pᵗ` of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` satisfies `∫ (Pᵗ φ) (u) = ∫ φ (P u)` for every dual-density test `φ` of `F` and
every smooth section `u` of `E`, compactly supported or not. -/
theorem integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    integralDensity (fun x ↦ (sectionPseudodifferentialCLM P hP).densityTranspose φ x (u x)) =
      integralDensity fun x ↦ φ x (P u x) := by
  obtain ⟨B, hB⟩ := exists_forall_integralDensity_apply_eq hP
  have hPB : (sectionPseudodifferentialCLM P hP).IsDensityTranspose B :=
    ContinuousLinearMap.isDensityTranspose_iff.2 fun φ u ↦ by
      simpa only [sectionPseudodifferentialCLM_apply] using
        hB φ ((ofCompactlySupported _ V E).symm u).val
  rw [hPB.densityTranspose_eq]
  exact (hB φ u).symm

/-- **Pseudodifferential operators act on distributional sections.** On a σ-compact manifold of
positive dimension, the action `T ↦ T ∘ Pᵗ` of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` on distributional sections
(`ContinuousLinearMap.extendBundleDistributionCLM`) extends `P`: it sends the distributional
section of a smooth section `u` of `E`, compactly supported or not, to that of `P u`. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (BundleDistribution.ofSection _ V (⇑u)) =
      BundleDistribution.ofSection _ W (⇑(P u)) := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply]
  exact (BundleDistribution.ofSection_apply
    (u.contMDiff.continuous.locallyIntegrableSection _) _).trans
      ((integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply hP φ u).trans
        (BundleDistribution.ofSection_apply
          ((P u).contMDiff.continuous.locallyIntegrableSection _) φ).symm)

/-- **The action on distributional sections of a composite** of classical pseudodifferential
operators `P : Γ(E) → Γ(F)` and `R : Γ(F) → Γ(G)` is the composite of their actions. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [∀ x, IsTopologicalAddGroup (G x)]
    [∀ x, ContinuousSMul ℝ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] {m' : ℝ}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRP : R ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m) :=
      comp_mem_sectionClassicalPseudodifferentialOperators (P := P) (R := R) hR hP) :
    (sectionPseudodifferentialCLM (R ∘ₗ P) hRP).extendBundleDistributionCLM =
      (sectionPseudodifferentialCLM R hR).extendBundleDistributionCLM.comp
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM := by
  rw [sectionPseudodifferentialCLM_comp hR hP hRP]
  exact ContinuousLinearMap.extendBundleDistributionCLM_comp
    (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hR)
    (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP)

/-- **The kernel of the density transpose is the transposed kernel.** On a σ-compact manifold of
positive dimension, the Schwartz kernel of the density transpose `Pᵗ` of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)`, read through evaluation
`E ≅ Hom(Hom(E, |Λ|), |Λ|)` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), is the Schwartz kernel of `P`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel`) with its two variables swapped
(`TauCeti.BundleTest.transposeKernel`). -/
theorem sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∀ Φ, (sectionPseudodifferentialCLM P hP).densityTranspose.sectionSchwartzKernel Φ =
      transposeKernel (sectionPseudodifferentialKernel hP)
        (doubleDualExternalTensorEquiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) V E
          (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) Φ) := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]
  exact ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel _ _
    (ContinuousLinearMap.isDensityTranspose_iff.1
      (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP))

end TauCeti.BundleTest
