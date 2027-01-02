/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.PairingDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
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

`∫ (Pᵗ φ) (u) = ∫ φ (P u)`

for every dual-density test `φ` of `F` (`ContinuousLinearMap.IsDensityTranspose`). The integrals are
integrals of densities, with no choice of measure or metric.

This file proves that `P` has a density transpose
(`TauCeti.BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM`), with the
identity for bundle tests `u`
(`TauCeti.BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply`), which
characterizes `Pᵗ` (`TauCeti.BundleTest.eq_densityTranspose_sectionPseudodifferentialCLM_iff`), and
that the identity holds for every smooth section `u` of `E`, compactly supported or not
(`TauCeti.BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply_section`).
So the
action `T ↦ T ∘ Pᵗ` of `P` on distributional sections
(`ContinuousLinearMap.extendBundleDistributionCLM`) extends `P` from smooth sections
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`), and it
is compatible with composition
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp`), so that a left
inverse on smooth sections is a left inverse on distributional sections
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id`), and
with sums and differences of operators of any orders
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_add`,
`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_sub`). The Schwartz
kernel of `Pᵗ` is the Schwartz kernel of `P` with its two variables swapped
(`TauCeti.BundleTest.sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM`).

**Proper support.** Since `P` is properly supported
(`TauCeti.BundleTest.exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset`,
`TauCeti.BundleTest.exists_isCompact_forall_sectionPseudodifferentialCLM_apply_eq_zero`), so is
`Pᵗ`, because density transposition exchanges the two halves of proper support
(`ContinuousLinearMap.IsDensityTranspose.forall_exists_tsupport_subset_iff`,
`ContinuousLinearMap.IsDensityTranspose.forall_exists_apply_eq_zero_iff`). Thus `Pᵗ` sends the
dual-density tests supported in a compact set into a fixed compact set
(`exists_isCompact_forall_tsupport_densityTranspose_sectionPseudodifferentialCLM_subset`),
and its values on a compact set only depend on the test near a fixed compact set
(`exists_isCompact_forall_densityTranspose_sectionPseudodifferentialCLM_apply_eq_zero`).
If `P u` vanishes whenever `u` vanishes near a closed set `K`, then `Pᵗ` has all its outputs
supported in `K` (`tsupport_densityTranspose_sectionPseudodifferentialCLM_subset`).
Consequently the action of `P` on distributional sections sends those of compact support to
distributional sections of compact support
(`TauCeti.BundleTest.isCompact_dsupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM`).

**Transposes for pairings.** The transposes of `P` defined by a measure and fibre pairings, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Transpose`, are read off the density
transpose. Let `βE` pair `E` with a bundle `E'` and `β` pair `F` with `F'`, complex-bilinearly and
smoothly on smooth sections, and let `μ` be the measure of a smooth density `ρ`: `∫ f dμ` is the
integral of the density `f ρ`, as for the Riemannian volume and density
(`TauCeti.integral_riemannianVolume_eq_integralDensity_riemannianDensitySection`). A test `v` of
`F'` gives the dual-density test `w ↦ Re β(w, v) ρ` of `F`
(`TauCeti.BundleTest.pairingDensityCLM` of `TauCeti.rePairingCLM β`), and likewise for `E'` and
`E`. A classical pseudodifferential operator `Q : Γ(F') → Γ(E')` is a transpose of `P`,
`∫ β (P u) v dμ = ∫ βE u (Q v) dμ` for compactly supported `u` and `v`, exactly when `Pᵗ` is `Q`
read through these maps
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_comp_pairingDensityCLM_eq_iff`).
The real parts of the two integrals are the two pairings of dual-density tests with tests, and
the imaginary parts are the real parts for `i v`. Consequently the action of `P` on distributional
sections, with distributional sections of `E` read as functionals on the tests of `E'`, is
`T ↦ T ∘ Q`
(`BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply_pairingDensityCLM`).

## The construction

Choose smooth fibre metrics on `E` and `F` invariant under multiplication by `i`, the real parts of
Hermitian metrics (`TauCeti.exists_contMDiffRiemannianMetric_inner_smul_I`), and a smooth
Riemannian metric on `M` (`TauCeti.of_forall_riemannianBundle`), with Riemannian density `ρ` and
volume `dV`. These choices enter only the construction, not the statements. The fibre isomorphism
`v ↦ ⟪v, ·⟫ ρ` of `E` onto `Hom(E, |Λ|)` (`TauCeti.dualDensityEquiv`) identifies the tests of `E`
with its dual-density tests (`TauCeti.BundleTest.dualDensityCLE`). Let `Q : Γ(F) → Γ(E)` be the
formal adjoint of `P` for the fibre inner products and `dV`, a classical pseudodifferential
operator of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). Writing a
dual-density test of `F` as `φ = ⟪w, ·⟫ ρ` with `w` a test of `F`,

`∫ φ (P u) = ∫ ⟪w, P u⟫ dV = ∫ ⟪Q w, u⟫ dV = ∫ (⟪Q w, ·⟫ ρ) (u)`,

since integrating against `dV` is integrating the density `ρ`
(`TauCeti.integral_riemannianVolume_eq_integralDensity`). So `φ ↦ ⟪Q w, ·⟫ ρ` is a density
transpose of `P`; it is the only one (`ContinuousLinearMap.IsDensityTranspose.unique`), so it is
the density transpose of `P` for every such choice of metrics and formal adjoint
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`).

Consequently `P` acts on a distributional section `u` of `E` as the transpose by `Q` of `u` read
through `v ↦ ⟪v, ·⟫ ρ`, read back as a distributional section of `F`
(`BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`)
and, forgetting the choices, the action on distributional sections is the transpose by a classical
pseudodifferential operator of order `m`, whose principal symbol is bijective exactly where that of
`P` is, read through smooth isomorphisms of `E` and `F` with their dual-density bundles
(`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`). This
transfers regularity statements about transposes `T ↦ T ∘ Q` to the action on distributional
sections. Conversely, once the metrics are fixed, every transpose by a classical
pseudodifferential operator `Q : Γ(F) → Γ(E)`, read through the same isomorphisms, is the action of
a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of the same order, the formal adjoint of
`Q` (`exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq` in
`TauCeti.BundleTest`). This transfers constructions of transposes, such as test operators, to the
action.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (distributional sections of vector
  bundles, and the transpose of an operator acting on them).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their adjoints, their action
  on distributional sections, and properly supported operators).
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

-- A smooth Riemannian metric on `M` is continuous.
local instance [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

variable [MeasurableSpace M] [BorelSpace M]

/-- **A density transpose from a formal adjoint.** Let `gE` and `gF` be smooth fibre metrics given
by the fibre inner products. If `Q : Γ(F) → Γ(E)` is a classical pseudodifferential operator and a
formal adjoint of `P` for the fibre inner products and the Riemannian volume, then
`φ ↦ ⟪Q w, ·⟫ ρ`, for `φ = ⟪w, ·⟫ ρ`, satisfies `∫ φ (P u) = ∫ (⟪Q w, ·⟫ ρ) (u)` for every smooth
section `u` of `E`. -/
private theorem integralDensity_apply_eq_of_isFormalAdjoint
    (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫) {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    integralDensity (fun x ↦ φ x (P u x)) = integralDensity fun x ↦
      dualDensityCLE gE riemannianDensitySection_ne_zero (sectionPseudodifferentialCLM Q hQ
        ((dualDensityCLE gF riemannianDensitySection_ne_zero).symm φ)) x (u x) := by
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  -- Write `φ = ⟪w, ·⟫ ρ` for a test `w` of `F`, and let `q = Q w`, again a test.
  set w := (dualDensityCLE gF riemannianDensitySection_ne_zero).symm φ
  set q := sectionPseudodifferentialCLM Q hQ w
  set w' := ((ofCompactlySupported _ W F).symm w).val
  set q' := ((ofCompactlySupported _ V E).symm q).val
  have hw' : IsCompact w'.tsupport :=
    ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ W F).symm w).property
  have hq (x : M) : q' x = Q w' x := sectionPseudodifferentialCLM_apply hQ w x
  calc integralDensity (fun x ↦ φ x (P u x))
      = ∫ x, ⟪w' x, P u x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
        rw [← (dualDensityCLE gF riemannianDensitySection_ne_zero).apply_symm_apply φ]
        exact integralDensity_dualDensityCLE_riemannianDensitySection gF hgF w (P u)
    _ = ∫ x, ⟪P u x, w' x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    _ = ∫ x, ⟪u x, Q w' x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        hPQ.integral_inner_eq (s := u) (t := w') (.inr hw')
    _ = ∫ x, ⟪q' x, u x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hq, real_inner_comm])
    _ = _ := (integralDensity_dualDensityCLE_riemannianDensitySection gE hgE q u).symm

/-- **The density transpose through a formal adjoint.** Let `gE` and `gF` be smooth fibre metrics
given by the fibre inner products, with Riemannian density `ρ`. If `Q : Γ(F) → Γ(E)` is a
classical pseudodifferential operator and a formal adjoint of `P` for the fibre inner products and
the Riemannian volume, then the density transpose of `P` sends `⟪w, ·⟫ ρ` to `⟪Q w, ·⟫ ρ`: it is
`Q` read through the identifications `v ↦ ⟪v, ·⟫ ρ` of the tests of `E` and `F` with their
dual-density tests (`TauCeti.BundleTest.dualDensityCLE`). -/
theorem densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint
    (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) :
    (sectionPseudodifferentialCLM P hP).densityTranspose =
      (dualDensityCLE gE riemannianDensitySection_ne_zero).toContinuousLinearMap.comp
        ((sectionPseudodifferentialCLM Q hQ).comp
          (dualDensityCLE gF riemannianDensitySection_ne_zero).symm.toContinuousLinearMap) :=
  ContinuousLinearMap.IsDensityTranspose.densityTranspose_eq <|
    ContinuousLinearMap.isDensityTranspose_iff.2 fun φ t ↦ by
      simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, sectionPseudodifferentialCLM_apply] using
        (integralDensity_apply_eq_of_isFormalAdjoint gE gF hgE hgF hQ hPQ φ
          ((ofCompactlySupported _ V E).symm t).val).symm

/-- **The action on distributional sections through a formal adjoint.** Under the hypotheses of
`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`, `P` acts
on a distributional section `u` of `E` as follows: read `u` as the functional `t ↦ u (⟪t, ·⟫ ρ)` on
the tests of `E`, transpose it by the formal adjoint `Q`, and read the result back as a
distributional section of `F`. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint
    (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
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
  obtain ⟨w, rfl⟩ := (dualDensityCLE gF hρ).surjective φ
  have hw : mapCLM (fun x ↦ (dualDensityEquiv gF hρ x).symm.toLinearMap)
      (contMDiff_bundle_symm (dualDensityEquiv gF hρ) (contMDiff_dualDensityEquiv gF hρ))
      (dualDensityCLE gF hρ w) = w :=
    BundleTest.ext fun y ↦ by simp [mapCLM_apply, dualDensityCLE_apply]
  rw [hw]
  congr 1
  refine BundleTest.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, dualDensityCLE_apply, mapCLM_apply,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]

end Riemannian

/-! ### Existence of density transposes, for bundles with fibre metrics -/

/-- For bundles whose fibre inner products are invariant under `i`, every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` has a density transpose
`B : Γ_c(Hom(F, |Λ|)) → Γ_c(Hom(E, |Λ|))`, with `∫ φ (P u) = ∫ (B φ) (u)` for every dual-density
test `φ` of `F` and every smooth section `u` of `E`. -/
private theorem exists_forall_integralDensity_apply_eq_of_inner [NeZero n]
    (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
        DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      ∀ φ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        integralDensity (fun x ↦ φ x (P u x)) = integralDensity fun x ↦ B φ x (u x) := by
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  borelize M
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume hE hF hP
  exact ⟨(dualDensityCLE gE riemannianDensitySection_ne_zero).toContinuousLinearMap.comp
    ((sectionPseudodifferentialCLM Q hQ).comp
      (dualDensityCLE gF riemannianDensitySection_ne_zero).symm.toContinuousLinearMap),
    integralDensity_apply_eq_of_isFormalAdjoint gE gF hgE hgF hQ hPQ⟩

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
private theorem exists_isDensityTranspose_forall_integralDensity_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
        DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      (sectionPseudodifferentialCLM P hP).IsDensityTranspose B ∧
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
  -- The fibre inner products are those of the `RiemannianBundle` instances just installed from
  -- `gE` and `gF`, so `gE.inner x v w = ⟪v, w⟫` holds by definition.
  obtain ⟨B, hB⟩ := exists_forall_integralDensity_apply_eq_of_inner gE gF (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) hgE hgF hP
  refine ⟨B, ContinuousLinearMap.isDensityTranspose_iff.2 fun φ u ↦ ?_, hB⟩
  simpa only [sectionPseudodifferentialCLM_apply] using
    (hB φ ((ofCompactlySupported _ V E).symm u).val).symm

/-- **Pseudodifferential operators between bundles have density transposes.** On a σ-compact
manifold of positive dimension, the action on bundle tests of a classical pseudodifferential
operator `P : Γ(E) → Γ(F)` has a density transpose: `∫ (Pᵗ φ) (u) = ∫ φ (P u)` for every
dual-density test `φ` of `F` and test `u` of `E`, for `Pᵗ` its density transpose
`ContinuousLinearMap.densityTranspose`. -/
theorem isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).IsDensityTranspose
      (sectionPseudodifferentialCLM P hP).densityTranspose := by
  obtain ⟨_, hPB, -⟩ := exists_isDensityTranspose_forall_integralDensity_apply_eq hP
  exact hPB.isDensityTranspose_densityTranspose

/-- **The defining identity of the density transpose**: `P` has a density transpose `Pᵗ`, with
`∫ (Pᵗ φ)(t) = ∫ φ (P t)` for every dual-density test `φ` of `F` and every bundle test `t` of
`E`. -/
@[simp]
theorem integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    integralDensity (fun x ↦ (sectionPseudodifferentialCLM P hP).densityTranspose φ x (t x)) =
      integralDensity (fun x ↦ φ x (sectionPseudodifferentialCLM P hP t x)) :=
  ContinuousLinearMap.isDensityTranspose_iff.1
    (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP) φ t

/-- **The density transpose is characterized by its defining identity**: a continuous linear map
`B` between the dual-density tests is the density transpose of `P` exactly when
`∫ (B φ)(t) = ∫ φ (P t)` for every dual-density test `φ` of `F` and every bundle test `t` of
`E`. -/
theorem eq_densityTranspose_sectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
      DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E} :
    B = (sectionPseudodifferentialCLM P hP).densityTranspose ↔ ∀ φ t,
      integralDensity (fun x ↦ B φ x (t x)) =
        integralDensity (fun x ↦ φ x (sectionPseudodifferentialCLM P hP t x)) :=
  eq_comm.trans <| .trans
    (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP).densityTranspose_eq_iff
    ContinuousLinearMap.isDensityTranspose_iff

/-- **The density transpose identity on all smooth sections.** On a σ-compact manifold of positive
dimension, the density transpose `Pᵗ` of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` satisfies `∫ (Pᵗ φ) (u) = ∫ φ (P u)` for every dual-density test `φ` of `F` and
every smooth section `u` of `E`, compactly supported or not. -/
theorem integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply_section
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    integralDensity (fun x ↦ (sectionPseudodifferentialCLM P hP).densityTranspose φ x (u x)) =
      integralDensity fun x ↦ φ x (P u x) := by
  obtain ⟨B, hPB, hB⟩ := exists_isDensityTranspose_forall_integralDensity_apply_eq hP
  rw [hPB.densityTranspose_eq]
  exact (hB φ u).symm

/-- **Pseudodifferential operators act on distributional sections.** On a σ-compact manifold of
positive dimension, the action `T ↦ T ∘ Pᵗ` of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` on distributional sections
(`ContinuousLinearMap.extendBundleDistributionCLM`) extends `P`: it sends the distributional
section of a smooth section `u` of `E`, compactly supported or not, to that of `P u`. -/
@[simp]
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (BundleDistribution.ofSection _ V (⇑u)) =
      BundleDistribution.ofSection _ W (⇑(P u)) :=
  ContinuousLinearMap.extendBundleDistributionCLM_ofSection_of_integralDensity_eq
    (u.contMDiff.continuous.locallyIntegrableSection _)
    ((P u).contMDiff.continuous.locallyIntegrableSection _)
    (integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply_section hP · u)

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
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hR⟩
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩

/-- **The action on distributional sections of a difference** of classical pseudodifferential
operators `P, P' : Γ(E) → Γ(F)`, of any orders, is the difference of their actions. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_sub {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P - P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    (sectionPseudodifferentialCLM (P - P') hPP').extendBundleDistributionCLM =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM -
        (sectionPseudodifferentialCLM P' hP').extendBundleDistributionCLM := by
  rw [sectionPseudodifferentialCLM_sub hP hP' hPP']
  exact ContinuousLinearMap.extendBundleDistributionCLM_sub
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP'⟩

/-- **The density transpose of a sum** of classical pseudodifferential operators
`P, P' : Γ(E) → Γ(F)`, of any orders, is the sum of their density transposes. -/
theorem densityTranspose_sectionPseudodifferentialCLM_add {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P + P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    (sectionPseudodifferentialCLM (P + P') hPP').densityTranspose =
      (sectionPseudodifferentialCLM P hP).densityTranspose +
        (sectionPseudodifferentialCLM P' hP').densityTranspose := by
  rw [sectionPseudodifferentialCLM_add hP hP' hPP']
  exact ContinuousLinearMap.densityTranspose_add
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP'⟩

/-- **The action on distributional sections of a sum** of classical pseudodifferential operators
`P, P' : Γ(E) → Γ(F)`, of any orders, is the sum of their actions. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_add {m' m'' : ℝ}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hPP' : P + P' ∈ sectionClassicalPseudodifferentialOperators m'') :
    (sectionPseudodifferentialCLM (P + P') hPP').extendBundleDistributionCLM =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM +
        (sectionPseudodifferentialCLM P' hP').extendBundleDistributionCLM := by
  rw [sectionPseudodifferentialCLM_add hP hP' hPP']
  exact ContinuousLinearMap.extendBundleDistributionCLM_add
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩
    ⟨_, isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP'⟩

/-- **The parametrix identity on distributional sections.** For classical pseudodifferential
operators `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)`, the actions on a distributional section `u` of
`E` satisfy `Q (P u) - u = (Q ∘ P - 1) u`. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub {m' r : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hR : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    (sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) - u =
      (sectionPseudodifferentialCLM _ hR).extendBundleDistributionCLM u := by
  rw [extendBundleDistributionCLM_sectionPseudodifferentialCLM_sub
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP)
      id_mem_sectionClassicalPseudodifferentialOperators hR,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hQ hP]
  simp

/-- **Left inverses act as left inverses on distributional sections.** If `Q ∘ P = 1` on smooth
sections, for classical pseudodifferential operators `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` of any
orders, then `Q (P u) = u` for every distributional section `u` of `E`. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id {m' : ℝ}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (hQP : Q ∘ₗ P = LinearMap.id)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    (sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = u := by
  rw [← ContinuousLinearMap.comp_apply,
    ← extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hQ hP]
  have hid : sectionPseudodifferentialCLM (Q ∘ₗ P)
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP) = .id ℝ _ := by
    ext
    simp [hQP]
  rw [hid, ContinuousLinearMap.extendBundleDistributionCLM_id,
    ContinuousLinearMap.id_apply]

/-- **The kernel of the density transpose is the transposed kernel.** On a σ-compact manifold of
positive dimension, the Schwartz kernel of the density transpose `Pᵗ` of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)`, read through evaluation
`E ≅ Hom(Hom(E, |Λ|), |Λ|)` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), is the Schwartz kernel of `P`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel`) with its two variables swapped
(`TauCeti.BundleTest.transposeKernel`). -/
theorem sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (Φ) :
    (sectionPseudodifferentialCLM P hP).densityTranspose.sectionSchwartzKernel Φ =
      transposeKernel (sectionPseudodifferentialKernel hP)
        (doubleDualExternalTensorEquiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) V E
          (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) Φ) := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]
  exact (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP)
    |>.sectionSchwartzKernel_apply_eq_transposeKernel Φ

/-! ### Proper support of the density transpose -/

open Filter Topology in
/-- **The density transpose is supported where the operator reads its input.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator
and `K ⊆ M` closed. If `P u = 0` for every smooth section `u` of `E` vanishing near `K`, then the
density transpose of `P` has all its outputs supported in `K`. -/
theorem tsupport_densityTranspose_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsClosed K)
    (hPK : ∀ u, (∀ᶠ x in 𝓝ˢ K, u x = 0) → P u = 0)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    closure {x | (sectionPseudodifferentialCLM P hP).densityTranspose φ x ≠ 0} ⊆ K := by
  refine (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP).tsupport_apply_subset
    hK (fun t ht ↦ BundleTest.ext fun z ↦ ?_) φ
  -- A test `t` supported off `K` vanishes on the neighbourhood `(closure {t ≠ 0})ᶜ` of `K`.
  rw [sectionPseudodifferentialCLM_apply, hPK _ (Filter.mem_of_superset
    (isClosed_closure.isOpen_compl.mem_nhdsSet.2 (Set.subset_compl_comm.1 ht)) fun y hy ↦ ?_),
    BundleTest.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  by_contra hty
  exact hy (subset_closure hty)

/-- **The density transpose of a pseudodifferential operator has compactly supported outputs.** On
a σ-compact manifold of positive dimension, let `Pᵗ` be the density transpose of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)`. For every compact `K ⊆ M` there is a compact
`K' ⊆ M` containing the supports of the `Pᵗ φ` for all dual-density tests `φ` of `F` supported in
`K`. -/
theorem exists_isCompact_forall_tsupport_densityTranspose_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
      closure {x | φ x ≠ 0} ⊆ K →
        closure {x | (sectionPseudodifferentialCLM P hP).densityTranspose φ x ≠ 0} ⊆ K' :=
  (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP
    |>.forall_exists_tsupport_subset_iff.2
      fun _ ↦ exists_isCompact_forall_sectionPseudodifferentialCLM_apply_eq_zero hP) K hK

open Filter Topology in
/-- **The density transpose of a pseudodifferential operator has finite propagation.** On a
σ-compact manifold of positive dimension, let `Pᵗ` be the density transpose of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)`. For every compact `L ⊆ M` there is a compact
`L' ⊆ M` such that `Pᵗ φ` vanishes on `L` whenever the dual-density test `φ` of `F` vanishes near
`L'`. -/
theorem exists_isCompact_forall_densityTranspose_sectionPseudodifferentialCLM_apply_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {L : Set M} (hL : IsCompact L) :
    ∃ L' : Set M, IsCompact L' ∧ ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
      (∀ᶠ x in 𝓝ˢ L', φ x = 0) →
        ∀ y ∈ L, (sectionPseudodifferentialCLM P hP).densityTranspose φ y = 0 :=
  (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP
    |>.forall_exists_apply_eq_zero_iff.2
      fun _ ↦ exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset hP) L hL

/-- **Pseudodifferential operators preserve compactly supported distributional sections.** On a
σ-compact manifold of positive dimension, the action `T ↦ T ∘ Pᵗ` of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` on distributional sections
(`ContinuousLinearMap.extendBundleDistributionCLM`) sends a distributional section of `E` of
compact support to a distributional section of `F` of compact support. -/
theorem isCompact_dsupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hT : IsCompact (dsupport T)) :
    IsCompact (dsupport ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T)) :=
  (sectionPseudodifferentialCLM P hP).isCompact_dsupport_extendBundleDistributionCLM
    (fun _ ↦ exists_isCompact_forall_densityTranspose_sectionPseudodifferentialCLM_apply_eq_zero hP)
    hT

/-- The fibre metrics, Riemannian density and dual-density isomorphisms behind both
`exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq` and its converse, chosen
once: for these `ϕ` and `ψ`, the formal adjoint of every `P : Γ(E) → Γ(F)` and of every
`Q : Γ(F) → Γ(E)` relates the action on distributional sections to the transpose. -/
private theorem exists_forall_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq :
    ∃ (ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
          TotalSpace.mk' (V →L[ℝ] ℝ)
            (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
            (ϕ p.proj p.snd))
      (ψ : ∀ x, F x ≃L[ℝ] (F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W →L[ℝ] ℝ)) ∞ fun p : TotalSpace W F ↦
          TotalSpace.mk' (W →L[ℝ] ℝ)
            (E := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
            (ψ p.proj p.snd)),
      (∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w)) ∧
      (∀ x v w, ψ x (Complex.I • v) w = -ψ x v (Complex.I • w)) ∧
      let rel := fun (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
          (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) ↦
        (∀ x ξ, Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) ↔
          Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ)) ∧
        ∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
          localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
              (contMDiff_bundle_symm ψ hψ))
            (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
            (sectionPseudodifferentialDualCLM Q hQ (localOperatorDualCLM
              (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
              (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) u))
      (∀ P hP, ∃ Q hQ, rel P hP Q hQ) ∧ ∀ Q hQ, ∃ P hP, rel P hP Q hQ := by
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
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  refine ⟨dualDensityEquiv gE hρ, contMDiff_dualDensityEquiv gE hρ, dualDensityEquiv gF hρ,
    contMDiff_dualDensityEquiv gF hρ, dualDensityEquiv_I_smul_apply gE hgE hρ,
    dualDensityEquiv_I_smul_apply gF hgF hρ, fun P hP ↦ ?_, fun Q hQ ↦ ?_⟩
  · -- The formal adjoint `Q` of `P`, for the fibre inner products just installed from `gE` and
    -- `gF` and the Riemannian volume.
    obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
      hasSmoothPositiveDensity_riemannianVolume hgE hgF hP
    exact ⟨Q, hQ, fun x ξ ↦ (bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint
        hasSmoothPositiveDensity_riemannianVolume hgE hgF hP
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 hPQ x ξ).symm,
      extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gF
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hP hQ hPQ⟩
  · -- `P` is the formal adjoint of `Q`, so that `Q` is in turn a formal adjoint of `P`.
    obtain ⟨P, hP, hQP⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
      hasSmoothPositiveDensity_riemannianVolume hgF hgE hQ
    exact ⟨P, hP, bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint
        hasSmoothPositiveDensity_riemannianVolume hgF hgE hQ
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 hQP,
      extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gF
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hP hQ hQP.symm⟩

/-- **The action on distributional sections is a transpose read through bundle isomorphisms.** On a
σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m`. There are a classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of order
`m`, whose principal symbol is bijective exactly where that of `P` is, and smooth isomorphisms `ϕ`
and `ψ` of `E` and `F` with their dual-density bundles, such that `P` acts on a distributional
section `u` of `E` as follows: read `u` through `ϕ` as the functional `t ↦ u (ϕ t)` on the tests of
`E`, transpose it by `Q`, and read the result back through `ψ⁻¹` as a distributional section of
`F`. The isomorphisms are conjugate-linear for the complex structure `τ ↦ τ ∘ i` of the dual-density
bundles: `ϕ (i v) = -ϕ v ∘ i`, and likewise for `ψ`. Here `Q` is the formal adjoint of `P` and `ϕ`,
`ψ` are `v ↦ ⟪v, ·⟫ ρ`, for chosen fibre metrics invariant under `i` and Riemannian density `ρ`
(`extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`).
Smooth bundle isomorphisms preserve the invariant notions of regularity of functionals on bundle
tests (`TauCeti.BundleTest.isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff`), so this
transfers regularity statements about transposes to the action on distributional sections. -/
theorem exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      (∀ x ξ, Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ) ↔
        Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ)) ∧
      ∃ (ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
        (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
          (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
            TotalSpace.mk' (V →L[ℝ] ℝ)
              (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
              (ϕ p.proj p.snd))
        (ψ : ∀ x, F x ≃L[ℝ] (F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
        (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W))
          (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W →L[ℝ] ℝ)) ∞ fun p : TotalSpace W F ↦
            TotalSpace.mk' (W →L[ℝ] ℝ)
              (E := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
              (ψ p.proj p.snd)),
        (∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w)) ∧
        (∀ x v w, ψ x (Complex.I • v) w = -ψ x v (Complex.I • w)) ∧
        ∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
          localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
              (contMDiff_bundle_symm ψ hψ))
            (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
            (sectionPseudodifferentialDualCLM Q hQ (localOperatorDualCLM
              (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
              (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) u)) := by
  obtain ⟨ϕ, hϕ, ψ, hψ, hϕI, hψI, h⟩ :=
    exists_forall_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq (n := n) (M := M)
      (V := V) (E := E) (W := W) (F := F) (m := m)
  obtain ⟨Q, hQ, hσ, hPu⟩ := h.1 P hP
  exact ⟨Q, hQ, fun x ξ ↦ (hσ x ξ).symm, ϕ, hϕ, ψ, hψ, hϕI, hψI, hPu⟩

/-- **Every transpose read through fixed bundle isomorphisms is an action on distributional
sections.** On a σ-compact manifold of positive dimension there are smooth isomorphisms `ϕ` and `ψ`
of `E` and `F` with their dual-density bundles with the following property. For every classical
pseudodifferential operator `Q : Γ(F) → Γ(E)` of order `m` there is a classical pseudodifferential
operator `P : Γ(E) → Γ(F)` of order `m`, whose principal symbol is bijective exactly where that of
`Q` is, acting on each distributional section `u` of `E` as follows: read `u` through `ϕ` as the
functional `t ↦ u (ϕ t)` on the tests of `E`, transpose it by `Q`, and read the result back through
`ψ⁻¹`. This is the converse of
`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`, with `ϕ`
and `ψ` chosen before `Q`: they are `v ↦ ⟪v, ·⟫ ρ` for chosen fibre metrics and Riemannian
density `ρ`, and `P` is the formal adjoint of `Q`. Both isomorphisms are conjugate-linear for the
complex structure `τ ↦ τ ∘ i` of the dual-density bundles. -/
theorem exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq :
    ∃ (ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
          TotalSpace.mk' (V →L[ℝ] ℝ)
            (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
            (ϕ p.proj p.snd))
      (ψ : ∀ x, F x ≃L[ℝ] (F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W))
        (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W →L[ℝ] ℝ)) ∞ fun p : TotalSpace W F ↦
          TotalSpace.mk' (W →L[ℝ] ℝ)
            (E := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
            (ψ p.proj p.snd)),
      (∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w)) ∧
      (∀ x v w, ψ x (Complex.I • v) w = -ψ x v (Complex.I • w)) ∧
      ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        ∃ hP : P ∈ sectionClassicalPseudodifferentialOperators m,
        (∀ x ξ, Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) ↔
          Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ)) ∧
        ∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
          localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
              (contMDiff_bundle_symm ψ hψ))
            (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
            (sectionPseudodifferentialDualCLM Q hQ (localOperatorDualCLM
              (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
              (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) u)) := by
  obtain ⟨ϕ, hϕ, ψ, hψ, hϕI, hψI, h⟩ :=
    exists_forall_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq (n := n) (M := M)
      (V := V) (E := E) (W := W) (F := F) (m := m)
  exact ⟨ϕ, hϕ, ψ, hψ, hϕI, hψI, h.2⟩

/-! ### Transposes for pairings -/

section Pairing

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, IsScalarTower ℝ ℂ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [∀ x, IsTopologicalAddGroup (E' x)]
  [∀ x, ContinuousSMul ℝ (E' x)] [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, IsScalarTower ℝ ℂ (F' x)]
  [∀ x, TopologicalSpace (F' x)] [∀ x, IsTopologicalAddGroup (F' x)]
  [∀ x, ContinuousSMul ℝ (F' x)] [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
  {m' : ℝ} {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  (hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x))
  {β : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  (hβ : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
  {ρ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ, DensityBundle 𝓘(ℝ, CoordinateSpace n) M⟯}
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]
  (hμ : ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
    ∫ x, f x ∂μ = integralDensity fun x ↦ f x • ρ x)

omit [VectorBundle ℂ W' F'] in
include hβ hμ in
/-- Through the pairing `β` of `F` with `F'` and the density `ρ` of `μ`, the density transpose of
`P` pairs the dual-density test of a test `v` of `F'` with a test `u` of `E` to the real part of
`∫ β(P u, v) dμ`. -/
private theorem integralDensity_densityTranspose_pairingDensityCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (v : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') (u : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    integralDensity (fun x ↦ (sectionPseudodifferentialCLM P hP).densityTranspose
        (pairingDensityCLM ρ (rePairingCLM W W' β) (contMDiff_rePairingCLM hβ) v) x (u x)) =
      (∫ x, β x (P ((ofCompactlySupported _ V E).symm u).val x)
        (((ofCompactlySupported _ W' F').symm v).val x) ∂μ).re := by
  rw [integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply hP]
  simp_rw [sectionPseudodifferentialCLM_apply]
  exact integralDensity_pairingDensityCLM_rePairingCLM_apply hβ hμ v _

omit [NeZero n] [VectorBundle ℂ V E] [∀ x, IsTopologicalAddGroup (F' x)]
  [∀ x, ContinuousSMul ℝ (F' x)] in
include hβE hμ in
/-- Through the pairing `βE` of `E` with `E'` and the density `ρ` of `μ`, the dual-density test of
`Q v` pairs with a test `u` of `E` to the real part of `∫ βE(u, Q v) dμ`. -/
private theorem integralDensity_pairingDensityCLM_sectionPseudodifferentialCLM_apply
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (v : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') (u : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    integralDensity (fun x ↦ pairingDensityCLM ρ (rePairingCLM V V' βE)
        (contMDiff_rePairingCLM hβE) (sectionPseudodifferentialCLM Q hQ v) x (u x)) =
      (∫ x, βE x (((ofCompactlySupported _ V E).symm u).val x)
        (Q ((ofCompactlySupported _ W' F').symm v).val x) ∂μ).re := by
  rw [integralDensity_pairingDensityCLM_rePairingCLM_apply hβE hμ _
    ((ofCompactlySupported _ V E).symm u).val]
  simp_rw [sectionPseudodifferentialCLM_apply]

include hβ hβE hμ in
/-- **Pairing transposes through the density transpose.** Let `βE` pair `E` with `E'` and `β` pair
`F` with `F'`, complex-bilinearly and smoothly on smooth sections, and let `μ` be the measure of a
density `ρ`, finite on compact sets. Read a test `v` of `F'` as the dual-density test
`w ↦ Re β(w, v) ρ` of `F`, and a test of `E'` likewise as a dual-density test of `E`
(`TauCeti.BundleTest.pairingDensityCLM` of `TauCeti.rePairingCLM`). Then a classical
pseudodifferential operator `Q : Γ(F') → Γ(E')` is a transpose of `P : Γ(E) → Γ(F)` for these
pairings and `μ`,

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all compactly supported smooth sections `u` of `E` and `v` of `F'`, exactly when the density
transpose `Pᵗ` of `P` is `Q` read through these identifications. So the measure-free density
transpose determines the transposes for every pairing and every density. -/
theorem densityTranspose_sectionPseudodifferentialCLM_comp_pairingDensityCLM_eq_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') :
    (sectionPseudodifferentialCLM P hP).densityTranspose ∘L
        pairingDensityCLM ρ (rePairingCLM W W' β) (contMDiff_rePairingCLM hβ) =
      pairingDensityCLM ρ (rePairingCLM V V' βE) (contMDiff_rePairingCLM hβE) ∘L
        sectionPseudodifferentialCLM Q hQ ↔
    ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
      IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  -- Both sides of the operator identity pair with tests to the real parts of the two integrals.
  have key (u : BundleTest 𝓘(ℝ, CoordinateSpace n) V E)
      (v : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') :
      BundleTest.ofSectionApplyCLM ((sectionPseudodifferentialCLM P hP).densityTranspose
        (pairingDensityCLM ρ (rePairingCLM W W' β) (contMDiff_rePairingCLM hβ) v)) u =
          BundleTest.ofSectionApplyCLM (pairingDensityCLM ρ (rePairingCLM V V' βE)
            (contMDiff_rePairingCLM hβE) (sectionPseudodifferentialCLM Q hQ v)) u ↔
        (∫ x, β x (P ((ofCompactlySupported _ V E).symm u).val x)
          (((ofCompactlySupported _ W' F').symm v).val x) ∂μ).re =
        (∫ x, βE x (((ofCompactlySupported _ V E).symm u).val x)
          (Q ((ofCompactlySupported _ W' F').symm v).val x) ∂μ).re := by
    rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply,
      BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection _),
      BundleDistribution.ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection _),
      integralDensity_densityTranspose_pairingDensityCLM_apply hβ hμ hP,
      integralDensity_pairingDensityCLM_sectionPseudodifferentialCLM_apply hβE hμ hQ]
  constructor
  · intro h u v hu hv
    -- The real parts agree, for `v` and for `i v`, so the imaginary parts agree too.
    have hu' := ContMDiffSection.mem_compactlySupported.2 hu
    have hre (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (hv : IsCompact v.tsupport) :
        (∫ x, β x (P u x) (v x) ∂μ).re = (∫ x, βE x (u x) (Q v x) ∂μ).re :=
      have hv' := ContMDiffSection.mem_compactlySupported.2 hv
      by simpa only [LinearEquiv.symm_apply_apply] using
        (key (ofCompactlySupported _ V E ⟨u, hu'⟩) (ofCompactlySupported _ W' F' ⟨v, hv'⟩)).1
          (congrArg (fun φ ↦ BundleTest.ofSectionApplyCLM φ (ofCompactlySupported _ V E ⟨u, hu'⟩))
            (DFunLike.congr_fun h (ofCompactlySupported _ W' F' ⟨v, hv'⟩)))
    have h' := hre _ ((ContMDiffSection.tsupport_smul_of_normedAlgebra Complex.I v
      Complex.I_ne_zero).symm ▸ hv)
    simp only [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, map_smul, smul_eq_mul,
      integral_const_mul, Complex.I_mul_re, neg_inj] at h'
    exact Complex.ext (hre v hv) h'
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ BundleTest.ofSectionApplyCLM_injective
      (ContinuousLinearMap.ext fun u ↦ (key u v).2 ?_)
    rw [h _ _ (ContMDiffSection.mem_compactlySupported.1
        ((ofCompactlySupported _ V E).symm u).property)
      (ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ W' F').symm v).property)]

include hβ hβE hμ in
/-- **The action on distributional sections through a pairing.** Under the hypotheses of
`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_comp_pairingDensityCLM_eq_iff`,
let `Q` be a transpose of `P`. Then the action of `P` on a distributional section `T` of `E`
(`ContinuousLinearMap.extendBundleDistributionCLM`), tested against the dual-density test of a test
`v` of `F'`, is `T` tested against the dual-density test of `Q v`: reading distributional sections
of `E` as functionals on the tests of `E'` through `βE` and `ρ`, the action of `P` is the transpose
action `T ↦ T ∘ Q` of `TauCeti.BundleTest.sectionPseudodifferentialDualCLM`. -/
theorem extendBundleDistributionCLM_sectionPseudodifferentialCLM_apply_pairingDensityCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
    (v : BundleTest 𝓘(ℝ, CoordinateSpace n) W' F') :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T
        (pairingDensityCLM ρ (rePairingCLM W W' β) (contMDiff_rePairingCLM hβ) v) =
      T (pairingDensityCLM ρ (rePairingCLM V V' βE) (contMDiff_rePairingCLM hβE)
        (sectionPseudodifferentialCLM Q hQ v)) := by
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply, ← ContinuousLinearMap.comp_apply,
    (densityTranspose_sectionPseudodifferentialCLM_comp_pairingDensityCLM_eq_iff hβE hβ hμ hP
      hQ).2 hPQ, ContinuousLinearMap.comp_apply]

end Pairing

end TauCeti.BundleTest
