/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# The density transpose of a pseudodifferential operator between vector bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`). It acts
continuously on the bundle tests (`TauCeti.BundleTest.sectionPseudodifferentialCLM`). Its
**density transpose** `Pᵗ` (`ContinuousLinearMap.densityTranspose`) is the continuous linear map
between the dual-density tests, the compactly supported smooth sections of `Hom(F, |Λ|)` and
`Hom(E, |Λ|)`, with

`∫ (Pᵗ φ)(t) = ∫ φ (P t)`

for every dual-density test `φ` of `F` and every bundle test `t` of `E`. Such a map exists
(`TauCeti.BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM`). The
integrals are integrals of compactly supported densities (`TauCeti.integralDensity`), so the
identity involves no measure on `M` and no fibre metric. It characterizes `Pᵗ`
(`TauCeti.BundleTest.eq_densityTranspose_sectionPseudodifferentialCLM_iff`), since a density
transpose is unique (`ContinuousLinearMap.IsDensityTranspose.unique`). The density transpose is
the operator through which `P` acts on distributional sections of `E`, which are functionals on
the dual-density tests.

**The kernel of the transpose is the transposed kernel.** The Schwartz kernel of `Pᵗ`, on the
tests of `Hom(Hom(E, |Λ|), |Λ|) ⊠ Hom(F, |Λ|)` over `M × M`, is read on the tests of
`E ⊠ Hom(F, |Λ|)` through evaluation `E ≅ Hom(Hom(E, |Λ|), |Λ|)`
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`); there it is the Schwartz kernel of `P`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel`) with its two variables swapped
(`TauCeti.BundleTest.sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM`). This is
`ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel` applied to `P` and `Pᵗ`.

## Construction

Choose smooth real metrics on the fibres of `E` and `F` invariant under multiplication by `i`
(`TauCeti.exists_contMDiffRiemannianMetric_inner_smul_I`), and a Riemannian metric on `M`, with
Riemannian density `ρ` and volume `dV`. Then `P` has a formal adjoint `Q : Γ(F) → Γ(E)` for these
metrics and `dV`, again a classical pseudodifferential operator of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). The fibre
isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` onto their dual-density bundles
(`TauCeti.dualDensityEquiv`) are smooth, so they act continuously on the tests
(`TauCeti.BundleTest.mapCLM`), and they turn the integral of a pairing of densities into the
integral of the inner product against `dV`. Conjugating `Q` by them gives `Pᵗ`:

`∫ φ (P t) = ∫ ⟪u, P t⟫ dV = ∫ ⟪Q u, t⟫ dV = ∫ (Pᵗ φ)(t)`,  `φ = ⟪u, ·⟫ ρ`,  `Pᵗ φ = ⟪Q u, ·⟫ ρ`.

This follows the construction of the density transpose of a differential operator in
`LinearMap.exists_isDensityTranspose_of_mem_differentialOperators`.

## Main declarations

* `TauCeti.BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM`: the
  density transpose `Pᵗ` exists.
* `TauCeti.BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply`: it
  satisfies `∫ (Pᵗ φ)(t) = ∫ φ (P t)`.
* `TauCeti.BundleTest.eq_densityTranspose_sectionPseudodifferentialCLM_iff`: the identity
  characterizes `Pᵗ`.
* `TauCeti.BundleTest.sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM`: the
  Schwartz kernel of `Pᵗ` is the transposed Schwartz kernel of `P`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (operators between sections of
  vector bundles, their transposes on dual-density sections, and their kernels).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (transposes and adjoints of pseudodifferential operators between vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

/-- **Existence of the density transpose**: conjugating a formal adjoint of `P`, for Hermitian
fibre metrics and a Riemannian volume, by the identifications `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` with
their dual-density bundles gives a density transpose of `P`. This follows
`LinearMap.exists_isDensityTranspose_of_mem_differentialOperators` for differential operators. -/
private theorem exists_forall_integralDensity_eq [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
      DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E, ∀ φ t,
        integralDensity (fun x ↦ B φ x (t x)) =
          integralDensity (fun x ↦ φ x (sectionPseudodifferentialCLM P hP t x)) := by
  -- The proof chooses Hermitian fibre metrics and a Riemannian metric on `M`, takes a formal
  -- adjoint `Q` of `P` for them, conjugates it by the dual-density identifications `cE`, `cF`,
  -- and computes both pairings as integrals of inner products against the Riemannian volume.
  have : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ V E
  have : ∀ x, ContinuousSMul ℂ (F x) := VectorBundle.continuousSMul ℂ W F
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  obtain ⟨gE, hgE⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  obtain ⟨gF, hgF⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := W) (V := F)
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : RiemannianBundle F := ⟨gF.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  borelize M
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : Fact (Module.finrank ℝ (CoordinateSpace n) = Module.finrank ℝ (CoordinateSpace n)) :=
    ⟨rfl⟩
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume (fun x v w ↦ hgE x v w) (fun x v w ↦ hgF x v w) hP
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  let cE := mapCLM (fun x ↦ (dualDensityEquiv gE hρ x).toLinearEquiv.toLinearMap)
    (by exact contMDiff_dualDensityEquiv gE hρ)
  let cF := mapCLM (fun x ↦ (dualDensityEquiv gF hρ x).symm.toLinearEquiv.toLinearMap)
    (by exact contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv gF hρ))
  refine ⟨cE ∘L sectionPseudodifferentialCLM Q hQ ∘L cF, fun φ t ↦ ?_⟩
  -- The sections `s` of `t` and `σ` of `cF φ`, so that `φ = gF(σ, ·) ρ`, with compact supports.
  set s := ((ofCompactlySupported _ V E).symm t).val
  have hs : IsCompact s.tsupport :=
    ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ V E).symm t).property
  set σ := ((ofCompactlySupported _ W F).symm (cF φ)).val
  have hσ : IsCompact σ.tsupport :=
    ContMDiffSection.mem_compactlySupported.1 ((ofCompactlySupported _ W F).symm (cF φ)).property
  -- The coercion of a bundle test to a function is the value of its underlying section, so
  -- `σ x` and `cF φ x` are the same term.
  have hσx (x : M) : σ x = (dualDensityEquiv gF hρ x).symm (φ x) := mapCLM_apply _ _ φ x
  -- Both pairings are inner products times the Riemannian density, the inner products of the
  -- fibres being `gE.inner` and `gF.inner` (`ContMDiffRiemannianMetric.inner_riemannianBundle`).
  have hφ (x : M) : φ x (sectionPseudodifferentialCLM P hP t x) =
      ⟪σ x, P s x⟫ • riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x := by
    rw [sectionPseudodifferentialCLM_apply, ← inner_dualDensityEquiv_symm_apply_smul gF hρ x,
      ← hσx, ← gF.inner_riemannianBundle]
  have hB (x : M) : (cE ∘L sectionPseudodifferentialCLM Q hQ ∘L cF) φ x (t x) =
      ⟪Q σ x, s x⟫ • riemannianDensitySection 𝓘(ℝ, CoordinateSpace n) M x := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mapCLM_apply,
      sectionPseudodifferentialCLM_apply, gE.inner_riemannianBundle]
    exact dualDensityEquiv_apply_apply gE hρ x _ _
  -- Integrals of densities `f ρ` are integrals of `f` against the Riemannian volume.
  rw [funext hφ, funext hB]
  simp_rw [riemannianDensitySection_apply]
  rw [← integral_riemannianVolume_eq_integralDensity (ContMDiffSection.continuous_inner _ _)
      (ContMDiffSection.hasCompactSupport_inner (.inr hs)),
    ← integral_riemannianVolume_eq_integralDensity (ContMDiffSection.continuous_inner _ _)
      (ContMDiffSection.hasCompactSupport_inner (.inl hσ))]
  calc ∫ x, ⟪Q σ x, s x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
      = ∫ x, ⟪s x, Q σ x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
        simp_rw [real_inner_comm (s _)]
    _ = ∫ x, ⟪P s x, σ x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
        (hPQ.integral_inner_eq (s := s) (t := σ) (.inl hs)).symm
    _ = ∫ x, ⟪σ x, P s x⟫ ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
        simp_rw [real_inner_comm (σ _)]

/-- **Existence of the density transpose**: `Pᵗ` is a density transpose of `P`
(`ContinuousLinearMap.IsDensityTranspose`). -/
theorem isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).IsDensityTranspose
      (sectionPseudodifferentialCLM P hP).densityTranspose :=
  let ⟨_, hB⟩ := exists_forall_integralDensity_eq hP
  (ContinuousLinearMap.isDensityTranspose_iff.2 hB).isDensityTranspose_densityTranspose

/-- **The defining identity of the density transpose**: `P` has a density transpose `Pᵗ`, with
`∫ (Pᵗ φ)(t) = ∫ φ (P t)` for every dual-density test `φ` of `F` and every bundle test `t` of
`E`. -/
@[simp]
theorem integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply [NeZero n]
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
theorem eq_densityTranspose_sectionPseudodifferentialCLM_iff [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {B : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →L[ℝ]
      DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E} :
    B = (sectionPseudodifferentialCLM P hP).densityTranspose ↔ ∀ φ t,
      integralDensity (fun x ↦ B φ x (t x)) =
        integralDensity (fun x ↦ φ x (sectionPseudodifferentialCLM P hP t x)) :=
  eq_comm.trans <| .trans
    (isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP).densityTranspose_eq_iff
    ContinuousLinearMap.isDensityTranspose_iff

/-- **The Schwartz kernel of the density transpose is the transposed kernel.** The Schwartz kernel
of `Pᵗ`, on the tests of `Hom(Hom(E, |Λ|), |Λ|) ⊠ Hom(F, |Λ|)` over `M × M`, read on the tests of
`E ⊠ Hom(F, |Λ|)` through evaluation `E ≅ Hom(Hom(E, |Λ|), |Λ|)`
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), is the Schwartz kernel of `P` with its two
variables swapped (`TauCeti.BundleTest.transposeKernel`). -/
theorem sectionSchwartzKernel_densityTranspose_sectionPseudodifferentialCLM [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (Φ) :
    (sectionPseudodifferentialCLM P hP).densityTranspose.sectionSchwartzKernel Φ =
      transposeKernel (sectionPseudodifferentialKernel hP)
        (doubleDualExternalTensorEquiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) V E
          (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) Φ) := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]
  exact ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel _ _
    (fun φ t ↦ (integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply hP φ t).symm) Φ

end TauCeti.BundleTest
