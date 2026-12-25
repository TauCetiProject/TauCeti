/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Surjectivity of a Cauchy–Riemann operator on a quotient bundle

Let `V₁` and `V₂` be smooth complex vector bundles over a complex curve `M`, with smooth real
Cauchy–Riemann operators `D₁` and `D₂`, and let `φ : V₁ → V₂` be a smooth complex linear bundle map
that is onto on every fibre and intertwines the operators: `D₂ (φ σ) = φ ∘ D₁ σ`. If every smooth
`V₁`-valued `(0,1)`-form is `D₁ σ` for a smooth section `σ`, then every smooth `V₂`-valued
`(0,1)`-form is `D₂ τ` for a smooth section `τ`
(`TauCeti.IsRealCauchyRiemannOperator.smoothL_surjective_of_bundleMap`).

Indeed `φ` has a smooth real linear right inverse, so a `V₂`-valued `(0,1)`-form lifts to a
`V₁`-valued one. For the operators `∂bar` of holomorphic bundles over a curve this is the right
exactness of `H¹`: the cokernel of `∂bar` on a quotient bundle is a quotient of the cokernel of
`∂bar` on the bundle.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]

local instance instVectorBundleRealQuotient₁ : VectorBundle ℝ F₁ V₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ V₁

local instance instVectorBundleRealQuotient₂ : VectorBundle ℝ F₂ V₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ V₂

variable [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, ℂ)]
  (φ : Cₛ^∞⟮𝓘(ℝ, ℂ); F₁ →L[ℝ] F₂, fun x : M ↦ V₁ x →L[ℝ] V₂ x⟯)
  (hφ : ∀ x v, φ x (Complex.I • v) = Complex.I • φ x v)

include hφ in
/-- **Surjectivity on `(0,1)`-forms of a fibrewise surjection.** A smooth map of complex vector
bundles that is complex linear and onto on every fibre is onto on smooth `(0,1)`-forms. -/
theorem smoothZeroOneSectionsMap_surjective_of_surjective
    (hsurj : ∀ x, Function.Surjective (φ x)) :
    Function.Surjective (smoothZeroOneSectionsMap φ hφ) := by
  have (x : M) : FiniteDimensional ℝ (V₂ x) := VectorBundle.finiteDimensional ℝ F₂ V₂ x
  have (x : M) : T2Space (V₂ x) := FiberBundle.t2Space F₂ V₂ x
  obtain ⟨s, hs, hφs⟩ := φ.contMDiff.exists_contMDiff_clm_bundle_rightInverse fun x ↦
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (hsurj x)
  exact smoothZeroOneSectionsMap_surjective φ hφ ⟨s, hs⟩ fun x v ↦ DFunLike.congr_fun (hφs x) v

namespace IsRealCauchyRiemannOperator

variable {D₁ : (Π x : M, V₁ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₁ x}
  {D₂ : (Π x : M, V₂ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₂ x}
  (hD₁ : IsRealCauchyRiemannOperator F₁ (ofComplexManifold ℂ M) D₁)
  (hD₁s : ContMDiffCovariantDerivativeOn F₁ ∞ D₁ univ)
  (hD₂ : IsRealCauchyRiemannOperator F₂ (ofComplexManifold ℂ M) D₂)
  (hD₂s : ContMDiffCovariantDerivativeOn F₂ ∞ D₂ univ)

include hφ in
/-- **Surjectivity descends to quotient bundles.** Let `φ : V₁ → V₂` be a smooth map of complex
vector bundles over a complex curve, complex linear and onto on every fibre, and let `D₁`, `D₂` be
smooth real Cauchy–Riemann operators with `D₂ (φ σ) = φ ∘ D₁ σ` for smooth sections `σ`. If `D₁` is
onto from smooth sections to smooth `(0,1)`-forms, then so is `D₂`. -/
theorem smoothL_surjective_of_bundleMap (hsurj : ∀ x, Function.Surjective (φ x))
    (hD : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); F₁, V₁⟯) (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      D₂ (fun y ↦ φ y (σ y)) x v = φ x (D₁ σ x v))
    (h : Function.Surjective (hD₁.smoothL hD₁s)) :
    Function.Surjective (hD₂.smoothL hD₂s) := by
  intro η
  obtain ⟨ζ, rfl⟩ := smoothZeroOneSectionsMap_surjective_of_surjective φ hφ hsurj η
  obtain ⟨σ, rfl⟩ := h ζ
  refine ⟨φ.clmApplyLinearMap σ, ?_⟩
  ext x v
  have hσ : ⇑(φ.clmApplyLinearMap σ) = fun y ↦ φ y (σ y) :=
    funext fun y ↦ by rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply]
  rw [smoothL_apply, smoothZeroOneSectionsMap_apply, smoothL_apply, hσ, hD]

end IsRealCauchyRiemannOperator

end TauCeti
