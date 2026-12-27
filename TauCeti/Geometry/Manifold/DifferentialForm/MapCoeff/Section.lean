/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The action of a bilinear bundle map on the values of forms

Let `V₁`, `V₂`, `V₃` be smooth vector bundles over a manifold `M` and `μ : V₁ × V₂ → V₃` a smooth
fibrewise bilinear map. A vector `v` of `V₁` over `x` acts on the `V₂`-valued alternating forms on
`T_x M` through their values, `ω ↦ μ (v, ω(·))`. This file packages the action as a smooth section
of `Hom(V₁, Hom(Λᵏ T*M ⊗ V₂, Λᵏ T*M ⊗ V₃))`, the form in which bilinear bundle maps act on Sobolev
sections (`TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`). For the bracket of the
adjoint bundle of a principal bundle it is the infinitesimal action of gauge transformations on
curvature.

## Main definitions

* `TauCeti.SmoothBundleForm.mapCoeffSection`: the action of `V₁` on `V₂`-valued forms, as a smooth
  section.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothBundleForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₁ V₂ V₃ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  [ContMDiffVectorBundle ∞ F₃ V₃ I]
  (k : ℕ) (μ : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] F₃, fun x : M ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x⟯)

section Norm

variable (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ)

/-- The operator norm on the linear maps from `F`-valued to `G`-valued `k`-forms on `E`. This is the
standard instance; as a local instance it lets the norm on the model fibre of
`TauCeti.SmoothBundleForm.mapCoeffSection` be found, which the default search does not reach. -/
abbrev normedAddCommGroupFormToForm :
    NormedAddCommGroup ((E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] G) :=
  inferInstance

/-- The normed space structure on the linear maps from `F`-valued to `G`-valued `k`-forms on `E`.
This is the standard instance, for use as a local instance alongside
`TauCeti.SmoothBundleForm.normedAddCommGroupFormToForm`. -/
abbrev normedSpaceFormToForm :
    NormedSpace ℝ ((E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] G) :=
  inferInstance

end Norm

attribute [local instance] normedAddCommGroupFormToForm normedSpaceFormToForm

/-- The action `(v, η) ↦ μ (v, η(·))` on the fibre over `x`. -/
private def mapCoeffAt (x : M) : V₁ x →L[ℝ]
    (TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x) →L[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] V₃ x :=
  have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have := VectorBundle.finiteDimensional ℝ F₂ V₂ x
  have := FiberBundle.t2Space F₁ V₁ x
  have := FiberBundle.t2Space F₂ V₂ x
  have := FiberBundle.t2Space (E [⋀^Fin k]→L[ℝ] F₂) (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x) x
  have := VectorBundle.finiteDimensional ℝ (E [⋀^Fin k]→L[ℝ] F₂)
    (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x) x
  (LinearMap.mk₂ ℝ (fun v η ↦ (μ x v).compContinuousAlternatingMap η)
    (fun v v' η ↦ by ext; simp) (fun c v η ↦ by ext; simp)
    (fun v η η' ↦ by ext; simp) (fun c v η ↦ by ext; simp)).toContinuousBilinearMap

omit [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  [ContMDiffVectorBundle ∞ F₃ V₃ I] in
private theorem contMDiff_mapCoeffAt_apply {v : ∀ x, V₁ x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, F₁)) ∞ fun x ↦ TotalSpace.mk' F₁ x (v x))
    {η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F₂)) ∞
      fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F₂) x (η x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F₃)) ∞
      fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F₃) x (mapCoeffAt k μ x (v x) (η x)) := by
  have := VectorBundle.isNormableSpace ℝ F₁ V₁
  have := VectorBundle.isNormableSpace ℝ F₂ V₂
  have := VectorBundle.isNormableSpace ℝ F₃ V₃
  -- The form is the wedge of `η` with the zero-form `v`, along the flip of `μ`.
  have hflip (x : M) : Continuous (Function.uncurry fun a b ↦ (μ x).flip a b) := by
    have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
    have := VectorBundle.finiteDimensional ℝ F₂ V₂ x
    have := VectorBundle.finiteDimensional ℝ F₃ V₃ x
    have := FiberBundle.t2Space F₁ V₁ x
    have := FiberBundle.t2Space F₂ V₂ x
    have := FiberBundle.t2Space F₃ V₃ x
    have : IsModuleTopology ℝ (V₁ x) := isModuleTopologyOfFiniteDimensional
    have : IsModuleTopology ℝ (V₂ x) := isModuleTopologyOfFiniteDimensional
    have : IsModuleTopology ℝ (V₃ x) := isModuleTopologyOfFiniteDimensional
    exact IsModuleTopology.continuous_bilinear_of_finite_left
      ((ContinuousLinearMap.coeLM ℝ).comp (μ x).flip.toLinearMap)
  refine ((wedgeWith (fun x ↦ (μ x).flip) hflip μ.contMDiff.clm_bundle_flip
    (ofContMDiffSection ⟨η, hη⟩)
    (degreeZeroEquiv.symm ⟨v, hv⟩)).toContMDiffSection.contMDiff).congr fun x ↦ ?_
  refine congrArg _ (ContinuousAlternatingMap.ext fun w ↦ ?_)
  rw [wedgeWith_toContMDiffSection, ContMDiffSection.wedgeWith_apply,
    toContMDiffSection_ofContMDiffSection]
  refine ((ContinuousAlternatingMap.pairedWedge_apply_zero_right (μ x).flip (hflip x) (η x) _
    w).trans ?_).symm
  rw [toContMDiffSection_apply, degreeZeroEquiv_symm_apply_apply]
  exact ContinuousLinearMap.flip_apply _ _ _

/-- **The action of a bilinear bundle map on the values of forms**: for a smooth fibrewise bilinear
map `μ : V₁ × V₂ → V₃`, the smooth section of `Hom(V₁, Hom(Λᵏ T*M ⊗ V₂, Λᵏ T*M ⊗ V₃))` whose value
on `v` and `η` is `w ↦ μ (v, η w)`. -/
def mapCoeffSection :
    Cₛ^∞⟮I; F₁ →L[ℝ] (E [⋀^Fin k]→L[ℝ] F₂) →L[ℝ] E [⋀^Fin k]→L[ℝ] F₃,
      fun x : M ↦ V₁ x →L[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x) →L[ℝ]
        TangentSpace I x [⋀^Fin k]→L[ℝ] V₃ x⟯ :=
  ⟨mapCoeffAt k μ, (Manifold.contMDiff_hom_iff _).2 fun _ hv ↦
    (Manifold.contMDiff_hom_iff _).2 fun _ hη ↦ contMDiff_mapCoeffAt_apply k μ hv hη⟩

/-- The value of `TauCeti.SmoothBundleForm.mapCoeffSection` on a vector and a form. -/
@[simp]
theorem mapCoeffSection_apply_apply (x : M) (v : V₁ x) (η : TangentSpace I x [⋀^Fin k]→L[ℝ] V₂ x)
    (w : Fin k → TangentSpace I x) :
    mapCoeffSection k μ x v η w = μ x v (η w) :=
  (rfl)

end TauCeti.SmoothBundleForm
