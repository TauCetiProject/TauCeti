/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The Cauchy–Riemann operator commutes with holomorphic bundle maps

Let `φ : V₁ → V₂` be a holomorphic map of holomorphic vector bundles over a complex manifold,
complex linear on the fibres. Then `∂bar (φ σ) = φ ∘ ∂bar σ` for every section `σ` of `V₁`, at every
point where `σ` is real differentiable (`TauCeti.dbarSection_clm_apply`): in trivializations `φ` is
a holomorphic family of matrices, which `∂bar` does not differentiate.

Over a complex curve this makes `∂bar` on a quotient bundle a quotient of `∂bar` on the bundle: if
`φ` is onto on every fibre and every smooth `V₁`-valued `(0,1)`-form is `∂bar` of a smooth section,
then so is every smooth `V₂`-valued `(0,1)`-form (`TauCeti.dbarSmoothL_surjective_of_bundleMap`).
Since the cokernel of `∂bar` on smooth sections computes `H¹` of the sheaf of holomorphic sections,
this is the implication `H¹(V₁) = 0 → H¹(V₂) = 0`, which holds on curves because `H²` vanishes.

## Main results

* `TauCeti.dbarSection_clm_apply`: `∂bar (φ σ) = φ ∘ ∂bar σ` at a point.
* `TauCeti.dbarSmoothL_clmApplyLinearMap`: the same on smooth sections over a curve.
* `TauCeti.dbarSmoothL_surjective_of_bundleMap`: surjectivity of `∂bar` passes to quotient bundles.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [ContMDiffVectorBundle 1 F₁ V₁ 𝓘(ℂ, E)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [ContMDiffVectorBundle 1 F₂ V₂ 𝓘(ℂ, E)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]

/-- The underlying real `C¹` vector bundle of the holomorphic vector bundle `V₁`. -/
local instance instContMDiffVectorBundleRealBundleMap₁ : ContMDiffVectorBundle 1 F₁ V₁ 𝓘(ℝ, E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle 1 F₁ V₁ 𝓘(ℂ, E))

/-- The underlying real `C¹` vector bundle of the holomorphic vector bundle `V₂`. -/
local instance instContMDiffVectorBundleRealBundleMap₂ : ContMDiffVectorBundle 1 F₂ V₂ 𝓘(ℝ, E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle 1 F₂ V₂ 𝓘(ℂ, E))

/-- **`∂bar` commutes with holomorphic bundle maps.** Let `φ : V₁ → V₂` be a map of holomorphic
vector bundles, complex linear on the fibres and complex differentiable at `x`. For a section `σ`
of `V₁` real differentiable at `x`, `∂bar (φ σ) = φ ∘ ∂bar σ` at `x`. -/
theorem dbarSection_clm_apply {φ : Π x : M, V₁ x →L[ℂ] V₂ x} {σ : Π x : M, V₁ x} {x : M}
    (hφ : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F₁ →L[ℂ] F₂))
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℂ] F₂) (E := fun y ↦ V₁ y →L[ℂ] V₂ y) y (φ y)) x)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁)) (T% σ) x) :
    dbarSection E F₂ (fun y ↦ φ y (σ y)) x =
      ((φ x).restrictScalars ℝ).comp (dbarSection E F₁ σ x) := by
  set e₁ := trivializationAt F₁ V₁ x
  set e₂ := trivializationAt F₂ V₂ x
  have hx₁ : x ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hx₂ : x ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  -- In the trivializations at `x`, the bundle map is a holomorphic family `A` of linear maps.
  set A : M → F₁ →L[ℂ] F₂ := fun y ↦ ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ x y x y (φ y)
  have hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F₁ →L[ℂ] F₂) A x :=
    ((mdifferentiableAt_hom_bundle _).1 hφ).2
  have hg := (e₁.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx₁).1 hσ
  have hcoord : (fun y ↦ (e₂ ⟨y, φ y (σ y)⟩).2) =ᶠ[𝓝 x] fun y ↦ A y (e₁ ⟨y, σ y⟩).2 := by
    filter_upwards [e₁.open_baseSet.mem_nhds hx₁, e₂.open_baseSet.mem_nhds hx₂] with y hy₁ hy₂
    simp only [A]
    rw [ContinuousLinearMap.inCoordinates_eq hy₁ hy₂]
    simp [e₁, e₂, Trivialization.continuousLinearEquivAt_apply, Trivialization.symm_apply_apply_mk,
      hy₁]
  have hAg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F₂) (fun y ↦ A y (e₁ ⟨y, σ y⟩).2) x := by
    have hAℝ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F₁ →L[ℂ] F₂) A x := by
      simpa only [modelWithCornersSelf_restrictScalars] using hA.restrictScalars ℝ
    exact ((ContinuousLinearMap.restrictScalarsL ℂ F₁ F₂ ℝ ℝ).mdifferentiableAt.comp x
      hAℝ).clm_apply hg
  have hφσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₂)) (T% fun y ↦ φ y (σ y)) x :=
    (e₂.mdifferentiableAt_section_iff 𝓘(ℝ, E) _ hx₂).2 (hAg.congr_of_eventuallyEq hcoord)
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hφσ,
    dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ, hcoord.dbarFunction_eq,
    dbarFunction_ofComplexManifold_clm_apply hA hg]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', A]
  rw [ContinuousLinearMap.inCoordinates_eq hx₁ hx₂]
  simp [e₁, e₂, Trivialization.symmL_apply, hx₁, hx₂]

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {W₁ : X → Type*} [TopologicalSpace (TotalSpace F₁ W₁)] [∀ x, TopologicalSpace (W₁ x)]
  [FiberBundle F₁ W₁] [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℂ (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (W₁ x)] [VectorBundle ℂ F₁ W₁] [∀ x, IsTopologicalAddGroup (W₁ x)]
  [∀ x, ContinuousSMul ℝ (W₁ x)] [∀ x, ContinuousSMul ℂ (W₁ x)]
  [ContMDiffVectorBundle ∞ F₁ W₁ 𝓘(ℂ)]
  {W₂ : X → Type*} [TopologicalSpace (TotalSpace F₂ W₂)] [∀ x, TopologicalSpace (W₂ x)]
  [FiberBundle F₂ W₂] [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℂ (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (W₂ x)] [VectorBundle ℂ F₂ W₂] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] [∀ x, ContinuousSMul ℂ (W₂ x)]
  [ContMDiffVectorBundle ∞ F₂ W₂ 𝓘(ℂ)]

local instance instVectorBundleRealBundleMapCurve₁ : VectorBundle ℝ F₁ W₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ W₁

local instance instVectorBundleRealBundleMapCurve₂ : VectorBundle ℝ F₂ W₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ W₂

local instance instContMDiffVectorBundleRealBundleMapCurve₁ :
    ContMDiffVectorBundle ∞ F₁ W₁ 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F₁ W₁ 𝓘(ℂ))

local instance instContMDiffVectorBundleRealBundleMapCurve₂ :
    ContMDiffVectorBundle ∞ F₂ W₂ 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F₂ W₂ 𝓘(ℂ))

/-- **`∂bar` on smooth sections commutes with holomorphic bundle maps.** For a holomorphic map
`Φ : W₁ → W₂` of holomorphic vector bundles over a complex curve and a smooth section `σ` of `W₁`,
`∂bar (Φ σ) = Φ ∘ ∂bar σ`. -/
theorem dbarSmoothL_clmApplyLinearMap
    (Φ : Cₛ^∞⟮𝓘(ℂ); F₁ →L[ℂ] F₂, fun x : X ↦ W₁ x →L[ℂ] W₂ x⟯) (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); F₁, W₁⟯) :
    dbarSmoothL F₂ W₂ ((Φ.clmRestrictScalars ℝ).clmApplyLinearMap σ) =
      smoothZeroOneSectionsMap (Φ.clmRestrictScalars ℝ)
        (fun x v ↦ Φ.clmRestrictScalars_smul ℝ x Complex.I v)
        (dbarSmoothL F₁ W₁ σ) := by
  ext x v
  have hσ : ⇑((Φ.clmRestrictScalars ℝ).clmApplyLinearMap σ) = fun y ↦ Φ y (σ y) := funext fun y ↦ by
    rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply,
      ContMDiffSection.clmRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [ContMDiffSection.dbarSmoothL_apply, smoothZeroOneSectionsMap_apply,
    ContMDiffSection.dbarSmoothL_apply, ContMDiffSection.clmRestrictScalars_apply, hσ,
    dbarSection_clm_apply ((Φ.contMDiff x).mdifferentiableAt (by simp))
      ((σ.contMDiff x).mdifferentiableAt (by simp))]
  -- Both sides are `Φ x (∂bar σ x v)`: restricting scalars does not change the function.
  rfl

/-- **`∂bar` is onto on quotients of bundles on which it is onto.** Let `Φ : W₁ → W₂` be a
holomorphic map of holomorphic vector bundles over a complex curve, onto on every fibre. If every
smooth `W₁`-valued `(0,1)`-form is `∂bar` of a smooth section, then the same holds for `W₂`. In
terms of cohomology, `H¹(X, W₁) = 0` implies `H¹(X, W₂) = 0`. -/
theorem dbarSmoothL_surjective_of_bundleMap [T2Space X] [SigmaCompactSpace X]
    (Φ : Cₛ^∞⟮𝓘(ℂ); F₁ →L[ℂ] F₂, fun x : X ↦ W₁ x →L[ℂ] W₂ x⟯)
    (hΦ : ∀ x, Function.Surjective (Φ x)) (h : Function.Surjective (dbarSmoothL F₁ W₁)) :
    Function.Surjective (dbarSmoothL F₂ W₂) := by
  have hΦℝ (x : X) (v : W₁ x) : Φ.clmRestrictScalars ℝ x v = Φ x v := by
    rw [Φ.clmRestrictScalars_apply ℝ, ContinuousLinearMap.coe_restrictScalars']
  rw [dbarSmoothL_def] at h ⊢
  refine IsRealCauchyRiemannOperator.smoothL_surjective_of_bundleMap (Φ.clmRestrictScalars ℝ)
    (fun x v ↦ Φ.clmRestrictScalars_smul ℝ x Complex.I v) _ _ _ _
    (fun x w ↦ (hΦ x w).imp fun v hv ↦ (hΦℝ x v).trans hv) (fun σ x v ↦ ?_) h
  simp only [hΦℝ]
  exact DFunLike.congr_fun (dbarSection_clm_apply ((Φ.contMDiff x).mdifferentiableAt (by simp))
    ((σ.contMDiff x).mdifferentiableAt (by simp))) v

end Curve

end TauCeti
