/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Smooth bundle maps acting on sections and on alternating sections

A `C^n` section `φ` of the hom bundle `fun x ↦ V₁ x →L[𝕜] V₂ x` is a `C^n` bundle map from `V₁` to
`V₂` over the identity of the base. This file records the two ways such a map acts on sections:

* covariantly on sections of `V₁`: `ContMDiffSection.clmApply φ s` is the section
  `x ↦ φ x (s x)` of `V₂`, and `ContMDiffSection.clmApplyLinearMap φ` bundles this as a map that
  is linear over the `C^n` functions;
* contravariantly on alternating sections: `ContMDiffSection.compContinuousLinearMap α φ` pulls a
  section `α` of `fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x` back to the section
  `x ↦ (α x).compContinuousLinearMap (φ x)` of `fun x ↦ V₁ x [⋀^ι]→L[𝕜] V₃ x`.

The two actions are compatible: evaluating the pulled-back form on sections evaluates the original
form on their images (`ContMDiffSection.evalAlternating_compContinuousLinearMap`). Both are
functorial for the composition `ContMDiffSection.clmComp` of bundle maps. Pulling back forms along
bundle maps is how a morphism of vector bundles, for instance a morphism of Lie algebroids, acts
on cochains.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  [NormedAddCommGroup F₄] [NormedSpace 𝕜 F₄] {n : ℕ∞ω}
  {V₁ V₂ V₃ V₄ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, AddCommGroup (V₄ x)] [∀ x, Module 𝕜 (V₄ x)] [∀ x, TopologicalSpace (V₄ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₄ x)] [∀ x, ContinuousSMul 𝕜 (V₄ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  [TopologicalSpace (TotalSpace F₄ V₄)] [FiberBundle F₄ V₄] [VectorBundle 𝕜 F₄ V₄]

/-! ### Bundle maps acting on sections -/

variable (I F₁ n V₁) in
/-- The identity bundle map `x ↦ ContinuousLinearMap.id 𝕜 (V₁ x)`, as a `C^n` section of the
endomorphism bundle of `V₁`. -/
def clmId [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)] :
    Cₛ^n⟮I; F₁ →L[𝕜] F₁, fun x ↦ V₁ x →L[𝕜] V₁ x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.id 𝕜 (V₁ x), TauCeti.contMDiff_id_endomorphism⟩

@[simp]
theorem clmId_apply [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)] (x : M) :
    clmId I F₁ n V₁ x = ContinuousLinearMap.id 𝕜 (V₁ x) := (rfl)

/-- Composing with the identity bundle map on the right does nothing. -/
@[simp]
theorem clmComp_clmId [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) : φ.clmComp (clmId I F₁ n V₁) = φ := by
  ext x v
  simp

/-- Composing with the identity bundle map on the left does nothing. -/
@[simp]
theorem clmId_clmComp (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (clmId I F₂ n V₂).clmComp φ = φ := by
  ext x v
  simp

/-- Composition of bundle maps is associative. -/
theorem clmComp_assoc (χ : Cₛ^n⟮I; F₃ →L[𝕜] F₄, fun x ↦ V₃ x →L[𝕜] V₄ x⟯)
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (χ.clmComp ψ).clmComp φ = χ.clmComp (ψ.clmComp φ) := by
  ext x v
  simp

/-- The image `x ↦ φ x (s x)` of a `C^n` section `s` of `V₁` under a `C^n` bundle map
`φ : V₁ → V₂` over the identity. -/
def clmApply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s : Cₛ^n⟮I; F₁, V₁⟯) :
    Cₛ^n⟮I; F₂, V₂⟯ :=
  ⟨fun x ↦ φ x (s x), φ.contMDiff.clm_bundle_apply s.contMDiff⟩

@[simp]
theorem clmApply_apply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (s : Cₛ^n⟮I; F₁, V₁⟯) (x : M) : φ.clmApply s x = φ x (s x) := (rfl)

/-- The identity bundle map fixes every section. -/
@[simp]
theorem clmId_clmApply [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (s : Cₛ^n⟮I; F₁, V₁⟯) : (clmId I F₁ n V₁).clmApply s = s := by
  ext x
  simp

/-- Applying a composite of bundle maps to a section applies the two maps in turn. -/
@[simp]
theorem clmComp_clmApply (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s : Cₛ^n⟮I; F₁, V₁⟯) :
    (ψ.clmComp φ).clmApply s = ψ.clmApply (φ.clmApply s) := by
  ext x
  simp

/-- A `C^n` bundle map `φ : V₁ → V₂` over the identity, acting on `C^n` sections linearly over the
`C^n` functions. -/
def clmApplyLinearMap (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮I; F₁, V₁⟯ →ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F₂, V₂⟯ where
  toFun := φ.clmApply
  map_add' s t := by ext x; simp
  map_smul' f s := by ext x; simp

@[simp]
theorem clmApplyLinearMap_apply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (s : Cₛ^n⟮I; F₁, V₁⟯) : φ.clmApplyLinearMap s = φ.clmApply s := (rfl)

/-! ### Pulling back alternating sections along bundle maps -/

variable [CharZero 𝕜]

/-- The pullback `x ↦ (α x).compContinuousLinearMap (φ x)` of a `C^n` section `α` of the bundle of
alternating maps `fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x` along a `C^n` bundle map `φ : V₁ → V₂` over the
identity. -/
def compContinuousLinearMap {ι : Type*} [Fintype ι]
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮I; F₁ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₁ x [⋀^ι]→L[𝕜] V₃ x⟯ where
  toFun x := (α x).compContinuousLinearMap (φ x)
  contMDiff_toFun x₀ := by
    -- In the trivializations at `x₀`, the pulled-back form is the coordinate form of `α` composed
    -- with the coordinate map of `φ`, on the neighbourhood of `x₀` where they are defined.
    have hα := ((contMDiffAt_continuousAlternatingMap_bundle _).1 (α.contMDiff x₀)).2
    have hφ := ((contMDiffAt_hom_bundle _).1 (φ.contMDiff x₀)).2
    rw [contMDiffAt_continuousAlternatingMap_bundle]
    refine ⟨contMDiffAt_id, (hφ.compContinuousLinearMapCLM.clm_apply hα).congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₂ V₂ x₀)] with x hx
    have hinv (w : V₂ x) : (trivializationAt F₂ V₂ x₀).symmL 𝕜 x
        ((trivializationAt F₂ V₂ x₀).linearMapAt 𝕜 x w) = w :=
      (trivializationAt F₂ V₂ x₀).symmL_continuousLinearMapAt hx w
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.inCoordinates,
      Function.comp_def, hinv]

@[simp]
theorem compContinuousLinearMap_apply {ι : Type*} [Fintype ι]
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (x : M) :
    α.compContinuousLinearMap φ x = (α x).compContinuousLinearMap (φ x) := (rfl)

/-- Pulling back along a composite of bundle maps pulls back along the two maps in turn. -/
theorem compContinuousLinearMap_clmComp {ι : Type*} [Fintype ι]
    (α : Cₛ^n⟮I; F₃ [⋀^ι]→L[𝕜] F₄, fun x ↦ V₃ x [⋀^ι]→L[𝕜] V₄ x⟯)
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    α.compContinuousLinearMap (ψ.clmComp φ) =
      (α.compContinuousLinearMap ψ).compContinuousLinearMap φ := by
  ext x v
  simp

/-- Pulling back along the identity bundle map does nothing. -/
@[simp]
theorem compContinuousLinearMap_clmId [∀ x, IsTopologicalAddGroup (V₁ x)]
    [∀ x, ContinuousSMul 𝕜 (V₁ x)] {ι : Type*} [Fintype ι]
    (α : Cₛ^n⟮I; F₁ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₁ x [⋀^ι]→L[𝕜] V₃ x⟯) :
    α.compContinuousLinearMap (clmId I F₁ n V₁) = α := by
  ext x v
  simp

/-- The `C^n`-linear pullback of `C^n` sections of `fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x` along a `C^n`
bundle map `φ : V₁ → V₂` over the identity. -/
def compContinuousLinearMapLinearMap (ι : Type*) [Fintype ι]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯ →ₗ[C^n⟮I, M; 𝕜⟯]
      Cₛ^n⟮I; F₁ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₁ x [⋀^ι]→L[𝕜] V₃ x⟯ where
  toFun α := α.compContinuousLinearMap φ
  map_add' α β := by ext x v; simp
  map_smul' f α := by ext x v; simp

@[simp]
theorem compContinuousLinearMapLinearMap_apply {ι : Type*} [Fintype ι]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯) :
    compContinuousLinearMapLinearMap ι φ α = α.compContinuousLinearMap φ := (rfl)

/-- Evaluating a pulled-back scalar alternating section on sections evaluates the original section
on their images. -/
@[simp]
theorem evalAlternating_compContinuousLinearMap {ι : Type*} [Fintype ι]
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] 𝕜, fun x ↦ V₂ x [⋀^ι]→L[𝕜] 𝕜⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s : ι → Cₛ^n⟮I; F₁, V₁⟯) :
    (α.compContinuousLinearMap φ).evalAlternating s = α.evalAlternating (φ.clmApply ∘ s) := by
  ext x
  simp [Function.comp_def]

end ContMDiffSection
