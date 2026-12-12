/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Pulling back alternating sections along smooth bundle maps

A `C^n` section `φ` of the hom bundle `fun x ↦ V₁ x →L[𝕜] V₂ x` is a `C^n` bundle map from `V₁` to
`V₂` over the identity of the base. It acts covariantly on sections of `V₁` by
`ContMDiffSection.clmApply`. This file records its contravariant action on alternating sections:
`ContMDiffSection.compContinuousLinearMap α φ` pulls a section `α` of
`fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x` back to the section `x ↦ (α x).compContinuousLinearMap (φ x)` of
`fun x ↦ V₁ x [⋀^ι]→L[𝕜] V₃ x`, and `ContMDiffSection.compContinuousLinearMapLinearMap` bundles
this as a map that is linear over the `C^n` functions.

The two actions are compatible: evaluating the pulled-back form on sections evaluates the original
form on their images (`ContMDiffSection.evalAlternating_compContinuousLinearMap`). The pullback is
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

@[simp]
theorem compContinuousLinearMap_add {ι : Type*} [Fintype ι]
    (α β : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (α + β).compContinuousLinearMap φ =
      α.compContinuousLinearMap φ + β.compContinuousLinearMap φ := by
  ext x v
  simp

@[simp]
theorem compContinuousLinearMap_zero {ι : Type*} [Fintype ι]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (0 : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯).compContinuousLinearMap φ =
      0 := by
  ext x v
  simp

@[simp]
theorem compContinuousLinearMap_smul {ι : Type*} [Fintype ι] (f : C^n⟮I, M; 𝕜⟯)
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (f • α).compContinuousLinearMap φ = f • α.compContinuousLinearMap φ := by
  ext x v
  simp

/-- Pulling back along a composite of bundle maps pulls back along the two maps in turn. -/
@[simp]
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
  map_add' α β := compContinuousLinearMap_add α β φ
  map_smul' f α := compContinuousLinearMap_smul f α φ

@[simp]
theorem compContinuousLinearMapLinearMap_apply {ι : Type*} [Fintype ι]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (α : Cₛ^n⟮I; F₂ [⋀^ι]→L[𝕜] F₃, fun x ↦ V₂ x [⋀^ι]→L[𝕜] V₃ x⟯) :
    compContinuousLinearMapLinearMap ι φ α = α.compContinuousLinearMap φ := (rfl)

/-- The `C^n`-linear pullback along the identity bundle map is the identity. -/
@[simp]
theorem compContinuousLinearMapLinearMap_clmId [∀ x, IsTopologicalAddGroup (V₁ x)]
    [∀ x, ContinuousSMul 𝕜 (V₁ x)] (ι : Type*) [Fintype ι] :
    compContinuousLinearMapLinearMap (F₃ := F₃) (V₃ := V₃) ι (clmId I F₁ n V₁) =
      LinearMap.id := by
  ext α : 1
  simp

/-- The `C^n`-linear pullback along a composite of bundle maps is the composite of the
pullbacks, in the opposite order. -/
@[simp]
theorem compContinuousLinearMapLinearMap_clmComp (ι : Type*) [Fintype ι]
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    compContinuousLinearMapLinearMap (F₃ := F₄) (V₃ := V₄) ι (ψ.clmComp φ) =
      (compContinuousLinearMapLinearMap ι φ).comp (compContinuousLinearMapLinearMap ι ψ) := by
  ext α : 1
  simp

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
