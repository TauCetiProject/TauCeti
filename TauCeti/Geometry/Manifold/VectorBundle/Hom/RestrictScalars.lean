/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Restricting scalars of a smooth bundle map

Let `V₁` and `V₂` be vector bundles over a complete normed field `𝕜'`, with `V₁` of finite rank, on
a manifold over `𝕜'`, and let `𝕜` be a complete subfield over which `𝕜'` is finite-dimensional, in
the sense of a normed algebra structure. A `C^n` family of `𝕜'`-linear maps `Φ x : V₁ x → V₂ x` is
also a `C^n` family of `𝕜`-linear maps between the underlying bundles over `𝕜`
(`ContMDiffSection.clmRestrictScalars`). In particular a holomorphic map of holomorphic vector
bundles is a smooth map of the underlying real vector bundles.
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace ContMDiffSection

variable (𝕜 : Type*) {𝕜' B EB F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [FiniteDimensional 𝕜 𝕜']
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedSpace 𝕜' EB]
  [TopologicalSpace B] [ChartedSpace EB B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜' F₁] [IsScalarTower 𝕜 𝕜' F₁]
  [FiniteDimensional 𝕜' F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂]
  {V₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, Module 𝕜' (V₁ x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (V₁ x)] [VectorBundle 𝕜 F₁ V₁] [VectorBundle 𝕜' F₁ V₁]
  {V₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, Module 𝕜' (V₂ x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (V₂ x)] [VectorBundle 𝕜 F₂ V₂] [VectorBundle 𝕜' F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [∀ x, ContinuousSMul 𝕜' (V₂ x)] {n : ℕ∞ω}

/-- The `C^n` map of vector bundles over `𝕜` underlying a `C^n` map of vector bundles over a field
extension `𝕜'`. For `𝕜 = ℝ` and `𝕜' = ℂ` it is the smooth real bundle map underlying a holomorphic
bundle map. -/
def clmRestrictScalars [CompleteSpace 𝕜] [CompleteSpace 𝕜'] [IsScalarTower 𝕜 𝕜' EB]
    [IsScalarTower 𝕜 𝕜' F₂]
    (Φ : Cₛ^n⟮𝓘(𝕜', EB); F₁ →L[𝕜'] F₂, fun x : B ↦ V₁ x →L[𝕜'] V₂ x⟯) :
    Cₛ^n⟮𝓘(𝕜, EB); F₁ →L[𝕜] F₂, fun x : B ↦ V₁ x →L[𝕜] V₂ x⟯ where
  toFun x := (Φ x).restrictScalars 𝕜
  contMDiff_toFun :=
    have := FiniteDimensional.trans 𝕜 𝕜' F₁
    (contMDiff_hom_bundle_iff _).2 (by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
        ContinuousLinearMap.coe_restrictScalars'] using
          ((contMDiff_hom_bundle_iff _).1 Φ.contMDiff).restrictScalars 𝕜)

@[simp]
theorem clmRestrictScalars_apply [CompleteSpace 𝕜] [CompleteSpace 𝕜'] [IsScalarTower 𝕜 𝕜' EB]
    [IsScalarTower 𝕜 𝕜' F₂]
    (Φ : Cₛ^n⟮𝓘(𝕜', EB); F₁ →L[𝕜'] F₂, fun x : B ↦ V₁ x →L[𝕜'] V₂ x⟯) (x : B) :
    Φ.clmRestrictScalars 𝕜 x = (Φ x).restrictScalars 𝕜 :=
  (rfl)

/-- The bundle map over `𝕜` underlying a bundle map over `𝕜'` is still `𝕜'`-linear on the fibres. -/
theorem clmRestrictScalars_smul [CompleteSpace 𝕜] [CompleteSpace 𝕜'] [IsScalarTower 𝕜 𝕜' EB]
    [IsScalarTower 𝕜 𝕜' F₂]
    (Φ : Cₛ^n⟮𝓘(𝕜', EB); F₁ →L[𝕜'] F₂, fun x : B ↦ V₁ x →L[𝕜'] V₂ x⟯) (x : B) (c : 𝕜')
    (v : V₁ x) : Φ.clmRestrictScalars 𝕜 x (c • v) = c • Φ.clmRestrictScalars 𝕜 x v :=
  (Φ x).map_smul c v

end ContMDiffSection
