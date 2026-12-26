/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Evaluating multilinear bundle maps at sections

Let `V₁` and `V₂` be `C^n` vector bundles with finite-dimensional model fibres over a manifold `M`,
and `ι` a finite index type. A family `t` of `C^n` sections of `V₁`, indexed by `ι`, defines the
fibrewise linear map `φ ↦ φ (fun l ↦ t l x)` from the continuous multilinear maps
`V₁ x × ⋯ × V₁ x → V₂ x` to `V₂ x`. This is a `C^n` section of the bundle of linear maps from the
bundle of continuous multilinear maps to `V₂`
(`ContMDiffSection.continuousMultilinearMapApply`), so it is a `C^n` bundle map.
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace ContMDiffSection

variable {𝕜 E H M ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {V₁ V₂ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

variable (F₂ V₂) in
/-- Evaluation of continuous multilinear maps `V₁ × ⋯ × V₁ → V₂` at a family `t` of `C^n` sections
of `V₁`, as a `C^n` section of the bundle of linear maps from the bundle of continuous multilinear
maps to `V₂`. -/
def continuousMultilinearMapApply (t : ι → Cₛ^n⟮I; F₁, V₁⟯) :
    Cₛ^n⟮I; ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂ →L[𝕜] F₂,
      fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x) →L[𝕜] V₂ x⟯ where
  toFun x :=
    have := VectorBundle.continuousSMul 𝕜 F₁ V₁ x
    ContinuousMultilinearMap.apply 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x) fun l ↦ t l x
  contMDiff_toFun := (TauCeti.contMDiff_hom_bundle_iff _).2 <|
    ContMDiff.continuousMultilinearMap_bundle_apply contMDiff_id fun l ↦
      (t l).contMDiff.comp (contMDiff_proj _)

@[simp]
theorem continuousMultilinearMapApply_apply (t : ι → Cₛ^n⟮I; F₁, V₁⟯) (x : M)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)) :
    continuousMultilinearMapApply F₂ V₂ t x φ = φ fun l ↦ t l x := (rfl)

end ContMDiffSection
