/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Algebra.Exact.Basic

/-!
# Smooth sections of an exact sequence of vector bundles

Let `V₁ --φ--> V₂ --ψ--> V₃` be `C^n` maps of vector bundles over the identity of `M`. This file
records what the induced maps on `C^n` sections (`ContMDiffSection.clmApplyLinearMap`) inherit from
the maps on the fibres:

* if `φ` is injective on every fibre, it is injective on sections
  (`ContMDiffSection.clmApplyLinearMap_injective`);
* if the sequence is exact on every fibre and `φ` has a `C^n` left inverse, then it is exact on
  sections (`ContMDiffSection.exact_clmApplyLinearMap`);
* if `ψ` has a `C^n` right inverse, it is onto on sections
  (`ContMDiffSection.clmApplyLinearMap_surjective`).

The one-sided inverses are bundle maps, `C^n` like `φ` and `ψ`; for a short exact sequence of real
bundles they are given for instance by the orthogonal projections of a Riemannian metric.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {n : ℕ∞ω} {V₁ V₂ V₃ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]

/-- A bundle map that is injective on the fibres is injective on sections. -/
theorem clmApplyLinearMap_injective (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (hφ : ∀ x, Function.Injective (φ x)) : Function.Injective φ.clmApplyLinearMap :=
  fun s t h ↦ ext fun x ↦ hφ x (by simpa using congrArg (· x) h)

variable [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]

/-- A bundle map with a `C^n` right inverse is onto on sections. -/
theorem clmApplyLinearMap_surjective (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (s : Cₛ^n⟮I; F₃ →L[𝕜] F₂, fun x ↦ V₃ x →L[𝕜] V₂ x⟯) (hs : ∀ x v, ψ x (s x v) = v) :
    Function.Surjective ψ.clmApplyLinearMap :=
  fun ν ↦ ⟨s.clmApply ν, ext fun x ↦ by simp [hs]⟩

/-- **Exactness on sections.** If `V₁ → V₂ → V₃` is exact on the fibres and `φ : V₁ → V₂` has a
`C^n` left inverse, then `V₁ → V₂ → V₃` is exact on `C^n` sections. -/
theorem exact_clmApplyLinearMap [∀ x, IsTopologicalAddGroup (V₁ x)]
    [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (hφψ : ∀ x, Function.Exact (φ x) (ψ x))
    (r : Cₛ^n⟮I; F₂ →L[𝕜] F₁, fun x ↦ V₂ x →L[𝕜] V₁ x⟯) (hr : ∀ x v, r x (φ x v) = v) :
    Function.Exact φ.clmApplyLinearMap ψ.clmApplyLinearMap := by
  intro σ
  constructor
  · intro hσ
    refine ⟨r.clmApply σ, ext fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hφψ x (σ x)).1 (by simpa using congrArg (· x) hσ)
    simp [← ha, hr]
  · rintro ⟨a, rfl⟩
    ext x
    simp [(hφψ x).apply_apply_eq_zero]

end ContMDiffSection
