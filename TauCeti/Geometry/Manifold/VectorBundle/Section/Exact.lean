/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse

/-!
# Smooth sections of an exact sequence of vector bundles

Let `V₁ --φ--> V₂ --ψ--> V₃` be `C^n` maps of vector bundles over the identity of `M`. This file
records what the induced maps on `C^n` sections (`ContMDiffSection.clmApplyLinearMap`) inherit from
the maps on the fibres:

* if `φ` is injective on every fibre, it is injective on sections
  (`ContMDiffSection.clmApplyLinearMap_injective`);
* if the sequence is exact on every fibre and every `φ x` has a continuous left inverse, then it
  is exact on sections (`ContMDiffSection.exact_clmApplyLinearMap`);
* if `ψ` has a `C^n` right inverse, it is onto on sections
  (`ContMDiffSection.clmApplyLinearMap_surjective`).

Exactness in the middle is local: the fibrewise preimage of a section in the kernel of `ψ` is `C^n`
because `φ` has `C^n` local left inverses near each point (`ContMDiffAt.of_clm_bundle_apply`, and
`ContMDiffAt.of_clm_bundle_comp` for bundle-valued linear maps). Surjectivity is global, and the
right inverse is a bundle map, `C^n` like `ψ`; for a short exact sequence of real bundles it is
given for instance by the orthogonal projection of a Riemannian metric.
-/

public section

open Bundle
open ContinuousLinearMap (inCoordinates inCoordinates_eq)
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

/-- **Regularity through a split injective bundle map.** A section `v` of `V₁` is `C^n` at `x₀` if
its image `φ v` under a bundle map `φ : V₁ → V₂`, `C^n` at `x₀`, is `C^n` at `x₀`, provided `φ x₀`
has a continuous left inverse. This is a converse of `ContMDiffAt.clm_bundle_apply`. -/
theorem _root_.ContMDiffAt.of_clm_bundle_apply [CompleteSpace F₁]
    {φ : Π x, V₁ x →L[𝕜] V₂ x} {v : Π x, V₁ x} {x₀ : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) x (φ x)) x₀)
    (hv : ContMDiffAt I (I.prod 𝓘(𝕜, F₂)) n (fun x ↦ TotalSpace.mk' F₂ x (φ x (v x))) x₀)
    (h : (φ x₀).HasLeftInverse) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F₁)) n (fun x ↦ TotalSpace.mk' F₁ x (v x)) x₀ := by
  rw [contMDiffAt_section_iff] at hv ⊢
  have hA := ((contMDiffAt_hom_bundle _).1 hφ).2
  have h₁ := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := V₁) x₀
  have h₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := V₂) x₀
  refine ContMDiffAt.of_clm_apply (𝕜' := 𝕜) (hv.congr_of_eventuallyEq ?_) hA ?_
  · filter_upwards [(trivializationAt F₁ V₁ x₀).open_baseSet.mem_nhds h₁,
      (trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds h₂] with x hx₁ hx₂
    rw [inCoordinates_eq hx₁ hx₂]
    simp [Trivialization.symm_apply_apply_mk _ hx₁]
  · rw [inCoordinates_eq h₁ h₂]
    exact (h.comp_continuousLinearEquivalence).continuousLinearEquivalence_comp

/-- **Regularity through a split injective bundle map, for linear maps.** A field `t` of linear
maps `W → V₁` is `C^n` at `x₀` if its composite `φ ∘ t` with a bundle map `φ : V₁ → V₂`, `C^n` at
`x₀`, is `C^n` at `x₀`, provided `φ x₀` has a continuous left inverse. -/
theorem _root_.ContMDiffAt.of_clm_bundle_comp [CompleteSpace F₁]
    [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {W : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle 𝕜 F W]
    {φ : Π x, V₁ x →L[𝕜] V₂ x} {t : Π x, W x →L[𝕜] V₁ x} {x₀ : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) x (φ x)) x₀)
    (ht : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F₂) (E := fun x ↦ W x →L[𝕜] V₂ x) x ((φ x).comp (t x)))
        x₀)
    (h : (φ x₀).HasLeftInverse) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F₁) (E := fun x ↦ W x →L[𝕜] V₁ x) x (t x)) x₀ := by
  rw [contMDiffAt_hom_bundle] at ht ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have hA := ((contMDiffAt_hom_bundle _).1 hφ).2
  have h₀ := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := W) x₀
  have h₁ := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := V₁) x₀
  have h₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := V₂) x₀
  -- Composition with the coordinate reading of `φ` has a left inverse at `x₀`.
  obtain ⟨L, hL⟩ : (inCoordinates F₁ V₁ F₂ V₂ x₀ x₀ x₀ x₀ (φ x₀)).HasLeftInverse := by
    rw [inCoordinates_eq h₁ h₂]
    exact (h.comp_continuousLinearEquivalence).continuousLinearEquivalence_comp
  refine ContMDiffAt.of_clm_apply (𝕜' := 𝕜) (ht.2.congr_of_eventuallyEq ?_) hA.clm_postcomp
    ⟨L.postcomp F, fun T ↦ ContinuousLinearMap.ext fun w ↦ hL (T w)⟩
  filter_upwards [(trivializationAt F W x₀).open_baseSet.mem_nhds h₀,
    (trivializationAt F₁ V₁ x₀).open_baseSet.mem_nhds h₁,
    (trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds h₂] with x hx₀ hx₁ hx₂
  ext w
  simp [inCoordinates_eq hx₀ hx₁, inCoordinates_eq hx₀ hx₂, inCoordinates_eq hx₁ hx₂,
    Trivialization.symm_apply_apply_mk _ hx₁]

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

/-- **Exactness on sections.** If `V₁ → V₂ → V₃` is exact on the fibres and every `φ x` has a
continuous left inverse, then `V₁ → V₂ → V₃` is exact on `C^n` sections. -/
theorem exact_clmApplyLinearMap [CompleteSpace F₁]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (hφψ : ∀ x, Function.Exact (φ x) (ψ x)) (hφ : ∀ x, (φ x).HasLeftInverse) :
    Function.Exact φ.clmApplyLinearMap ψ.clmApplyLinearMap := by
  intro σ
  constructor
  · intro hσ
    -- The values of `σ` are in the image of `φ`, on which the pointwise left inverses invert `φ`.
    have key (x : M) : φ x ((hφ x).leftInverse (σ x)) = σ x := by
      obtain ⟨a, ha⟩ := (hφψ x (σ x)).1 (by simpa using congrArg (· x) hσ)
      rw [← ha, (hφ x).leftInverse_leftInverse]
    refine ⟨⟨fun x ↦ (hφ x).leftInverse (σ x), fun x₀ ↦
      (φ.contMDiff x₀).of_clm_bundle_apply ?_ (hφ x₀)⟩, ext fun x ↦ ?_⟩
    · simp_rw [key]
      exact σ.contMDiff x₀
    · simp only [clmApplyLinearMap_apply, clmApply_apply]
      exact key x
  · rintro ⟨a, rfl⟩
    ext x
    simp [(hφψ x).apply_apply_eq_zero]

end ContMDiffSection
