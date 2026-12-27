/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse

/-!
# Regularity through a bundle map with a left inverse

Let `φ : V₁ → V₂` be a map of vector bundles over the identity of `M`, `C^n` at `x₀`, such that
`φ x₀` has a continuous left inverse. This file records that `φ` reflects `C^n` regularity at `x₀`:

* a section `v` of `V₁` is `C^n` at `x₀` when `φ v` is (`ContMDiffAt.of_clm_bundle_apply`);
* a field `t` of linear maps `W → V₁` is `C^n` at `x₀` when `φ ∘ t` is
  (`ContMDiffAt.of_clm_bundle_comp`).

Both hold within a set as well (`ContMDiffWithinAt.of_clm_bundle_apply`,
`ContMDiffWithinAt.of_clm_bundle_comp`). These are converses of `ContMDiffAt.clm_bundle_apply` and
`ContMDiffAt.clm_bundle_comp` and of their versions within a set. The proof reads `φ` in
trivializations at `x₀`, where it becomes a `C^n` family of linear maps with a left inverse at `x₀`,
and applies `ContMDiffWithinAt.of_clm_apply`.
-/

public section

open Bundle
open ContinuousLinearMap (inCoordinates inCoordinates_eq)
open scoped Manifold ContDiff

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {n : ℕ∞ω} {V₁ V₂ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]

/-- **Regularity through a split injective bundle map.** Within a set `s`, a section `v` of `V₁` is
`C^n` at `x₀` if its image `φ v` under a bundle map `φ : V₁ → V₂`, `C^n` at `x₀`, is `C^n` at `x₀`,
provided `φ x₀` has a continuous left inverse. This is a converse of
`ContMDiffWithinAt.clm_bundle_apply`. -/
theorem ContMDiffWithinAt.of_clm_bundle_apply [CompleteSpace F₁]
    {φ : Π x, V₁ x →L[𝕜] V₂ x} {v : Π x, V₁ x} {s : Set M} {x₀ : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) x (φ x)) s x₀)
    (hv : ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ TotalSpace.mk' F₂ x (φ x (v x))) s x₀)
    (h : (φ x₀).HasLeftInverse) :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₁)) n (fun x ↦ TotalSpace.mk' F₁ x (v x)) s x₀ := by
  rw [contMDiffWithinAt_section_iff] at hv ⊢
  have hA := ((contMDiffWithinAt_hom_bundle _).1 hφ).2
  have h₁ := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := V₁) x₀
  have h₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := V₂) x₀
  have key (x : M) (hx₁ : x ∈ (trivializationAt F₁ V₁ x₀).baseSet)
      (hx₂ : x ∈ (trivializationAt F₂ V₂ x₀).baseSet) :
      inCoordinates F₁ V₁ F₂ V₂ x₀ x x₀ x (φ x) (trivializationAt F₁ V₁ x₀ ⟨x, v x⟩).2 =
        (trivializationAt F₂ V₂ x₀ ⟨x, φ x (v x)⟩).2 := by
    rw [inCoordinates_eq hx₁ hx₂]
    simp [Trivialization.symm_apply_apply_mk _ hx₁]
  refine ContMDiffWithinAt.of_clm_apply (𝕜' := 𝕜) (hv.congr_of_eventuallyEq ?_ (key x₀ h₁ h₂)) hA ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((trivializationAt F₁ V₁ x₀).open_baseSet.mem_nhds h₁),
      mem_nhdsWithin_of_mem_nhds ((trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds h₂)]
      with x hx₁ hx₂ using key x hx₁ hx₂
  · rw [inCoordinates_eq h₁ h₂]
    exact (h.comp_continuousLinearEquivalence).continuousLinearEquivalence_comp

/-- **Regularity through a split injective bundle map.** A section `v` of `V₁` is `C^n` at `x₀` if
its image `φ v` under a bundle map `φ : V₁ → V₂`, `C^n` at `x₀`, is `C^n` at `x₀`, provided `φ x₀`
has a continuous left inverse. This is a converse of `ContMDiffAt.clm_bundle_apply`. -/
theorem ContMDiffAt.of_clm_bundle_apply [CompleteSpace F₁]
    {φ : Π x, V₁ x →L[𝕜] V₂ x} {v : Π x, V₁ x} {x₀ : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) x (φ x)) x₀)
    (hv : ContMDiffAt I (I.prod 𝓘(𝕜, F₂)) n (fun x ↦ TotalSpace.mk' F₂ x (φ x (v x))) x₀)
    (h : (φ x₀).HasLeftInverse) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F₁)) n (fun x ↦ TotalSpace.mk' F₁ x (v x)) x₀ :=
  ContMDiffWithinAt.of_clm_bundle_apply hφ hv h

/-- **Regularity through a split injective bundle map, for linear maps.** Within a set `s`, a field
`t` of linear maps `W → V₁` is `C^n` at `x₀` if its composite `φ ∘ t` with a bundle map
`φ : V₁ → V₂`, `C^n` at `x₀`, is `C^n` at `x₀`, provided `φ x₀` has a continuous left inverse. This
is a converse of `ContMDiffWithinAt.clm_bundle_comp`. -/
theorem ContMDiffWithinAt.of_clm_bundle_comp [CompleteSpace F₁]
    [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {W : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle 𝕜 F W]
    {φ : Π x, V₁ x →L[𝕜] V₂ x} {t : Π x, W x →L[𝕜] V₁ x} {s : Set M} {x₀ : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ V₁ x →L[𝕜] V₂ x) x (φ x)) s x₀)
    (ht : ContMDiffWithinAt I (I.prod 𝓘(𝕜, F →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F₂) (E := fun x ↦ W x →L[𝕜] V₂ x) x ((φ x).comp (t x)))
        s x₀)
    (h : (φ x₀).HasLeftInverse) :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, F →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F₁) (E := fun x ↦ W x →L[𝕜] V₁ x) x (t x)) s x₀ := by
  rw [contMDiffWithinAt_hom_bundle] at ht ⊢
  refine ⟨contMDiffWithinAt_id, ?_⟩
  have hA := ((contMDiffWithinAt_hom_bundle _).1 hφ).2
  have h₀ := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := W) x₀
  have h₁ := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := V₁) x₀
  have h₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := V₂) x₀
  -- Composition with the coordinate reading of `φ` has a left inverse at `x₀`.
  obtain ⟨L, hL⟩ : (inCoordinates F₁ V₁ F₂ V₂ x₀ x₀ x₀ x₀ (φ x₀)).HasLeftInverse := by
    rw [inCoordinates_eq h₁ h₂]
    exact (h.comp_continuousLinearEquivalence).continuousLinearEquivalence_comp
  have key (x : M) (hx₀ : x ∈ (trivializationAt F W x₀).baseSet)
      (hx₁ : x ∈ (trivializationAt F₁ V₁ x₀).baseSet)
      (hx₂ : x ∈ (trivializationAt F₂ V₂ x₀).baseSet) :
      (inCoordinates F₁ V₁ F₂ V₂ x₀ x x₀ x (φ x)).comp (inCoordinates F W F₁ V₁ x₀ x x₀ x (t x)) =
        inCoordinates F W F₂ V₂ x₀ x x₀ x ((φ x).comp (t x)) := by
    ext w
    simp [inCoordinates_eq hx₀ hx₁, inCoordinates_eq hx₀ hx₂, inCoordinates_eq hx₁ hx₂,
      Trivialization.symm_apply_apply_mk _ hx₁]
  refine ContMDiffWithinAt.of_clm_apply (𝕜' := 𝕜)
    (ht.2.congr_of_eventuallyEq ?_ (key x₀ h₀ h₁ h₂)) hA.clm_postcomp
    ⟨L.postcomp F, fun T ↦ ContinuousLinearMap.ext fun w ↦ hL (T w)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt F W x₀).open_baseSet.mem_nhds h₀),
    mem_nhdsWithin_of_mem_nhds ((trivializationAt F₁ V₁ x₀).open_baseSet.mem_nhds h₁),
    mem_nhdsWithin_of_mem_nhds ((trivializationAt F₂ V₂ x₀).open_baseSet.mem_nhds h₂)]
    with x hx₀ hx₁ hx₂ using key x hx₀ hx₁ hx₂

/-- **Regularity through a split injective bundle map, for linear maps.** A field `t` of linear
maps `W → V₁` is `C^n` at `x₀` if its composite `φ ∘ t` with a bundle map `φ : V₁ → V₂`, `C^n` at
`x₀`, is `C^n` at `x₀`, provided `φ x₀` has a continuous left inverse. -/
theorem ContMDiffAt.of_clm_bundle_comp [CompleteSpace F₁]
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
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F₁) (E := fun x ↦ W x →L[𝕜] V₁ x) x (t x)) x₀ :=
  ContMDiffWithinAt.of_clm_bundle_comp hφ ht h
