/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Inverses of a family of bundle isomorphisms, locally

Let `Φ m : E₁ (b m) ≃L[𝕜] E₂ (b m)` be continuous linear equivalences between the fibres of two
vector bundles along a base map `b : M → B`. If `Φ` is `C^n` within a set at a point, at a point or
on a set, as a family of continuous linear maps, then so is the family of the inverses
`(Φ m).symm`. These are the local versions of `ContMDiff.clm_bundle_equiv_symm`.

With Mathlib's `ContMDiffAt.clm_bundle_apply` and `MDifferentiableAt.clm_bundle_apply`, and their
variants, it follows that the inverses carry `C^n` families of vectors to `C^n` families and, for
`n ≠ 0`, differentiable families to differentiable families.

For isomorphisms which are linear over a larger field, such as complex linear isomorphisms of
bundles over a real manifold, apply the results to `(Φ m).restrictScalars' 𝕜`.

## Main results

* `ContMDiffWithinAt.clm_bundle_equiv_symm`, `ContMDiffAt.clm_bundle_equiv_symm` and
  `ContMDiffOn.clm_bundle_equiv_symm`: the inverses are as regular as the isomorphisms.
-/

public section

open Bundle
open scoped ContDiff Manifold

variable {𝕜 B F₁ F₂ M : Type*} {n : ℕ∞ω}
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [CompleteSpace F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b : M → B} {Φ : ∀ m, E₁ (b m) ≃L[𝕜] E₂ (b m)} {s : Set M} {x : M}

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` within a set at a
point, then so is the family of their inverses. -/
theorem ContMDiffWithinAt.clm_bundle_equiv_symm
    (hΦ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n (fun m ↦
      TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun x ↦ E₂ x →L[𝕜] E₁ x) (b m)
        ((Φ m).symm : E₂ (b m) →L[𝕜] E₁ (b m))) s x := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    hΦ.clm_bundle_inverse ContinuousLinearMap.isInvertible_equiv

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` at a point, then so
is the family of their inverses. -/
theorem ContMDiffAt.clm_bundle_equiv_symm
    (hΦ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n (fun m ↦
      TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun x ↦ E₂ x →L[𝕜] E₁ x) (b m)
        ((Φ m).symm : E₂ (b m) →L[𝕜] E₁ (b m))) x :=
  ContMDiffWithinAt.clm_bundle_equiv_symm hΦ

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` on a set, then so is
the family of their inverses. -/
theorem ContMDiffOn.clm_bundle_equiv_symm
    (hΦ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n (fun m ↦
      TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun x ↦ E₂ x →L[𝕜] E₁ x) (b m)
        ((Φ m).symm : E₂ (b m) →L[𝕜] E₁ (b m))) s :=
  fun m hm ↦ (hΦ m hm).clm_bundle_equiv_symm
