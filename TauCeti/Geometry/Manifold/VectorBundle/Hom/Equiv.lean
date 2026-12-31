/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Applying the inverses of a family of bundle isomorphisms

Let `Φ m : E₁ (b m) ≃L[𝕜] E₂ (b m)` be continuous linear equivalences between the fibres of two
vector bundles along a base map `b : M → B`. If `Φ` is `C^n`, as a family of continuous linear maps,
then the inverses `(Φ m).symm` carry `C^n` families of vectors `v m : E₂ (b m)` to `C^n` families,
and, for `n ≠ 0`, differentiable families to differentiable families. All statements only use the
regularity of `Φ` and `v` at the point or on the set considered. For `Φ` itself, the corresponding
statements are Mathlib's `ContMDiffWithinAt.clm_bundle_apply` and its variants.

For isomorphisms which are linear over a larger field, such as complex linear isomorphisms of
bundles over a real manifold, apply the results to `(Φ m).restrictScalars' 𝕜`.

## Main results

* `ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply`: the inverses preserve families which
  are `C^n` within a set at a point; the versions at a point, on a set and everywhere follow.
* `ContMDiffWithinAt.mdifferentiableWithinAt_clm_bundle_symm_apply`: the inverses preserve families
  which are differentiable within a set at a point; the version at a point follows.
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
  {b : M → B} {Φ : ∀ m, E₁ (b m) ≃L[𝕜] E₂ (b m)} {v : ∀ m, E₂ (b m)} {s : Set M} {x : M}

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` within a set at a
point, then the inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply
    (hΦ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) s x)
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (v m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) s x := by
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe] using
    (hΦ.clm_bundle_inverse ContinuousLinearMap.isInvertible_equiv).clm_bundle_apply hv

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` at a point, then the
inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffAt.contMDiffAt_clm_bundle_symm_apply
    (hΦ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) x)
    (hv : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (v m)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) x :=
  ContMDiffWithinAt.contMDiffWithinAt_clm_bundle_symm_apply hΦ hv

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` on a set, then the
inverses carry families of vectors that are `C^n` there to such families. -/
theorem ContMDiffOn.contMDiffOn_clm_bundle_symm_apply
    (hΦ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) s)
    (hv : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (v m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) s :=
  fun m hm ↦ (hΦ m hm).contMDiffWithinAt_clm_bundle_symm_apply (hv m hm)

/-- If a family of continuous linear equivalences along a base map `b` is `C^n`, then the inverses
carry `C^n` families of vectors to `C^n` families. -/
theorem ContMDiff.contMDiff_clm_bundle_symm_apply
    (hΦ : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))))
    (hv : ContMDiff IM (IB.prod 𝓘(𝕜, F₂)) n (fun m ↦ TotalSpace.mk' F₂ (b m) (v m))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁)) n
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) :=
  fun m ↦ (hΦ m).contMDiffAt_clm_bundle_symm_apply (hv m)

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` within a set at a
point, `n ≠ 0`, then the inverses carry families of vectors that are differentiable there to such
families. -/
theorem ContMDiffWithinAt.mdifferentiableWithinAt_clm_bundle_symm_apply
    (hΦ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) s x) (hn : n ≠ 0)
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₂))
      (fun m ↦ TotalSpace.mk' F₂ (b m) (v m)) s x) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₁))
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) s x := by
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe] using
    ((hΦ.clm_bundle_inverse ContinuousLinearMap.isInvertible_equiv).mdifferentiableWithinAt
      hn).clm_bundle_apply hv

/-- If a family of continuous linear equivalences along a base map `b` is `C^n` at a point, `n ≠ 0`,
then the inverses carry families of vectors that are differentiable there to such families. -/
theorem ContMDiffAt.mdifferentiableAt_clm_bundle_symm_apply
    (hΦ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun m ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b m)
        (Φ m : E₁ (b m) →L[𝕜] E₂ (b m))) x) (hn : n ≠ 0)
    (hv : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₂)) (fun m ↦ TotalSpace.mk' F₂ (b m) (v m)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₁))
      (fun m ↦ TotalSpace.mk' F₁ (b m) ((Φ m).symm (v m))) x := by
  rw [← mdifferentiableWithinAt_univ] at hv ⊢
  exact ContMDiffWithinAt.mdifferentiableWithinAt_clm_bundle_symm_apply hΦ hn hv
