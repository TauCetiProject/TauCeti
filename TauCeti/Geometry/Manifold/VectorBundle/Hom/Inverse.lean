/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Fibrewise inverses of invertible bundle maps with incomplete fibres

Let `E₁` and `E₂` be vector bundles over `B`, and let `ϕ m : E₁ (b m) → E₂ (b m)` be a `C^n` family
of continuous linear maps over a map `b : M → B`. If the model fibre of `E₁` is complete, then
invertibility of `ϕ x` implies that the inverses `(ϕ m).inverse` depend `C^n` on `m` at `x`
(`ContMDiffAt.clm_bundle_inverse`). Without completeness the invertible maps need not form an open
set. This file shows that the conclusion still holds for `n ≤ ∞` if `ϕ m` is invertible for all `m`
near `x` (`ContMDiffAt.clm_bundle_inverse_of_eventually_isInvertible`), in particular if every
`ϕ m` is invertible (`ContMDiff.clm_bundle_inverse_of_forall_isInvertible`). This is the bundle form
of `ContinuousLinearMap.contDiffOn_inverse`.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

variable {𝕜 B F₁ F₂ M : Type*} {n : ℕ∞} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [∀ x, IsTopologicalAddGroup (E₁ x)]
  [∀ x, ContinuousSMul 𝕜 (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [∀ x, IsTopologicalAddGroup (E₂ x)]
  [∀ x, ContinuousSMul 𝕜 (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b : M → B} {ϕ : ∀ m, E₁ (b m) →L[𝕜] E₂ (b m)} {s : Set M} {x : M}

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, `n ≤ ∞`, over a base
map `b : M → B`, with `ϕ x` invertible and `ϕ m` invertible for all `m ∈ s` near `x`. Then the
fibrewise inverses `(ϕ m).inverse` depend `C^n` on `m` within `s` at `x`. The fibres need not be
complete; if those of `E₁` are, `ContMDiffWithinAt.clm_bundle_inverse` only needs `ϕ x` to be
invertible. -/
theorem ContMDiffWithinAt.clm_bundle_inverse_of_eventually_isInvertible
    (hϕ : CMDiffAt[s] n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)) x)
    (hx : (ϕ x).IsInvertible) (hs : ∀ᶠ m in 𝓝[s] x, (ϕ m).IsInvertible) :
    CMDiffAt[s] n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) x := by
  simp only [contMDiffWithinAt_hom_bundle, ContinuousLinearMap.inCoordinates_inverse] at hϕ ⊢
  have h₁ := mem_baseSet_trivializationAt F₁ E₁ (b x)
  have h₂ := mem_baseSet_trivializationAt F₂ E₂ (b x)
  have hinv := ContinuousLinearMap.contDiffOn_inverse (n := n) _
    ((ContinuousLinearMap.isInvertible_inCoordinates_iff h₁ h₂).2 hx)
  refine ⟨hϕ.1, (hinv.contMDiffWithinAt.comp' x hϕ.2).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin ?_)⟩
  -- Near `x`, the coordinate expression of `ϕ m` is invertible because `ϕ m` is.
  have hb := hϕ.1.continuousWithinAt
  filter_upwards [hs, hb ((trivializationAt F₁ E₁ (b x)).open_baseSet.mem_nhds h₁),
    hb ((trivializationAt F₂ E₂ (b x)).open_baseSet.mem_nhds h₂)] with m hm hm₁ hm₂
  exact (ContinuousLinearMap.isInvertible_inCoordinates_iff hm₁ hm₂).2 hm

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, `n ≤ ∞`, over a base
map `b : M → B`, and invertible for all `m` near `x`. Then the fibrewise inverses `(ϕ m).inverse`
depend `C^n` on `m` at `x`. The fibres need not be complete; if those of `E₁` are,
`ContMDiffAt.clm_bundle_inverse` only needs `ϕ x` to be invertible. -/
theorem ContMDiffAt.clm_bundle_inverse_of_eventually_isInvertible
    (hϕ : CMDiffAt n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)) x)
    (hx : ∀ᶠ m in 𝓝 x, (ϕ m).IsInvertible) :
    CMDiffAt n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) x :=
  ContMDiffWithinAt.clm_bundle_inverse_of_eventually_isInvertible hϕ hx.self_of_nhds
    (hx.filter_mono nhdsWithin_le_nhds)

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, `n ≤ ∞`, over a base
map `b : M → B`, and all invertible. Then the fibrewise inverses `(ϕ m).inverse` depend `C^n` on
`m`. The fibres need not be complete; if those of `E₁` are, `ContMDiff.clm_bundle_inverse` also
covers the analytic case. -/
theorem ContMDiff.clm_bundle_inverse_of_forall_isInvertible
    (hϕ : CMDiff n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)))
    (hinv : ∀ m, (ϕ m).IsInvertible) :
    CMDiff n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) :=
  fun x ↦ (hϕ x).clm_bundle_inverse_of_eventually_isInvertible (.of_forall hinv)
