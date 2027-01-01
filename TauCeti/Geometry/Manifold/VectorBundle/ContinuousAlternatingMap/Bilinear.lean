/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Data.Fin.VecNotation

/-!
# Families of bilinear maps given by alternating maps of two vectors

Let `E₁` and `E₂` be vector bundles over `B`, and let `α m : E₁ (b m) [⋀^Fin 2]→L[𝕜] E₂ (b m)` be a
`C^n` family of alternating maps of two vectors over a map `b : N → B`. Then the bilinear maps
`(v, w) ↦ α m (v, w)` are a `C^n` family in the bundle `Hom(E₁, Hom(E₁, E₂))`
(`TauCeti.contMDiffAt_bilinear_of_continuousAlternatingMap_bundle`). For the tangent bundle these
are the flat maps of a two-form. The converse is
`TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear`, in
`TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N] {b : N → B}

/-- A family of bilinear maps along a map `b : N → B` whose values are given by a `C^n` family of
alternating maps of two vectors is a `C^n` family of bilinear maps. This is the converse of
`TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear`, along a map. -/
theorem contMDiffAt_bilinear_of_continuousAlternatingMap_bundle
    {α : ∀ m, E₁ (b m) [⋀^Fin 2]→L[𝕜] E₂ (b m)}
    {β : ∀ m, E₁ (b m) →L[𝕜] E₁ (b m) →L[𝕜] E₂ (b m)} {m₀ : N}
    (hα : ContMDiffAt J (IB.prod 𝓘(𝕜, F₁ [⋀^Fin 2]→L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ [⋀^Fin 2]→L[𝕜] F₂)
        (E := fun x ↦ E₁ x [⋀^Fin 2]→L[𝕜] E₂ x) (b m) (α m)) m₀)
    (hβ : ∀ m v w, β m v w = α m ![v, w]) :
    ContMDiffAt J (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₁ →L[𝕜] F₂)) n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁ →L[𝕜] F₂)
        (E := fun x ↦ E₁ x →L[𝕜] E₁ x →L[𝕜] E₂ x) (b m) (β m)) m₀ := by
  have hα' := (contMDiffAt_continuousAlternatingMap_bundle _).1 hα
  rw [contMDiffAt_hom_bundle]
  refine ⟨hα'.1, ?_⟩
  -- In coordinates, the bilinear map is `flatL` applied to the alternating map.
  refine ((ContinuousAlternatingMap.flatL 𝕜 F₁ F₂).contDiff.comp_contMDiffAt
    hα'.2).congr_of_eventuallyEq ?_
  let e := FiberBundle.trivializationAt F₁ E₁ (b m₀)
  let e' := FiberBundle.trivializationAt F₂ E₂ (b m₀)
  filter_upwards [hα'.1.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ (b m₀))),
    hα'.1.continuousAt.preimage_mem_nhds
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ (b m₀)))]
    with m (hm : b m ∈ e.baseSet) (hm' : b m ∈ e'.baseSet)
  ext v w
  have hv : (fun i ↦ e.symmL 𝕜 (b m) (![v, w] i)) = ![e.symm (b m) v, e.symm (b m) w] := by
    rw [← e.symmL_apply (R := 𝕜) hm v, ← e.symmL_apply (R := 𝕜) hm w]
    exact Matrix.comp_vec2 (e.symmL 𝕜 (b m)) v w
  rw [inCoordinates_apply_eq₂ hm hm hm', hβ, Function.comp_apply,
    ContinuousAlternatingMap.flatL_apply_apply, ← hv]
  simp [ContinuousAlternatingMap.inCoordinates, Function.comp_def, e]

end TauCeti
