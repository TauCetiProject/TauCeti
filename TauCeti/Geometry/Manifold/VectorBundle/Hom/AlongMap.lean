/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Families of linear maps along a map of the bases

Let `E₁ → B` and `E₂ → B'` be vector bundles, `f : B → B'` a map, and `ϕ x : E₁ x →L[𝕜] E₂ (f x)` a
family of linear maps along `f`, for instance the differentials of a map between manifolds. When
the model fibre of `E₁` is finite-dimensional, the regularity of the map of total spaces
`(x, v) ↦ (f x, ϕ x v)` gives that of the coordinate expressions
`ContinuousLinearMap.inCoordinates` of `ϕ`, as functions with values in the normed space of
operators between the model fibres
(`TauCeti.contMDiffAt_inCoordinates_of_forall_contMDiffAt`).

The case `f = id` is covered by `TauCeti.contMDiffAt_hom_bundle_iff`, in terms of the bundle of
linear maps.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B' → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- **Coordinates of a family of linear maps along a map.** Let `ϕ x : E₁ x →L[𝕜] E₂ (f x)`. If
the induced map of total spaces `(x, v) ↦ (f x, ϕ x v)` is `C^n` at every point over `x`, then the
coordinate expression of `ϕ` in the preferred trivializations at `x₀` and `y₀` is `C^n` at `x`, for
the operator norm, as soon as these trivializations are defined at `x` and `f x`. -/
theorem contMDiffAt_inCoordinates_of_forall_contMDiffAt [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB']
    {f : B → B'} {ϕ : ∀ x, E₁ x →L[𝕜] E₂ (f x)} {x₀ x : B} {y₀ : B'}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (hy : f x ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (hϕ : ∀ v : E₁ x, ContMDiffAt (IB.prod 𝓘(𝕜, F₁)) (IB'.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (f p.proj) (ϕ p.proj p.snd)) ⟨x, v⟩) :
    ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ y y₀ (f y) (ϕ y)) x := by
  refine contMDiffAt_clm_apply.2 fun w ↦ ?_
  let e₁ := trivializationAt F₁ E₁ x₀
  let e₂ := trivializationAt F₂ E₂ y₀
  -- The section `y ↦ e₁.symm y w` is `C^n` near `x`: read in `e₁`, it is constant.
  have hs : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ y (e₁.symm y w)) x := by
    rw [e₁.contMDiffAt_section_iff hx]
    refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_baseSet.mem_nhds hx] with y hy
    exact congr(Prod.snd $(e₁.apply_mk_symm hy w))
  have hcomp : ContMDiffAt IB (IB'.prod 𝓘(𝕜, F₂)) n
      (fun y ↦ TotalSpace.mk' F₂ (f y) (ϕ y (e₁.symm y w))) x := (hϕ (e₁.symm x w)).comp x hs
  have hbase : ContMDiffAt IB IB' n f x := (contMDiff_proj E₂ _).comp x hcomp
  -- Read the image of this section under the map of total spaces in `e₂`.
  refine ((e₂.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' F₂ (f y) (ϕ y (e₁.symm y w)))
    (e₂.mem_source.2 hy)).1 hcomp).2.congr_of_eventuallyEq ?_
  filter_upwards [e₁.open_baseSet.mem_nhds hx,
    hbase.continuousAt (e₂.open_baseSet.mem_nhds hy)] with y hy₁ hy₂
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e₁.symmL_apply hy₁, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy₂]

end TauCeti
