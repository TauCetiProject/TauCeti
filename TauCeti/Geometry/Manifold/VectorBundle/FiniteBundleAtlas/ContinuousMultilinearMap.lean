/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Topology.VectorBundle.ContinuousMultilinearMap

/-!
# Finite bundle atlases of bundles of continuous multilinear maps

Let `A` be a finite bundle atlas of a vector bundle `V₁` over a nontrivially normed field `𝕜`,
let `V₂` be a second vector bundle such that the closures of the chart domains of `A` lie in the
base sets of the preferred trivializations of `V₂`, and let `ι` be a finite index type. The charts
of `A` then form a finite bundle atlas of the bundle
`x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)` of continuous multilinear maps
(`TauCeti.FiniteBundleAtlas.continuousMultilinearMap`), since its preferred trivialization at a
point has the intersection of the base sets of those of `V₁` and `V₂` as its base set. In each
chart a section of this bundle reads through `ContinuousMultilinearMap.inCoordinates`
(`TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap`), so that applying a section of the
bundle to `ι` sections of `V₁` is applying the chart readings pointwise
(`TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap_apply`). This is the multilinear
counterpart of the atlas `TauCeti.FiniteBundleAtlas.hom` of the hom bundle, and lets function
spaces of multilinear coefficient sections be built on the same charts as those of `V₁` and `V₂`.

## Main definitions

* `TauCeti.FiniteBundleAtlas.continuousMultilinearMap`: the finite bundle atlas of the bundle of
  continuous multilinear maps on the charts of `A`.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap`: the chart reading of a section of
  the bundle of continuous multilinear maps.
* `TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap_apply`: multilinear sections act
  chartwise.
-/

public section

noncomputable section

open Bundle Set

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]

variable (A : FiniteBundleAtlas E M F₁ V₁)

variable (𝕜 ι) in
/-- The finite bundle atlas of the bundle `x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)`
of continuous multilinear maps on the charts of a finite bundle atlas of `V₁`, when the closures of
the chart domains also lie in the base sets of the preferred trivializations of `V₂`. The preferred
trivialization of the bundle of multilinear maps is built from those of `V₁` and `V₂`, with the
intersection of their base sets as its base set
(`FiberBundle.trivializationAt_continuousMultilinearMap_baseSet`). -/
@[expose, simps! n center dom]
def continuousMultilinearMap
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet) :
    FiniteBundleAtlas E M (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)) :=
  A.ofBaseSet fun i ↦ by
    rw [FiberBundle.trivializationAt_continuousMultilinearMap_baseSet]
    exact subset_inter (A.closure_dom_subset_baseSet i) (h i)

section Image

variable {A} {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet}

@[simp]
theorem chart_continuousMultilinearMap (i : Fin A.n) :
    (A.continuousMultilinearMap 𝕜 ι h).chart i = A.chart i :=
  rfl

@[simp]
theorem image_continuousMultilinearMap (i : Fin A.n) :
    (A.continuousMultilinearMap 𝕜 ι h).image i = A.image i :=
  image_ofBaseSet i

@[simp]
theorem overlap_continuousMultilinearMap (i i' : Fin A.n) :
    (A.continuousMultilinearMap 𝕜 ι h).overlap i i' = A.overlap i i' :=
  overlap_ofBaseSet i i'

end Image

variable (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

/-- A section of the bundle of continuous multilinear maps read in a chart of
`A.continuousMultilinearMap 𝕜 ι h` is its value at the corresponding point of `M` expressed in the
preferred trivializations of `V₁` and `V₂` at the centre of the chart. -/
theorem coord_continuousMultilinearMap (i : Fin A.n)
    (φ : ∀ x, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)) (y : E) :
    (A.continuousMultilinearMap 𝕜 ι h).coord i φ y =
      ContinuousMultilinearMap.inCoordinates F₁ F₂ (A.center i) ((A.chart i).symm y)
        (A.center i) ((A.chart i).symm y) (φ ((A.chart i).symm y)) := by
  rw [coord_def (A.continuousMultilinearMap 𝕜 ι h) i,
    FiberBundle.trivializationAt_continuousMultilinearMap_apply]
  -- The chart of `A.continuousMultilinearMap 𝕜 ι h` is that of `A` by definition.
  rfl

/-- **Multilinear sections act chartwise.** On the image of a chart, applying the chart reading of
a section `φ` of the bundle of continuous multilinear maps to the chart readings of sections `s l`
of `V₁` gives the chart reading of the section `x ↦ φ x (fun l ↦ s l x)` of `V₂`. -/
theorem coord_continuousMultilinearMap_apply (i : Fin A.n)
    (φ : ∀ x, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V₁ x) (V₂ x)) (s : ι → ∀ x, V₁ x) {y : E}
    (hy : y ∈ A.image i) :
    (A.continuousMultilinearMap 𝕜 ι h).coord i φ y (fun l ↦ A.coord i (s l) y) =
      (A.ofBaseSet h).coord i (fun x ↦ φ x fun l ↦ s l x) y := by
  have hdom := A.symm_mem_dom hy
  have h₁ : (A.chart i).symm y ∈ (A.triv i).baseSet := A.dom_subset_baseSet i hdom
  have h₂ : (A.chart i).symm y ∈ (trivializationAt F₂ V₂ (A.center i)).baseSet :=
    h i (subset_closure hdom)
  rw [coord_continuousMultilinearMap, ContinuousMultilinearMap.inCoordinates_eq F₁ F₂ h₁ h₂,
    coord_def (A.ofBaseSet h) i]
  simp only [coord_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_symm_apply,
    Trivialization.symm_apply_apply_mk _ h₁, Trivialization.continuousLinearEquivAt_apply]
  -- The chart and trivialization of `A.ofBaseSet h` are those of `A` and of `V₂` by definition.
  rfl

end FiniteBundleAtlas

end TauCeti
