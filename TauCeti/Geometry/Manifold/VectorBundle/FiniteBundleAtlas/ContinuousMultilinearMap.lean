/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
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

For the tangent bundle in place of `V₁` no hypothesis is needed, and the charts of an atlas of `V`
form an atlas of the bundle `Mult^j(TM, V)` of `V`-valued covariant tensors of rank `j`
(`TauCeti.FiniteBundleAtlas.tangentMultilinear`). Its readings for `j + 1` are those of the bundle
of one-forms with values in `Mult^j(TM, V)`, through the constant isometry which uncurries the
first variable (`TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_succ`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.continuousMultilinearMap`: the finite bundle atlas of the bundle of
  continuous multilinear maps on the charts of `A`.
* `TauCeti.FiniteBundleAtlas.tangentMultilinear`: the atlas of the bundle of `V`-valued covariant
  tensors of rank `j` on the charts of an atlas of `V`.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap`: the chart reading of a section of
  the bundle of continuous multilinear maps.
* `TauCeti.FiniteBundleAtlas.coord_continuousMultilinearMap_apply`: multilinear sections act
  chartwise.
* `TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_apply`: the chart reading of a covariant
  tensor.
* `TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_zero`,
  `TauCeti.FiniteBundleAtlas.coord_tangentMultilinear_succ`: the chart readings of tensors of rank
  `0` are those of sections of `V`, and the readings of tensors of rank `j + 1` are those of
  one-forms with values in the tensors of rank `j`, through constant isometries.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold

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

section Tangent

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable (A : FiniteBundleAtlas E M F V) (j : ℕ)

/-- The finite bundle atlas of the bundle `Mult^j(TM, V)` of `V`-valued covariant tensors of rank
`j` on the charts of a finite bundle atlas of `V`. -/
abbrev tangentMultilinear :
    FiniteBundleAtlas E M (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) :=
  A.tangent.continuousMultilinearMap ℝ (Fin j) A.closure_dom_subset_baseSet

/-- The chart centres of the atlas of `V`-valued covariant tensors are those of `A`. -/
@[simp]
theorem center_tangentMultilinear (i : Fin A.n) :
    (A.tangentMultilinear j).center i = A.center i :=
  (A.tangent.continuousMultilinearMap_center (𝕜 := ℝ) (ι := Fin j)
    A.closure_dom_subset_baseSet i).trans (A.ofBaseSet_center A.closure_dom_subset_source i)

/-- The charts of the atlas of `V`-valued covariant tensors are those of `A`. -/
@[simp]
theorem chart_tangentMultilinear (i : Fin A.n) : (A.tangentMultilinear j).chart i = A.chart i :=
  (chart_continuousMultilinearMap (A := A.tangent) i).trans (chart_ofBaseSet i)

/-- The chart images of the atlas of `V`-valued covariant tensors are those of `A`. -/
@[simp]
theorem image_tangentMultilinear (i : Fin A.n) : (A.tangentMultilinear j).image i = A.image i :=
  (image_continuousMultilinearMap (A := A.tangent) i).trans (image_ofBaseSet i)

/-- The atlases of tensors of rank `j + 1` and of one-forms with values in the tensors of rank `j`
have the same chart images. -/
theorem image_tangentMultilinear_succ (i : Fin A.n) :
    (A.tangentMultilinear (j + 1)).image i = (A.tangentMultilinear j).tangentHom.image i :=
  (A.image_tangentMultilinear (j + 1) i).trans
    (((A.tangentMultilinear j).image_tangentHom i).trans (A.image_tangentMultilinear j i)).symm

variable {A} in
/-- If the chart images of `A` are convex, so are those of the atlas of covariant tensors. -/
theorem convex_image_tangentMultilinear (hA : ∀ i, Convex ℝ (A.image i : Set E))
    (i : Fin (A.tangentMultilinear j).n) :
    Convex ℝ ((A.tangentMultilinear j).image i : Set E) :=
  -- The charts of the tensor atlas are those of `A`, so its index type is `Fin A.n`.
  (congrArg (fun U : TopologicalSpace.Opens E ↦ Convex ℝ (U : Set E))
    (A.image_tangentMultilinear j i)).mpr (hA i)

variable {j}

/-- On the image of a chart, a `V`-valued covariant tensor is read in a chart of
`A.tangentMultilinear j` by applying it to the vectors with the given coordinates and reading the
value in the chart of `A`. -/
theorem coord_tangentMultilinear_apply (i : Fin A.n)
    (φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)) (y : E)
    (u : Fin j → E) :
    (A.tangentMultilinear j).coord i φ y u =
      (A.triv i).continuousLinearMapAt ℝ ((A.chart i).symm y) (φ ((A.chart i).symm y) fun l ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)).symmL ℝ ((A.chart i).symm y)
          (u l)) := by
  rw [A.tangent.coord_continuousMultilinearMap A.closure_dom_subset_baseSet i φ y]
  exact ContinuousMultilinearMap.inCoordinates_apply ..

/-- Reading tensors of rank `0`: the reading of the tensor with value `s x` is the reading of `s`,
through the constant identification of rank-`0` tensors on the model space with their values. -/
theorem coord_tangentMultilinear_zero (i : Fin A.n) (s : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    (A.tangentMultilinear 0).coord i
        (fun x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ _ (s x)) y =
      (continuousMultilinearCurryFin0 ℝ E F).symm (A.coord i s y) := by
  ext u
  rw [coord_tangentMultilinear_apply,
    A.coord_eq_continuousLinearMapAt (A.dom_subset_baseSet i (A.symm_mem_dom hy))]
  simp

/-- **Separating the first variable in charts.** Let `ω` be a one-form with values in the tensors
of rank `j`, and let `φ` be the tensor field of rank `j + 1` with
`φ(u₀, u₁, …, u_j) = ω(u₀)(u₁, …, u_j)`. On the image of a chart, the reading of `φ` is obtained
from that of `ω` through the constant isometry which uncurries the first variable on the model
space. -/
theorem coord_tangentMultilinear_succ (i : Fin A.n)
    {ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hφ : ∀ x u, φ x u = ω x (u 0) (Fin.tail u)) {y : E} (hy : y ∈ A.image i) :
    (A.tangentMultilinear (j + 1)).coord i φ y =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm
        ((A.tangentMultilinear j).tangentHom.coord i ω y) := by
  have hx := A.symm_mem_dom hy
  have hb : (A.chart i).symm y ∈ ((A.tangentMultilinear j).triv i).baseSet :=
    (A.tangentMultilinear j).dom_subset_baseSet i hx
  ext u
  rw [coord_tangentMultilinear_apply, hφ, (A.tangentMultilinear j).coord_tangentHom i ω y,
    continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.comp_apply]
  -- The trivialization of the tensors of rank `j` acts by reading in coordinates, and the centres
  -- and charts of `A.tangentMultilinear j` are those of `A` by definition.
  exact (congrArg (· (Fin.tail u))
    (((A.tangentMultilinear j).triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) hb _)).symm

end Tangent

end FiniteBundleAtlas

end TauCeti
