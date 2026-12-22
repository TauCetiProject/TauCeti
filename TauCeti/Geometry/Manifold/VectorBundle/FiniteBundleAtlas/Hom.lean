/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import TauCeti.Topology.VectorBundle.Hom

/-!
# Finite bundle atlases of derived bundles

The charts of a `TauCeti.FiniteBundleAtlas E M F V` serve as a finite bundle atlas of a second
fibre bundle `V'` whose preferred trivializations contain the closures of the chart domains
(`TauCeti.FiniteBundleAtlas.ofBaseSet`). This file uses this to build atlases of bundles
constructed from `V` and `V'`, so that function spaces of sections of these bundles are built on
the same charts as those of `V` and `V'`:

* the fibrewise product `V ×ᵇ V'` (`TauCeti.FiniteBundleAtlas.prod`), whose sections are read in
  each chart as the pair of the readings of their components
  (`TauCeti.FiniteBundleAtlas.coord_prod`);
* the bundle of continuous linear maps `x ↦ V₁ x →L[𝕜] V₂ x` of two vector bundles over a
  nontrivially normed field `𝕜` (`TauCeti.FiniteBundleAtlas.hom`), whose sections are read in
  each chart through `ContinuousLinearMap.inCoordinates` (`TauCeti.FiniteBundleAtlas.coord_hom`),
  so that applying a section of the hom bundle to a section of `V₁` is applying the chart readings
  pointwise (`TauCeti.FiniteBundleAtlas.coord_hom_apply`);
* the bundle `x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x` of `V`-valued one-forms
  (`TauCeti.FiniteBundleAtlas.tangentHom`), which needs no hypothesis because the preferred
  trivialization of the tangent bundle has the chart source as its base set.

Joint atlases of two bundles exist on every compact Hausdorff manifold
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.prod`: the atlas of `V ×ᵇ V'` on the charts of an atlas of `V`.
* `TauCeti.FiniteBundleAtlas.hom`: the atlas of the hom bundle of `V₁` and `V₂` on the charts of an
  atlas of `V₁`.
* `TauCeti.FiniteBundleAtlas.tangent`: the charts of an atlas of `V` as an atlas of the tangent
  bundle.
* `TauCeti.FiniteBundleAtlas.tangentHom`: the atlas of the bundle of `V`-valued one-forms on the
  charts of an atlas of `V`.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_prod`, `TauCeti.FiniteBundleAtlas.coord_hom`,
  `TauCeti.FiniteBundleAtlas.coord_hom_apply`, `TauCeti.FiniteBundleAtlas.coord_tangentHom`: the
  chart readings of sections of the derived bundles.
* `TauCeti.FiniteBundleAtlas.differentiableAt_coord_tangentHom_apply`: the reading of a
  differentiable one-form evaluated at a fixed model vector is differentiable.
* `TauCeti.FiniteBundleAtlas.coord_tangentHom_prod`: a one-form with values in `V ×ᵇ V'` is read
  in the charts of `A.prod h` as the `prod` of the readings of its components.
* `TauCeti.FiniteBundleAtlas.coord_hom_eq_coordChange`,
  `TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_coordChange`: on an overlap, the readings of a
  section of the hom bundle in two charts differ by the coordinate changes of both bundles, which
  for a `V`-valued one-form are the derivative of the chart transition and the coordinate change
  of `V` (`TauCeti.FiniteBundleAtlas.fderiv_transition`).
* `TauCeti.FiniteBundleAtlas.center_tangentHom`, `TauCeti.FiniteBundleAtlas.chart_tangentHom`,
  `TauCeti.FiniteBundleAtlas.image_tangentHom`,
  `TauCeti.FiniteBundleAtlas.overlap_tangentHom`, `TauCeti.FiniteBundleAtlas.transition_tangentHom`:
  the atlas of `V`-valued one-forms has the same centres, charts, chart images, overlaps and
  transitions as `A`.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold

universe u

namespace TauCeti

namespace FiniteBundleAtlas

section Fiber

variable {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {F' : Type*} [TopologicalSpace F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']

variable (A : FiniteBundleAtlas E M F V)

variable [∀ x, Zero (V x)] [∀ x, Zero (V' x)]

/-- The finite bundle atlas of the fibrewise product `V ×ᵇ V'` on the charts of a finite bundle
atlas of `V`, when the closures of the chart domains also lie in the base sets of the preferred
trivializations of `V'`. The preferred trivialization of `V ×ᵇ V'` is the product of those of `V`
and `V'`, with the intersection of their base sets as its base set. -/
@[expose, simps! n center dom]
def prod (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) :
    FiniteBundleAtlas E M (F × F') (V ×ᵇ V') :=
  A.ofBaseSet fun i ↦ subset_inter (A.closure_dom_subset_baseSet i) (h i)

section Prod

variable {A} {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet}

@[simp]
theorem chart_prod (i : Fin A.n) : (A.prod h).chart i = A.chart i :=
  rfl

@[simp]
theorem image_prod (i : Fin A.n) : (A.prod h).image i = A.image i :=
  image_ofBaseSet i

@[simp]
theorem overlap_prod (i i' : Fin A.n) : (A.prod h).overlap i i' = A.overlap i i' :=
  overlap_ofBaseSet i i'

end Prod

omit [∀ x, Zero (V x)] in
/-- The product atlas on the charts of `A.ofBaseSet h₁` is the atlas of the product bundle on the
charts of `A`. -/
@[simp]
theorem prod_ofBaseSet {F₁ : Type*} [TopologicalSpace F₁] {V₁ : M → Type*}
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
    [∀ x, Zero (V₁ x)]
    (h₁ : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₁ V₁ (A.center i)).baseSet)
    (h : ∀ i, closure ((A.ofBaseSet h₁).dom i) ⊆
      (trivializationAt F' V' ((A.ofBaseSet h₁).center i)).baseSet) :
    (A.ofBaseSet h₁).prod h =
      A.ofBaseSet (V' := V₁ ×ᵇ V') fun i ↦ subset_inter (h₁ i) (h i) :=
  (rfl)

/-- A section of `V ×ᵇ V'` read in a chart of `A.prod h` is the pair of its components read in the
corresponding charts of `A` and `A.ofBaseSet h`. -/
theorem coord_prod (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet)
    (i : Fin A.n) (s : ∀ x, (V ×ᵇ V') x) (y : E) :
    (A.prod h).coord i s y =
      (A.coord i (fun x ↦ (s x).1) y, (A.ofBaseSet h).coord i (fun x ↦ (s x).2) y) := by
  rw [coord_def (A.prod h) i, coord_def A i, coord_def (A.ofBaseSet h) i]
  rfl

end Fiber

section Hom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]

variable (A : FiniteBundleAtlas E M F₁ V₁)

/-- The finite bundle atlas of the bundle `x ↦ V₁ x →L[𝕜] V₂ x` of continuous linear maps on the
charts of a finite bundle atlas of `V₁`, when the closures of the chart domains also lie in the
base sets of the preferred trivializations of `V₂`. The preferred trivialization of the hom bundle
is built from those of `V₁` and `V₂`, with the intersection of their base sets as its base set
(`hom_trivializationAt_baseSet`). -/
@[expose, simps! n center dom]
def hom (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet) :
    FiniteBundleAtlas E M (F₁ →L[𝕜] F₂) (fun x ↦ V₁ x →L[𝕜] V₂ x) :=
  A.ofBaseSet fun i ↦ by
    rw [hom_trivializationAt_baseSet]
    exact subset_inter (A.closure_dom_subset_baseSet i) (h i)

section HomImage

variable {A} {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet}

@[simp]
theorem chart_hom (i : Fin A.n) : (A.hom (𝕜 := 𝕜) h).chart i = A.chart i :=
  rfl

@[simp]
theorem image_hom (i : Fin A.n) : (A.hom (𝕜 := 𝕜) h).image i = A.image i :=
  image_ofBaseSet i

@[simp]
theorem overlap_hom (i i' : Fin A.n) : (A.hom (𝕜 := 𝕜) h).overlap i i' = A.overlap i i' :=
  overlap_ofBaseSet i i'

end HomImage

variable (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

/-- The chart images of `A`, as an atlas of `V₂`, lie in those of the hom atlas. -/
theorem image_ofBaseSet_subset_image_hom (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ (A.hom (𝕜 := 𝕜) h).image i :=
  SetLike.coe_subset_coe.2 ((image_ofBaseSet i).trans (image_hom i).symm).le

/-- A section of the hom bundle read in a chart of `A.hom h` is its value at the corresponding
point of `M` expressed in the preferred trivializations of `V₁` and `V₂` at the centre of the
chart (`hom_trivializationAt_apply`). -/
theorem coord_hom (i : Fin A.n) (φ : ∀ x, V₁ x →L[𝕜] V₂ x) (y : E) :
    (A.hom h).coord i φ y =
      ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (A.center i) ((A.chart i).symm y)
        (A.center i) ((A.chart i).symm y) (φ ((A.chart i).symm y)) := by
  rw [coord_def (A.hom h) i, hom_trivializationAt_apply]
  rfl

/-- **Hom sections act chartwise over the base sets.** At every point `y` whose preimage under
chart `i` lies in the base sets of the trivializations of `V₁` and `V₂` at the centre of the chart,
applying the chart reading of a section `φ` of the hom bundle to the chart reading of a section `s`
of `V₁` gives the chart reading of the section `x ↦ φ x (s x)` of `V₂`. -/
theorem coord_hom_apply_of_mem_baseSet (i : Fin A.n) (φ : ∀ x, V₁ x →L[𝕜] V₂ x)
    (s : ∀ x, V₁ x) {y : E} (h₁ : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (h₂ : (A.chart i).symm y ∈ (trivializationAt F₂ V₂ (A.center i)).baseSet) :
    (A.hom h).coord i φ y (A.coord i s y) = (A.ofBaseSet h).coord i (fun x ↦ φ x (s x)) y := by
  rw [coord_hom, ContinuousLinearMap.inCoordinates_eq h₁ h₂, coord_def, coord_def (A.ofBaseSet h) i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, Trivialization.symm_apply_apply_mk _ h₁,
    Trivialization.continuousLinearEquivAt_apply]
  rfl

/-- **Hom sections act chartwise.** On the image of a chart, applying the chart reading of a
section `φ` of the hom bundle to the chart reading of a section `s` of `V₁` gives the chart reading
of the section `x ↦ φ x (s x)` of `V₂`. -/
theorem coord_hom_apply (i : Fin A.n) (φ : ∀ x, V₁ x →L[𝕜] V₂ x) (s : ∀ x, V₁ x) {y : E}
    (hy : y ∈ A.image i) :
    (A.hom h).coord i φ y (A.coord i s y) = (A.ofBaseSet h).coord i (fun x ↦ φ x (s x)) y := by
  have hdom := A.symm_mem_dom hy
  exact A.coord_hom_apply_of_mem_baseSet h i φ s (A.dom_subset_baseSet i hdom)
    (h i (subset_closure hdom))

/-- **Change of chart for hom sections.** On the overlap of charts `i` and `i'`, the reading in
chart `i'` of a section of the hom bundle is its reading in chart `i` at the transition point,
precomposed with the coordinate change of `V₁` and followed by the coordinate change of `V₂`. -/
theorem coord_hom_eq_coordChange {i i' : Fin A.n} (φ : ∀ x, V₁ x →L[𝕜] V₂ x) {y : E}
    (hy : y ∈ A.overlap i i') :
    (A.hom h).coord i' φ y =
      ((trivializationAt F₂ V₂ (A.center i)).coordChangeL 𝕜 (trivializationAt F₂ V₂ (A.center i'))
          ((A.chart i').symm y) : F₂ →L[𝕜] F₂).comp
        (((A.hom h).coord i φ (A.transition i i' y)).comp
          ((A.triv i').coordChangeL 𝕜 (A.triv i) ((A.chart i').symm y) : F₁ →L[𝕜] F₁)) := by
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := A.mem_overlap.1 hy
  rw [transition_chart A hx', coord_hom, coord_hom,
    (A.chart i').left_inv (A.dom_subset_chart_source i' hx'),
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  exact ContinuousLinearMap.inCoordinates_eq_coordChangeL_comp _ (A.dom_subset_baseSet i' hx')
    (A.dom_subset_baseSet i hx) (h i' (subset_closure hx')) (h i (subset_closure hx))

end Hom

section Tangent

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

variable (A : FiniteBundleAtlas E M F V)

/-- The charts of a finite bundle atlas of `V` as a finite bundle atlas of the tangent bundle of
`M`. No hypothesis is needed: the preferred trivialization of the tangent bundle at a point has
the source of the preferred chart as its base set (`TangentBundle.trivializationAt_baseSet`). -/
abbrev tangent : FiniteBundleAtlas E M E (TangentSpace 𝓘(ℝ, E)) :=
  A.ofBaseSet A.closure_dom_subset_source

/-- On the overlap of charts `i` and `i'`, the derivative of the chart transition is the
coordinate change of the tangent bundle between the trivializations of the two charts. -/
theorem fderiv_transition {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    fderiv ℝ (A.transition i i') y =
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i')).coordChangeL ℝ
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)) ((A.chart i').symm y) :
          E →L[ℝ] E) := by
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := A.mem_overlap.1 hy
  have hs : x ∈ (A.chart i).source := A.dom_subset_chart_source i hx
  have hs' : x ∈ (A.chart i').source := A.dom_subset_chart_source i' hx'
  -- Near the point, the chart transition is the transition of the preferred extended charts, so
  -- its derivative is the coordinate change of the tangent bundle.
  have heq : A.transition i i' =ᶠ[nhds (A.chart i' x)]
      extChartAt 𝓘(ℝ, E) (A.center i) ∘ (extChartAt 𝓘(ℝ, E) (A.center i')).symm := by
    filter_upwards [(A.image i').isOpen.mem_nhds (A.mem_image.2 ⟨x, hx', rfl⟩)] with y hy
    obtain ⟨x', hx'', rfl⟩ := A.mem_image.1 hy
    rw [transition_chart A hx'']
    simp [(A.chart i').left_inv (A.dom_subset_chart_source i' hx'')]
  have hT : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i')).baseSet ∩
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)).baseSet := by
    simpa using ⟨hs', hs⟩
  have hcoord : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i')).coordChangeL ℝ
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)) x : E →L[ℝ] E) =
        tangentCoordChange 𝓘(ℝ, E) (A.center i') (A.center i) x :=
    (tangentBundleCore 𝓘(ℝ, E) M).trivializationAt_coordChangeL hT
  rw [(A.chart i').left_inv hs', hcoord, heq.fderiv_eq, tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_coe,
    Function.id_comp]

end Tangent

section TangentHom

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable (A : FiniteBundleAtlas E M F V)

/-- The finite bundle atlas of the bundle `x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x` of `V`-valued
one-forms on the charts of a finite bundle atlas of `V`. -/
abbrev tangentHom :
    FiniteBundleAtlas E M (E →L[ℝ] F) (fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :=
  A.tangent.hom A.closure_dom_subset_baseSet

/-- The chart centres of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem center_tangentHom (i : Fin A.n) : A.tangentHom.center i = A.center i :=
  (A.tangent.hom_center (𝕜 := ℝ) A.closure_dom_subset_baseSet i).trans
    (A.ofBaseSet_center A.closure_dom_subset_source i)

/-- The charts of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem chart_tangentHom (i : Fin A.n) : A.tangentHom.chart i = A.chart i :=
  (chart_hom (A := A.tangent) i).trans (chart_ofBaseSet i)

/-- The chart images of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem image_tangentHom (i : Fin A.n) : A.tangentHom.image i = A.image i :=
  (image_hom (A := A.tangent) i).trans (image_ofBaseSet i)

/-- The image of chart `i` is read from the base set of the trivialization of `V`-valued
one-forms. -/
theorem image_subset_target_inter_preimage_baseSet_tangentHom (i : Fin A.n) :
    (A.image i : Set E) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet := by
  simpa only [image_tangentHom, chart_tangentHom] using
    A.tangentHom.image_subset_target_inter_preimage_baseSet i

/-- The chart overlaps of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem overlap_tangentHom (i i' : Fin A.n) : A.tangentHom.overlap i i' = A.overlap i i' :=
  (overlap_hom (A := A.tangent) i i').trans (overlap_ofBaseSet i i')

/-- The chart transitions of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem transition_tangentHom (i i' : Fin A.n) :
    A.tangentHom.transition i i' = A.transition i i' :=
  (transition_ofBaseSet (A := A.tangent) i i').trans (transition_ofBaseSet i i')

/-- The base set of the trivialization of one-forms of chart `i` consists of the points of the chart
source in the base set of the trivialization of `V`. -/
theorem mem_tangentHom_triv_baseSet_iff {i : Fin A.n} {x : M} :
    x ∈ (A.tangentHom.triv i).baseSet ↔ x ∈ (A.chart i).source ∧ x ∈ (A.triv i).baseSet := by
  simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet, mem_inter_iff]
  -- The centres of the one-form atlas are those of `A`, by definition.
  exact Iff.rfl

/-- A `V`-valued one-form read in a chart of `A.tangentHom` is its value at the corresponding point
of `M` expressed in the preferred trivializations of the tangent bundle and of `V` at the centre
of the chart. -/
theorem coord_tangentHom (i : Fin A.n) (ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) (y : E) :
    A.tangentHom.coord i ω y =
      ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) F V (A.center i)
        ((A.chart i).symm y) (A.center i) ((A.chart i).symm y) (ω ((A.chart i).symm y)) :=
  A.tangent.coord_hom A.closure_dom_subset_baseSet i ω y

/-- On the image of a chart, applying the chart reading of a `V`-valued one-form `ω` to the chart
reading of a vector field `v` gives the chart reading of the section `x ↦ ω x (v x)` of `V`. -/
theorem coord_tangentHom_apply (i : Fin A.n) (ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)
    (v : ∀ x, TangentSpace 𝓘(ℝ, E) x) {y : E} (hy : y ∈ A.image i) :
    A.tangentHom.coord i ω y (A.tangent.coord i v y) = A.coord i (fun x ↦ ω x (v x)) y :=
  A.tangent.coord_hom_apply A.closure_dom_subset_baseSet i ω v
    (A.tangent.mem_image.2 (A.mem_image.1 hy))

/-- If a one-form is differentiable at a point, its reading evaluated at a fixed model
vector `v` is differentiable at the corresponding chart point. -/
theorem differentiableAt_coord_tangentHom_apply
    [ContMDiffVectorBundle 1 (E →L[ℝ] F) (fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) 𝓘(ℝ, E)]
    (i : Fin A.n) (v : E)
    {η : Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    {y : E} (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hη : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] F)) (fun x ↦
      TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] V y) x (η x))
      ((A.chart i).symm y)) :
    DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z v) y := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart i).symm y :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas E (A.center i)) hy.1
  have hd := ((A.tangentHom.triv i).mdifferentiableAt_section_iff 𝓘(ℝ, E) η hy.2).1 hη
  rw [funext (A.tangentHom.coord_def i η), chart_tangentHom]
  exact (hd.comp y hsymm).differentiableAt.clm_apply (differentiableAt_const v)

/-- For a `𝕜`-vector bundle `V`, the reading of the one-form `c • θ` in chart `i` is `c` times the
reading of `θ`, for every scalar `c : 𝕜`. -/
theorem coord_tangentHom_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [∀ x, Module 𝕜 (V x)] [∀ x, SMulCommClass ℝ 𝕜 (V x)]
    [∀ x, ContinuousConstSMul 𝕜 (V x)] [VectorBundle 𝕜 F V] (i : Fin A.n) (c : 𝕜)
    (θ : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) (y : E) :
    A.tangentHom.coord i (c • θ) y = c • A.tangentHom.coord i θ y := by
  rw [coord_tangentHom, coord_tangentHom]
  exact ContinuousLinearMap.inCoordinates_smul _ _

/-- **Change of chart for one-forms.** On the overlap of charts `i` and `i'`, the reading in chart
`i'` of a `V`-valued one-form is its reading in chart `i` at the transition point, precomposed with
the derivative of the chart transition and followed by the coordinate change of `V`. -/
theorem coord_tangentHom_eq_coordChange {i i' : Fin A.n}
    (ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) {y : E} (hy : y ∈ A.overlap i i') :
    A.tangentHom.coord i' ω y =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((A.tangentHom.coord i ω (A.transition i i' y)).comp
          (fderiv ℝ (A.transition i i') y)) := by
  rw [A.fderiv_transition hy, ← transition_ofBaseSet (F' := E) (V' := TangentSpace 𝓘(ℝ, E))
    (h := A.closure_dom_subset_source)]
  exact A.tangent.coord_hom_eq_coordChange A.closure_dom_subset_baseSet ω
    (A.tangent.mem_overlap.2 (A.mem_overlap.1 hy))

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V' : M → Type*}
  [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]

/-- On the image of a chart, a one-form with values in `V ×ᵇ V'` is read in the chart of
`A.prod h` as the pair of the readings of its two components in the charts of `A` and of
`A.ofBaseSet h`. -/
theorem coord_tangentHom_prod
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) (i : Fin A.n)
    (ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] (V ×ᵇ V') x) {y : E} (hy : y ∈ A.image i) :
    (A.prod h).tangentHom.coord i ω y =
      (A.tangentHom.coord i (fun x ↦ (ContinuousLinearMap.fst ℝ (V x) (V' x)).comp (ω x)) y).prod
        ((A.ofBaseSet h).tangentHom.coord i
          (fun x ↦ (ContinuousLinearMap.snd ℝ (V x) (V' x)).comp (ω x)) y) := by
  have hx := A.symm_mem_dom hy
  refine ((A.prod h).coord_tangentHom i ω y).trans ?_
  rw [A.coord_tangentHom, ((A.ofBaseSet h).coord_tangentHom i _ y : _)]
  exact ContinuousLinearMap.inCoordinates_prod_eq (A.dom_subset_baseSet i hx)
    (h i (subset_closure hx)) _

end TangentHom

end FiniteBundleAtlas

end TauCeti
