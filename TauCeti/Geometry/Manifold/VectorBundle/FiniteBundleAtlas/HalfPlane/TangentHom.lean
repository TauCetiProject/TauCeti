/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.HalfPlane.Hom
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# One-forms over bases with boundary, read in half-plane charts

Let `M` be a `C¹` manifold modelled on the closed upper half-plane, for instance a surface with
boundary, and let `A` be a finite bundle atlas of a real vector bundle `V → M`. The charts of `A`
are also charts of the tangent bundle of `M` (`TauCeti.FiniteBundleAtlas.halfTangent`) and of the
bundle `x ↦ T_x M →L[ℝ] V x` of `V`-valued one-forms
(`TauCeti.FiniteBundleAtlas.halfTangentHom`), with the same chart images, overlaps and chart
transitions. This is the atlas in which the `Lᵖ` one-forms produced by a first-order operator on
sections of `V` are read, the analogue for bases with boundary of
`TauCeti.FiniteBundleAtlas.tangentHom`.

At an interior point of the overlap of two charts, read in `ℂ`, the chart transition is
differentiable, and its derivative is the coordinate change of the tangent bundle between the two
charts (`TauCeti.FiniteBundleAtlas.fderiv_halfTransition`): at such a point the closed upper
half-plane is a neighbourhood, so the derivative within it that defines the tangent bundle is the
ordinary derivative. Hence a `V`-valued one-form `ω` read in two charts satisfies
`ωᵢ' = g ∘ ωᵢ ∘ dτ`, for the coordinate change `g` of `V` and the chart transition `τ`
(`TauCeti.FiniteBundleAtlas.halfCoord_halfTangentHom_eq_coordChange`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.halfTangent`: the charts of `A` as an atlas of the tangent bundle.
* `TauCeti.FiniteBundleAtlas.halfTangentHom`: the charts of `A` as an atlas of `V`-valued
  one-forms.

## Main results

* `TauCeti.FiniteBundleAtlas.fderiv_halfTransition`: on the interiors of the overlaps, the
  derivative of a chart transition is the coordinate change of the tangent bundle.
* `TauCeti.FiniteBundleAtlas.halfCoord_halfTangentHom`,
  `TauCeti.FiniteBundleAtlas.halfCoord_halfTangentHom_apply`: the reading of a `V`-valued one-form
  in a chart, and its value on the reading of a vector field.
* `TauCeti.FiniteBundleAtlas.halfCoord_halfTangentHom_eq_coordChange`: the change of chart for
  `V`-valued one-forms.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti

namespace FiniteBundleAtlas

section Transition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V)

/-- **The derivative of a chart transition is the coordinate change of the tangent bundle.** At an
interior point of the overlap of charts `i` and `i'`, read in `ℂ`, the derivative of the chart
transition from chart `i'` to chart `i` is the coordinate change of the tangent bundle from the
trivialization at the centre of chart `i'` to the one at the centre of chart `i`. -/
theorem fderiv_halfTransition [IsManifold closedUpperHalfPlaneModel 1 M] {i i' : Fin A.n}
    {z : ℂ} (hz : z ∈ A.halfOverlap i i') :
    fderiv ℝ (A.halfTransition i i') z =
      ((trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel) (A.center i')).coordChangeL ℝ
        (trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel) (A.center i))
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : ℂ →L[ℝ] ℂ) := by
  obtain ⟨hov, hz0⟩ := A.mem_halfOverlap.1 hz
  obtain ⟨hdom, hdom'⟩ := A.symm_mem_dom_of_mem_overlap hov
  have hT : (A.chart i').symm (closedUpperHalfPlaneModel.symm z) ∈
      (trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel) (A.center i')).baseSet ∩
        (trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel) (A.center i)).baseSet := by
    simpa using ⟨A.dom_subset_chart_source i' hdom', A.dom_subset_chart_source i hdom⟩
  have hz' : extChartAt closedUpperHalfPlaneModel (A.center i')
      ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) = z := by
    rw [extChartAt_center_apply, (A.chart i').right_inv (A.closure_image_subset_target i'
      (subset_closure (A.overlap_subset_image i i' hov))),
      coe_closedUpperHalfPlaneModel_symm_of_im_nonneg hz0.le]
  -- At a point of positive imaginary part the closed upper half-plane is a neighbourhood, so the
  -- derivative within it, which defines the tangent coordinate change, is the derivative.
  have hnhds : range closedUpperHalfPlaneModel ∈ 𝓝 z := by
    rw [range_closedUpperHalfPlaneModel]
    exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz0)
      fun _ hw ↦ le_of_lt hw
  have hcoord : ((trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel)
      (A.center i')).coordChangeL ℝ
        (trivializationAt ℂ (TangentSpace closedUpperHalfPlaneModel) (A.center i))
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : ℂ →L[ℝ] ℂ) =
        tangentCoordChange closedUpperHalfPlaneModel (A.center i') (A.center i)
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) :=
    (tangentBundleCore closedUpperHalfPlaneModel M).trivializationAt_coordChangeL hT
  rw [hcoord, tangentCoordChange_def, hz', fderivWithin_of_mem_nhds hnhds,
    halfTransition_eq_extChartAt_comp]

end Transition

section TangentHom

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V)

/-- The charts of a finite bundle atlas over the closed upper half-plane, as a finite bundle atlas
of the tangent bundle of `M`. No hypothesis is needed: the preferred trivialization of the tangent
bundle at a point has the source of the preferred chart as its base set
(`TangentBundle.trivializationAt_baseSet`). -/
abbrev halfTangent :
    FiniteBundleAtlas ClosedUpperHalfPlane M ℂ (TangentSpace closedUpperHalfPlaneModel) :=
  A.ofBaseSet A.closure_dom_subset_source

/-- The finite bundle atlas of the bundle `x ↦ T_x M →L[ℝ] V x` of `V`-valued one-forms on the
charts of a finite bundle atlas of `V` over the closed upper half-plane. -/
abbrev halfTangentHom : FiniteBundleAtlas ClosedUpperHalfPlane M (ℂ →L[ℝ] F)
    (fun x ↦ TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x) :=
  A.halfTangent.hom A.closure_dom_subset_baseSet

/-- The chart centres of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem center_halfTangentHom (i : Fin A.n) : A.halfTangentHom.center i = A.center i :=
  (A.halfTangent.hom_center (𝕜 := ℝ) A.closure_dom_subset_baseSet i).trans
    (A.ofBaseSet_center A.closure_dom_subset_source i)

/-- The charts of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem chart_halfTangentHom (i : Fin A.n) : A.halfTangentHom.chart i = A.chart i :=
  (chart_hom (A := A.halfTangent) i).trans (chart_ofBaseSet i)

/-- The chart images of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem image_halfTangentHom (i : Fin A.n) : A.halfTangentHom.image i = A.image i :=
  (image_hom (A := A.halfTangent) i).trans (image_ofBaseSet i)

/-- The atlas of `V`-valued one-forms has the interiors of the chart images of `A`. -/
@[simp]
theorem halfImage_halfTangentHom (i : Fin A.n) :
    A.halfTangentHom.halfImage i = A.halfImage i :=
  (A.halfTangent.halfImage_hom A.closure_dom_subset_baseSet i).trans (A.halfImage_ofBaseSet i)

/-- The chart overlaps of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem overlap_halfTangentHom (i i' : Fin A.n) :
    A.halfTangentHom.overlap i i' = A.overlap i i' :=
  (overlap_hom (A := A.halfTangent) i i').trans (overlap_ofBaseSet i i')

/-- The interiors of the chart overlaps of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem halfOverlap_halfTangentHom (i i' : Fin A.n) :
    A.halfTangentHom.halfOverlap i i' = A.halfOverlap i i' :=
  Set.ext fun _ ↦ (mem_halfOverlap (A := A.halfTangentHom) (i := i) (i' := i')).trans <| by
    rw [overlap_halfTangentHom]
    exact (mem_halfOverlap (A := A)).symm

/-- The chart transitions of the atlas of `V`-valued one-forms are those of `A`. -/
@[simp]
theorem transition_halfTangentHom (i i' : Fin A.n) :
    A.halfTangentHom.transition i i' = A.transition i i' :=
  (transition_ofBaseSet (A := A.halfTangent) i i').trans (transition_ofBaseSet i i')

/-- The chart transitions of the atlas of `V`-valued one-forms, read in `ℂ`, are those of `A`. -/
@[simp]
theorem halfTransition_halfTangentHom (i i' : Fin A.n) :
    A.halfTangentHom.halfTransition i i' = A.halfTransition i i' :=
  funext fun z ↦ (halfTransition_def (A := A.halfTangentHom) i i' z).trans <| by
    rw [transition_halfTangentHom, halfTransition_def]

/-- A `V`-valued one-form read in chart `i` of `A.halfTangentHom`, at a point `z` of `ℂ`, is its
value at the corresponding point of `M` expressed in the preferred trivializations of the tangent
bundle and of `V` at the centre of the chart. -/
theorem halfCoord_halfTangentHom (i : Fin A.n)
    (ω : ∀ x, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x) (z : ℂ) :
    A.halfTangentHom.halfCoord i ω z =
      ContinuousLinearMap.inCoordinates ℂ (TangentSpace closedUpperHalfPlaneModel) F V
        (A.center i) ((A.chart i).symm (closedUpperHalfPlaneModel.symm z)) (A.center i)
        ((A.chart i).symm (closedUpperHalfPlaneModel.symm z))
        (ω ((A.chart i).symm (closedUpperHalfPlaneModel.symm z))) :=
  (halfCoord_def (A := A.halfTangentHom) i ω z).trans
    (A.halfTangent.coord_hom A.closure_dom_subset_baseSet i ω _)

/-- On the image of chart `i`, applying the reading of a `V`-valued one-form `ω` to the reading of
a vector field `v` gives the reading of the section `x ↦ ω x (v x)` of `V`. -/
theorem halfCoord_halfTangentHom_apply (i : Fin A.n)
    (ω : ∀ x, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x)
    (v : ∀ x, TangentSpace closedUpperHalfPlaneModel x) {z : ℂ}
    (hz : closedUpperHalfPlaneModel.symm z ∈ A.image i) :
    A.halfTangentHom.halfCoord i ω z (A.halfTangent.halfCoord i v z) =
      A.halfCoord i (fun x ↦ ω x (v x)) z :=
  A.halfTangent.halfCoord_hom_apply A.closure_dom_subset_baseSet i ω v
    (A.halfTangent.mem_image.2 (A.mem_image.1 hz))

/-- **Change of chart for one-forms.** At an interior point of the overlap of charts `i` and `i'`,
read in `ℂ`, the reading in chart `i'` of a `V`-valued one-form is its reading in chart `i` at the
transition point, precomposed with the derivative of the chart transition and followed by the
coordinate change of `V`. -/
theorem halfCoord_halfTangentHom_eq_coordChange {i i' : Fin A.n}
    (ω : ∀ x, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x) {z : ℂ}
    (hz : z ∈ A.halfOverlap i i') :
    A.halfTangentHom.halfCoord i' ω z =
      ((A.triv i).coordChangeL ℝ (A.triv i')
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        ((A.halfTangentHom.halfCoord i ω (A.halfTransition i i' z)).comp
          (fderiv ℝ (A.halfTransition i i') z)) := by
  rw [A.fderiv_halfTransition hz, halfCoord_def (A := A.halfTangentHom) (i := i'),
    halfCoord_def (A := A.halfTangentHom) (i := i), symm_halfTransition,
    ← transition_ofBaseSet (F' := ℂ) (V' := TangentSpace closedUpperHalfPlaneModel)
      (h := A.closure_dom_subset_source)]
  exact A.halfTangent.coord_hom_eq_coordChange A.closure_dom_subset_baseSet ω
    (A.halfTangent.mem_overlap.2 (A.mem_overlap.1 (A.mem_halfOverlap.1 hz).1))

end TangentHom

end FiniteBundleAtlas

end TauCeti
