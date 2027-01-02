/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.HalfPlane.TangentHom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# First-order operators on Sobolev sections over surfaces with boundary

Let `M` be a `C¹` manifold modelled on the closed upper half-plane, for instance a compact surface
with boundary, let `V → M` be a `C¹` real vector bundle with finite-dimensional model fibre `F`,
and let `A` be a finite bundle atlas. Let `L : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F` be a leading part and,
for each chart `i`, let `Zᵢ` be a zeroth-order term, smooth up to the real axis on the chart
image. If the formula `L (d uᵢ) + Zᵢ uᵢ` is compatible with the change of charts, it defines a
bounded operator

`W^{1,p}(V) → Lᵖ(T*M ⊗ V)`

from the Sobolev space `TauCeti.BorderedSobolevSection A p 1` of sections to the space
`TauCeti.BorderedSobolevSection A.halfTangentHom p 0` of `Lᵖ` one-forms with values in `V`, for
every `1 ≤ p ≤ ∞` (`TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL`). Here `uᵢ` are the chart
data of a Sobolev section on the interiors in `ℂ` of the chart images, and their weak derivative
replaces the derivative. Compatibility with the change of charts asks, at the interior points of
the overlap of two charts, for the coordinate change `g` of `V` and the chart transition `τ`, that

* `L (g ∘ X ∘ dτ) = g ∘ L X ∘ dτ` for every `X`, and
* `L (d (g v)) + Zᵢ' (g v) = g ∘ Zᵢ v ∘ dτ` for every `v`.

When `M` and `V` are smooth and an operator `D` from sections of `V` to `V`-valued one-forms
reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹` sections, the realization agrees with `D` on
them (`TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL_ofContMDiffSection`).

This is the analogue over bases with boundary of `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`.
A real Cauchy–Riemann operator on a bundle over a compact Riemann surface with boundary is the case
where `L` is the complex antilinear part `∂bar`; its realization on the sections with totally real
boundary values is the operator `D_F` of the Fredholm theory with totally real boundary conditions.
Nothing in this file refers to the boundary: the chart data live on the interiors of the chart
images, whose union has full measure, and the Sobolev components control the functions up to the
real axis.

The compatibility of the chart formula rests on the weak chain and Leibniz rules for the chart data
on the interiors of the overlaps (`TauCeti.FiniteBundleAtlas.halfChartDerivL_ae_halfOverlap`), where
the chart transitions are `C¹` with derivative the coordinate change of the tangent bundle.

## Main definitions

* `TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL`: the bounded realization of
  `L (d uᵢ) + Zᵢ uᵢ` from `W^{1,p}` sections to `Lᵖ` one-forms over a base with boundary.

## Main results

* `TauCeti.FiniteBundleAtlas.halfSectionChartData_coordChange_halfTangentHom_apply`: the coordinate
  change of the chart data of one-forms is `η ↦ g ∘ η ∘ dτ`.
* `TauCeti.FiniteBundleAtlas.halfChartDerivL_ae_halfOverlap`: the weak derivatives of the chart data
  of an order-one Sobolev section in two charts are related by the chain and Leibniz rules.
* `TauCeti.FiniteBundleAtlas.chartValueL_borderedFirstOrderSobolevL_ae`: in chart `i` the
  realization is `L (Duᵢ) + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `TauCeti.FiniteBundleAtlas.chartValueL_borderedFirstOrderSobolevL_ofContMDiffSection_ae`,
  `TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL_ofContMDiffSection`: on `C¹` sections the
  realization is the operator it realizes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators on `W^{k,p}_F(Σ, E)`, Definition C.1.5).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

namespace TauCeti

namespace FiniteBundleAtlas

/-! ### The chart data of one-forms -/

section ChartData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V)

/-- The chart images of the chart data of `V`-valued one-forms are the interiors of the chart
images of `A`. -/
theorem halfSectionChartData_image_halfTangentHom (i : Fin A.n) :
    (A.halfTangentHom.halfSectionChartData.image i : Set ℂ) = A.halfImage i :=
  congrArg SetLike.coe (A.halfImage_halfTangentHom i)

/-- The chart overlaps of the chart data of `V`-valued one-forms are the interiors of the chart
overlaps of `A`. -/
theorem halfSectionChartData_overlap_halfTangentHom (i i' : Fin A.n) :
    A.halfTangentHom.halfSectionChartData.overlap i i' = A.halfOverlap i i' :=
  A.halfOverlap_halfTangentHom i i'

/-- On the interior of an overlap, the chart transitions of the chart data of `V`-valued one-forms
are those of `A`. -/
theorem halfSectionChartData_transition_halfTangentHom {i i' : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfOverlap i i') :
    A.halfTangentHom.halfSectionChartData.transition i i' z = A.halfTransition i i' z :=
  (halfSectionChartData_transition_of_mem (A := A.halfTangentHom) (i := i) (i' := i')
    (by rwa [halfOverlap_halfTangentHom])).trans (congrFun (A.halfTransition_halfTangentHom i i') z)

/-- Almost everywhere on a chart image of the chart data of one-forms is almost everywhere on the
interior of the corresponding chart image of `A`. -/
theorem ae_halfImage_halfTangentHom_iff (i : Fin A.n) {P : ℂ → Prop} :
    (∀ᵐ z ∂volume.restrict (A.halfTangentHom.halfSectionChartData.image i : Set ℂ), P z) ↔
      ∀ᵐ z ∂volume.restrict (A.halfImage i : Set ℂ), P z := by
  rw [halfSectionChartData_image_halfTangentHom]

/-- Almost everywhere on an overlap of the chart data of one-forms is almost everywhere on the
interior of the corresponding overlap of `A`. -/
theorem ae_halfOverlap_halfTangentHom_iff (i i' : Fin A.n) {P : ℂ → Prop} :
    (∀ᵐ z ∂volume.restrict (A.halfTangentHom.halfSectionChartData.overlap i i'), P z) ↔
      ∀ᵐ z ∂volume.restrict (A.halfOverlap i i'), P z := by
  rw [halfSectionChartData_overlap_halfTangentHom]

/-- At an interior point of the overlap of charts `i` and `i'`, the coordinate change of the chart
data of `V`-valued one-forms is `η ↦ g ∘ η ∘ dτ`, for the coordinate change `g` of `V` and the
chart transition `τ`. -/
theorem halfSectionChartData_coordChange_halfTangentHom_apply {i i' : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfOverlap i i') (η : ℂ →L[ℝ] F) :
    A.halfTangentHom.halfSectionChartData.coordChange i i' z η =
      ((A.triv i).coordChangeL ℝ (A.triv i')
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        (η.comp (fderiv ℝ (A.halfTransition i i') z)) := by
  have hz' : z ∈ A.halfTangentHom.halfOverlap i i' := by rwa [halfOverlap_halfTangentHom]
  -- the section equal to `η` in the trivialization of chart `i`
  set s : ∀ x, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x :=
    fun x ↦ (A.halfTangentHom.triv i).symm x η
  have hs : A.halfTangentHom.halfCoord i s (A.halfTransition i i' z) = η := by
    rw [halfCoord_def (A := A.halfTangentHom) (i := i)]
    refine A.halfTangentHom.coord_triv_symm η ?_
    rw [image_halfTangentHom, symm_halfTransition]
    exact A.overlap_subset_image i' i (A.transition_mem_overlap (A.mem_halfOverlap.1 hz).1)
  have h := halfCoord_eq_coordChange (A := A.halfTangentHom) (i := i) (i' := i') s hz'
  rw [halfTransition_halfTangentHom, A.halfCoord_halfTangentHom_eq_coordChange s hz, hs] at h
  rw [halfSectionChartData_coordChange_of_mem (A := A.halfTangentHom) (i := i) (i' := i') hz']
  exact h.symm

end ChartData

/-! ### Weak derivatives of chart data on overlaps -/

section WeakOverlap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The chain and Leibniz rules for chart data on overlaps.** At almost every interior point of
the overlap of charts `i` and `i'`, the weak derivative of the chart data in chart `i'` of an
order-one Sobolev section is that of `z ↦ g z (uᵢ (τ z))`, for the coordinate change `g` of `V`
and the chart transition `τ`. -/
theorem halfChartDerivL_ae_halfOverlap (w : BorderedSobolevSection A p 1) (i i' : Fin A.n) :
    ∀ᵐ z ∂volume.restrict (A.halfOverlap i i'),
      A.halfSectionChartData.chartDerivL volume p i' w z =
        ((A.triv i).coordChangeL ℝ (A.triv i')
            ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
          ((A.halfSectionChartData.chartDerivL volume p i w (A.halfTransition i i' z)).comp
            (fderiv ℝ (A.halfTransition i i') z)) +
        (fderiv ℝ (fun y ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) : F →L[ℝ] F)) z).flip
          (A.halfSectionChartData.chartValueL volume p 1 i w (A.halfTransition i i' z)) := by
  let O : TopologicalSpace.Opens ℂ := ⟨A.halfOverlap i i', A.isOpen_halfOverlap i i'⟩
  have hC := A.aeTransition_halfSectionChartData
  have hτ :=
    (A.halfSectionChartData.hasWeakFDerivOn_chartValueL volume p i w).comp_contDiffOn_diffeo
      (U := O) (A.contDiffOn_halfTransition i i')
      (fun z hz ↦ by
        rw [A.fderiv_halfTransition hz]
        exact ContinuousLinearEquiv.toLinearEquiv _ |>.isUnit_det'.ne_zero)
      fun z hz ↦ A.halfOverlap_subset_halfImage i' i (A.halfTransition_mem_halfOverlap hz)
  have hprod := hτ.contDiffOn_clm_apply_of_ne_zero (A.contDiffOn_coordChangeL_halfOverlap i i')
    one_ne_zero
  have hcompat : ∀ᵐ z ∂volume.restrict (O : Set ℂ), ((A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F)
        (A.halfSectionChartData.chartValueL volume p 1 i w (A.halfTransition i i' z)) =
      A.halfSectionChartData.chartValueL volume p 1 i' w z := by
    filter_upwards [(A.halfSectionChartData.compatible_iff volume p 1).1
      (SectionChartData.compatible_of_mem hC w.property i i'),
      ae_restrict_mem (A.isOpen_halfOverlap i i').measurableSet] with z h hz
    rw [A.halfSectionChartData_coordChange_of_mem hz,
      A.halfSectionChartData_transition_of_mem hz] at h
    exact h.symm
  -- `O` is the interior of the overlap as an open set, and the chart image of the chart data is
  -- the interior of the image of chart `i'`; the ascription states the inclusion in `Opens ℂ`.
  have hO : O ≤ A.halfSectionChartData.image i' := A.halfOverlap_subset_halfImage i i'
  exact ((A.halfSectionChartData.hasWeakFDerivOn_chartValueL volume p i' w).mono hO).ae_eq
    (hprod.congr_ae hcompat)

end WeakOverlap

/-! ### The realization -/

section Realization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (L : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F) {Z : Fin A.n → ℂ → F →L[ℝ] ℂ →L[ℝ] F}
  (hZ : ∀ i, ContDiffOn ℝ ∞ (Z i) (A.halfChartSet i))

/-- The zeroth-order term `Zᵢ` in chart `i`, applied to the components of an order-one tuple: the
multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by the coefficient `Zᵢ`, smooth up to the real axis,
after forgetting the weak derivative of each component. -/
private def halfZeroOrderL (i : Fin A.n) :
    A.halfSectionChartData.SobolevData volume p 1 →L[ℝ]
      (Fin (finrank ℝ (ℂ →L[ℝ] F)) → Wkp volume (A.halfSectionChartData.image i) p 0) :=
  (Wkp.contDiffOnCLMApplyL (Omega := A.halfSectionChartData.image i)
    (A.uniqueDiffOn_halfChartSet i) (A.isCompact_closure_halfImage i)
    (A.closure_halfImage_subset_halfChartSet i) 0 (finBasis ℝ F)
    (finBasis ℝ (ℂ →L[ℝ] F)) (hZ i)).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.halfSectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp volume (A.halfSectionChartData.image i) p 1) i))

omit [IsManifold closedUpperHalfPlaneModel 1 M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- The components of the zeroth-order term are, almost everywhere, those of `Zᵢ` applied to the
chart data. -/
private theorem halfZeroOrderL_apply_ae (i : Fin A.n)
    (w : A.halfSectionChartData.SobolevData volume p 1) :
    ∀ᵐ z ∂volume.restrict (A.halfImage i : Set ℂ), ∀ c,
      Wkp.value 0 (halfZeroOrderL A p hZ i w c) z =
        (finBasis ℝ (ℂ →L[ℝ] F)).repr
          (Z i z (A.halfSectionChartData.chartValueL volume p 1 i w z)) c := by
  refine ae_all_iff.2 fun c ↦ ?_
  have hvalues :
      (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL
        (mu := volume) (Omega := A.halfSectionChartData.image i) (p := p) 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.halfSectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp volume (A.halfSectionChartData.image i) p 1) i) w) =
        fun j ↦ Wkp.lowerOrderL 0 (w i j) := by
    funext j
    simp only [ContinuousLinearMap.coe_piMap', Pi.map_apply]
    -- The explicit chart-data index keeps the native product-space instances aligned.
    exact congrArg (fun u : Fin (finrank ℝ F) → Wkp volume (A.halfSectionChartData.image i) p 1 ↦
      Wkp.lowerOrderL 0 (u j)) (ContinuousLinearMap.proj_apply (R := ℝ)
        (φ := fun i : Fin A.halfSectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp volume (A.halfSectionChartData.image i) p 1) i w)
  have hz := Wkp.value_contDiffOnCLMApplyL_ae (mu := volume)
    (Omega := A.halfSectionChartData.image i) (p := p) (g := Z i)
    (A.uniqueDiffOn_halfChartSet i) (A.isCompact_closure_halfImage i)
    (A.closure_halfImage_subset_halfChartSet i) 0 (finBasis ℝ F)
    (finBasis ℝ (ℂ →L[ℝ] F)) (hZ i) (fun j ↦ Wkp.lowerOrderL 0 (w i j)) c
  -- the chart value of the lowered tuple is that of `w` (`chartValueL_lowerOrderL`)
  filter_upwards [hz, A.halfSectionChartData.chartValueL_apply_ae volume p 0 i
    (fun i j ↦ Wkp.lowerOrderL 0 (w i j))] with z hz hv
  simp only [halfZeroOrderL, ContinuousLinearMap.comp_apply, hvalues, hz,
    ← A.halfSectionChartData.chartValueL_lowerOrderL volume p 0 i w, hv]

/-- The `c`th component in chart `i` of the realization, on the interior of the image of chart
`i`: the `c`th component of `L` applied to the weak derivative of `uᵢ`, plus that of `Zᵢ` applied to
`uᵢ`. -/
private def halfChartL (i : Fin A.n) (c : Fin (finrank ℝ (ℂ →L[ℝ] F))) :
    A.halfSectionChartData.SobolevData volume p 1 →L[ℝ]
      Lp ℝ p (volume.restrict (A.halfSectionChartData.image i : Set ℂ)) :=
  (((LinearMap.toContinuousLinearMap ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp L).compLpL p
      _).comp (A.halfSectionChartData.chartDerivL volume p i) +
    (ContinuousLinearMap.proj c).comp (halfZeroOrderL A p hZ i)

/-- The components of the realization, before restricting to Sobolev sections. -/
private def halfDataL :
    A.halfSectionChartData.SobolevData volume p 1 →L[ℝ]
      A.halfTangentHom.halfSectionChartData.SobolevData volume p 0 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (halfSectionChartData_image_halfTangentHom A i).le 0).comp
      (halfChartL A p L hZ i c)

omit [IsManifold closedUpperHalfPlaneModel 1 M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- The `c`th component of the realization is, almost everywhere on the interior of the chart
image, the coordinate of `L` applied to the weak derivative plus `Zᵢ` applied to the chart value. -/
private theorem halfChartL_ae (i : Fin A.n) (c : Fin (finrank ℝ (ℂ →L[ℝ] F)))
    (w : A.halfSectionChartData.SobolevData volume p 1) :
    (halfChartL A p L hZ i c w : ℂ → ℝ) =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] fun z ↦
      (finBasis ℝ (ℂ →L[ℝ] F)).coord c (L (A.halfSectionChartData.chartDerivL volume p i w z)) +
        (finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (Z i z (A.halfSectionChartData.chartValueL volume p 1 i w z)) := by
  filter_upwards [Lp.coeFn_add ((((LinearMap.toContinuousLinearMap
      ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp L).compLpL p _)
        (A.halfSectionChartData.chartDerivL volume p i w)) (halfZeroOrderL A p hZ i w c),
    ContinuousLinearMap.coeFn_compLpL (p := p)
      (μ := volume.restrict (A.halfSectionChartData.image i : Set ℂ))
      ((LinearMap.toContinuousLinearMap ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp L)
      (A.halfSectionChartData.chartDerivL volume p i w),
    halfZeroOrderL_apply_ae A p hZ i w] with z h₁ h₂ h₃
  simp only [halfChartL, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h₁, Pi.add_apply, h₂, ← Wkp.value_zero (halfZeroOrderL A p hZ i w c), h₃ c]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply]

/-- In chart `i`, the chart data of the realization of an order-one tuple `w` are
`L (Duᵢ) + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of `w` and `Duᵢ` is their weak
derivative `chartDerivL`. -/
private theorem chartValueL_halfDataL_ae (w : A.halfSectionChartData.SobolevData volume p 1)
    (i : Fin A.n) :
    A.halfTangentHom.halfSectionChartData.chartValueL volume p 0 i (halfDataL A p L hZ w)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] fun z ↦
        L (A.halfSectionChartData.chartDerivL volume p i w z) +
          Z i z (A.halfSectionChartData.chartValueL volume p 1 i w z) := by
  have h₀ := (ae_halfImage_halfTangentHom_iff A i).1
    (A.halfTangentHom.halfSectionChartData.chartValueL_apply_ae volume p 0 i
      (halfDataL A p L hZ w))
  have hres := (ae_halfImage_halfTangentHom_iff A i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (halfSectionChartData_image_halfTangentHom A i).le 0
      (halfChartL A p L hZ i c w)
  filter_upwards [h₀, hres, ae_all_iff.2 fun c ↦ halfChartL_ae A p L hZ i c w] with z h₁ h₂ h₃
  rw [h₁]
  calc
    _ = ∑ c, ((finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (L (A.halfSectionChartData.chartDerivL volume p i w z)) +
        (finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (Z i z (A.halfSectionChartData.chartValueL volume p 1 i w z))) •
        finBasis ℝ (ℂ →L[ℝ] F) c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact congrArg (· • _) ((h₂ c).trans ((congrArg
        (fun f : Lp ℝ p (volume.restrict (A.halfSectionChartData.image i : Set ℂ)) ↦
          (f : ℂ → ℝ) z)
        (Wkp.value_zero (halfChartL A p L hZ i c w))).trans (h₃ c)))
    _ = _ := by
      simp only [Basis.coord_apply, ← add_apply, ← map_add, Basis.sum_repr]

variable (hL : ∀ ⦃i i' : Fin A.n⦄ ⦃z : ℂ⦄, z ∈ A.halfOverlap i i' → ∀ X : ℂ →L[ℝ] F,
    L (((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.halfTransition i i') z))) =
      ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        ((L X).comp (fderiv ℝ (A.halfTransition i i') z)))
  (hZ' : ∀ ⦃i i' : Fin A.n⦄ ⦃z : ℂ⦄, z ∈ A.halfOverlap i i' → ∀ v : F,
    L (fderiv ℝ (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) v) z) +
      Z i' z ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
      ((Z i (A.halfTransition i i' z) v).comp (fderiv ℝ (A.halfTransition i i') z)))

variable [ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel]

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
include hL hZ' in
/-- The pointwise identity behind the compatibility of the realization on overlaps: if
`X' = g ∘ X ∘ dτ + (dg) v` and `v' = g v`, then `L X' + Zᵢ' v' = g ∘ (L X + Zᵢ v) ∘ dτ`. -/
private theorem halfChartData_overlap_eq {i i' : Fin A.n} {z : ℂ} (hz : z ∈ A.halfOverlap i i')
    {X X' : ℂ →L[ℝ] F} {v v' : F}
    (hX : X' = ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.halfTransition i i') z)) +
      (fderiv ℝ (fun y ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) : F →L[ℝ] F)) z).flip v)
    (hv : v' = ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F) v) :
    L X' + Z i' z v' =
      ((A.triv i).coordChangeL ℝ (A.triv i')
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
        ((L X + Z i (A.halfTransition i i' z) v).comp (fderiv ℝ (A.halfTransition i i') z)) := by
  have hd : DifferentiableAt ℝ (fun y ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) : F →L[ℝ] F)) z :=
    ((A.contDiffOn_coordChangeL_halfOverlap i i').differentiableOn one_ne_zero z
      hz).differentiableAt ((A.isOpen_halfOverlap i i').mem_nhds hz)
  -- the derivative of `y ↦ g y v` is that of `g` applied to `v`
  have hfd : fderiv ℝ (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) v) z =
      (fderiv ℝ (fun y ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) : F →L[ℝ] F)) z).flip v := by
    ext u
    exact fderiv_clm_apply_const_apply hd v u
  rw [hX, hv, map_add, hL hz, add_assoc, ← hfd, ContinuousLinearEquiv.coe_coe, hZ' hz,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

include hL hZ' in
/-- **Compatibility on overlaps.** The chart data of the realization of an order-one Sobolev
section satisfy the cocycle relation of one-forms on the interior of the overlap of every two
charts. -/
private theorem compatible_halfDataL (w : BorderedSobolevSection A p 1) (i i' : Fin A.n) :
    A.halfTangentHom.halfSectionChartData.Compatible volume p 0 (halfDataL A p L hZ w) i i' := by
  have hC := A.aeTransition_halfSectionChartData
  have h₁ := ae_restrict_of_ae_restrict_of_subset (A.halfOverlap_subset_halfImage i i')
    (chartValueL_halfDataL_ae A p L hZ w i')
  have h₂ := (A.halfSectionChartData.aeTransition_iff.1 hC) (i := i) (i' := i')
    (chartValueL_halfDataL_ae A p L hZ w i)
  have h₃ := (A.halfSectionChartData.compatible_iff volume p 1).1
    (SectionChartData.compatible_of_mem hC w.property i i')
  refine (A.halfTangentHom.halfSectionChartData.compatible_iff volume p 0).2 ?_
  refine (ae_halfOverlap_halfTangentHom_iff A i i').2 ?_
  filter_upwards [h₁, h₂, h₃, halfChartDerivL_ae_halfOverlap A p w i i',
    ae_restrict_mem (A.isOpen_halfOverlap i i').measurableSet] with z h₁ h₂ h₃ h₄ hz
  rw [A.halfSectionChartData_transition_of_mem hz] at h₂
  rw [A.halfSectionChartData_coordChange_of_mem hz, A.halfSectionChartData_transition_of_mem hz]
    at h₃
  rw [halfSectionChartData_transition_halfTangentHom A hz,
    halfSectionChartData_coordChange_halfTangentHom_apply A hz, h₁, h₂]
  exact halfChartData_overlap_eq A L hL hZ' hz h₄ h₃

include hL hZ' in
/-- The components of the realization of an order-one Sobolev section are those of a one-form. -/
private theorem halfDataL_mem (w : BorderedSobolevSection A p 1) :
    halfDataL A p L hZ w ∈ A.halfTangentHom.halfSectionChartData.sobolevSections volume p 0 :=
  (SectionChartData.mem_sobolevSections_iff_forall_compatible
    A.halfTangentHom.aeTransition_halfSectionChartData).2 fun i i' ↦
      compatible_halfDataL A p L hZ hL hZ' w i i'

/-- **The realization of a first-order operator over a base with boundary**, with leading part `L`
and zeroth-order terms `Zᵢ` smooth up to the real axis, as a bounded operator
`W^{1,p}(V) → Lᵖ(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`. In chart `i` it sends a Sobolev section with chart
data `uᵢ` to `L (Duᵢ) + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of `uᵢ`
(`TauCeti.FiniteBundleAtlas.chartValueL_borderedFirstOrderSobolevL_ae`). The hypotheses `hL` and
`hZ'` make this formula compatible with the change of charts. -/
def borderedFirstOrderSobolevL :
    BorderedSobolevSection A p 1 →L[ℝ] BorderedSobolevSection A.halfTangentHom p 0 :=
  ((halfDataL A p L hZ).comp
      (A.halfSectionChartData.sobolevSections volume p 1).subtypeL).codRestrict
    (A.halfTangentHom.halfSectionChartData.sobolevSections volume p 0)
    (halfDataL_mem A p L hZ hL hZ')

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
with chart data `uᵢ` is `L (Duᵢ) + Zᵢ uᵢ` almost everywhere on the interior of the image of the
chart, where `Duᵢ` is any weak derivative of `uᵢ`. -/
theorem chartValueL_borderedFirstOrderSobolevL_ae (w : BorderedSobolevSection A p 1) {i : Fin A.n}
    {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.halfImage i)
      (A.halfSectionChartData.chartValueL volume p 1 i w) Du) :
    A.halfTangentHom.halfSectionChartData.chartValueL volume p 0 i
        (A.borderedFirstOrderSobolevL p L hZ hL hZ' w :
          A.halfTangentHom.halfSectionChartData.SobolevData volume p 0)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] fun z ↦
        L (Du z) + Z i z (A.halfSectionChartData.chartValueL volume p 1 i w z) := by
  filter_upwards [chartValueL_halfDataL_ae A p L hZ w i,
    (A.halfSectionChartData.hasWeakFDerivOn_chartValueL volume p i w).ae_eq hDu] with z h hz
  rw [← hz]
  exact h

variable {A p L hZ hL hZ'}

/-- **Agreement on `C¹` sections.** Over a smooth base with a smooth bundle, if an operator `D`
from sections of `V` to `V`-valued one-forms reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹`
sections `s`, the realization sends the Sobolev section of a `C¹` section `s` to the one-form whose
chart data are the readings of `D s`. -/
theorem chartValueL_borderedFirstOrderSobolevL_ofContMDiffSection_ae
    [IsManifold closedUpperHalfPlaneModel ∞ M]
    [ContMDiffVectorBundle ∞ F V closedUpperHalfPlaneModel]
    {D : (Π x : M, V x) → Π x : M, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x}
    (hD : ∀ (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) {z : ℂ}, z ∈ A.halfImage i →
      A.halfTangentHom.halfCoord i (D s) z =
        L (fderiv ℝ (A.halfCoord i s) z) + Z i z (A.halfCoord i s z))
    (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) :
    A.halfTangentHom.halfSectionChartData.chartValueL volume p 0 i
        (A.borderedFirstOrderSobolevL p L hZ hL hZ'
          (BorderedSobolevSection.ofContMDiffSection A p 1 s) :
          A.halfTangentHom.halfSectionChartData.SobolevData volume p 0)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfTangentHom.halfCoord i (D s) := by
  have hcoord := BorderedSobolevSection.chartValueL_ofContMDiffSection_ae A p 1 s i
  have hc : ContDiffOn ℝ 1 (A.halfCoord i s) (A.halfImage i) :=
    (A.contDiffOn_halfCoord s.contMDiff i).mono (A.halfImage_subset_halfChartSet i)
  filter_upwards [A.chartValueL_borderedFirstOrderSobolevL_ae p L hZ hL hZ' _
      ((hc.hasWeakFDerivOn_fderiv (μ := volume) (Ω := A.halfImage i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z h hc' hz
  rw [h, hc']
  exact (hD s i hz).symm

/-- **The realization on `C¹` sections.** Over a smooth base with a smooth bundle, if an operator
`D` from sections of `V` to `V`-valued one-forms reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹`
sections `s`, and `D s` is a continuous one-form `η` for a `C¹` section `s`, then the realization
sends the Sobolev section of `s` to the Sobolev section of `η`. -/
theorem borderedFirstOrderSobolevL_ofContMDiffSection
    [IsManifold closedUpperHalfPlaneModel ∞ M]
    [ContMDiffVectorBundle ∞ F V closedUpperHalfPlaneModel]
    {D : (Π x : M, V x) → Π x : M, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x}
    (hD : ∀ (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) {z : ℂ}, z ∈ A.halfImage i →
      A.halfTangentHom.halfCoord i (D s) z =
        L (fderiv ℝ (A.halfCoord i s) z) + Z i z (A.halfCoord i s z))
    {s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮closedUpperHalfPlaneModel; ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    A.borderedFirstOrderSobolevL p L hZ hL hZ'
        (BorderedSobolevSection.ofContMDiffSection A p 1 s) =
      BorderedSobolevSection.ofContMDiffSection A.halfTangentHom p 0 η := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (ae_halfImage_halfTangentHom_iff A i).2 ?_
  filter_upwards
    [chartValueL_borderedFirstOrderSobolevL_ofContMDiffSection_ae (p := p) hD s i,
    (BorderedSobolevSection.chartValueL_ofContMDiffSection_ae A.halfTangentHom p 0 η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.halfImage_halfTangentHom i]) le_rfl))]
    with z h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.halfTangentHom.halfCoord i σ z) (funext h)

end Realization

end FiniteBundleAtlas

end TauCeti
