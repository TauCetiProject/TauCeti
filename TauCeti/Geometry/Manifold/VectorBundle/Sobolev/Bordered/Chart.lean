/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Wkp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.FirstOrder

/-!
# Local Sobolev regularity of bordered chart data

The chart-value representative of a bordered Sobolev section has the declared local Sobolev order
up to the flat boundary. The chart weak derivative of its order-one lowering retains the local
order supplied by the original section.

On the interiors of the chart overlaps, read in `ℂ`, the chart transitions are `C¹` with
derivative the coordinate change of the tangent bundle
(`TauCeti.FiniteBundleAtlas.fderiv_halfTransition`), and the coordinate changes of a `C¹` bundle
are `C¹`. So the weak derivatives of the chart data of an order-one Sobolev section in two charts
are related by the chain and Leibniz rules
(`TauCeti.FiniteBundleAtlas.chartDerivL_ae_halfOverlap`).

## Main results

* `TauCeti.BorderedSobolevSection.memWkpLoc_chartValueL`: local regularity of the chart value.
* `TauCeti.BorderedSobolevSection.memWkpLoc_chartDerivL_lowerOrdersL`: local regularity of the
  first chart weak derivative after order lowering.
* `TauCeti.FiniteBundleAtlas.chartDerivL_ae_halfOverlap`: the chain and Leibniz rules for the weak
  derivatives of chart data on the interiors of the overlaps.
-/

public section

open Bundle Filter MeasureTheory
open scoped ENNReal

namespace TauCeti.BorderedSobolevSection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas ClosedUpperHalfPlane M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The chart value of a bordered Sobolev section has its declared order locally up to the
flat boundary of each chart. -/
theorem memWkpLoc_chartValueL {k : ℕ} (w : BorderedSobolevSection A p k) (i : Fin A.n) :
    MemWkpLoc p (A.halfClosedImage i) k (A.halfSectionChartData.chartValueL volume p k i w) := by
  obtain ⟨s, hs, hloc⟩ := w.exists_section_memWkpLoc
  exact (hloc i).congr_ae
    (ae_mono (Measure.restrict_mono_ae (A.halfClosedImage_ae_le_halfImage i)) (hs i).symm)

/-- For a section of order `1 + d`, the first weak derivative read from its order-one lowering
has local Sobolev order `d` up to the flat boundary of each chart. -/
theorem memWkpLoc_chartDerivL_lowerOrdersL {d : ℕ} (w : BorderedSobolevSection A p (1 + d))
    (i : Fin A.n) :
    MemWkpLoc p (A.halfClosedImage i) d
      (A.halfSectionChartData.chartDerivL volume p i
        (A.halfSectionChartData.lowerOrdersL volume p 1 d w)) := by
  let u := A.halfSectionChartData.lowerOrdersL volume p 1 d w
  have hvalue : A.halfSectionChartData.chartValueL volume p 1 i u =
      A.halfSectionChartData.chartValueL volume p (1 + d) i w :=
    A.halfSectionChartData.chartValueL_lowerOrdersL volume p 1 d w i
  have h := w.memWkpLoc_chartValueL i
  rw [← hvalue] at h
  have h' : MemWkpLoc p (A.halfClosedImage i) (d + 1)
      (A.halfSectionChartData.chartValueL volume p 1 i u) := by
    simpa only [Nat.add_comm 1 d] using h
  obtain ⟨D, hD, hDlocal⟩ := h'.exists_weakFDeriv
  rw [A.interior_halfClosedImage i] at hD
  have he := hD.ae_eq (A.halfSectionChartData.hasWeakFDerivOn_chartValueL volume p i u)
  exact hDlocal.congr_ae
    (ae_mono (Measure.restrict_mono_ae (A.halfClosedImage_ae_le_halfImage i)) he)

end TauCeti.BorderedSobolevSection

namespace TauCeti.FiniteBundleAtlas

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
theorem chartDerivL_ae_halfOverlap (w : BorderedSobolevSection A p 1) (i i' : Fin A.n) :
    ∀ᵐ z ∂volume.restrict (A.halfOverlap i i'),
      A.halfSectionChartData.chartDerivL volume p i' w z =
        ((A.triv i).coordChangeL ℝ (A.triv i')
            ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F).comp
          ((A.halfSectionChartData.chartDerivL volume p i w (A.halfTransition i i' z)).comp
            (fderiv ℝ (A.halfTransition i i') z)) +
        (fderiv ℝ (fun y ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
          ((A.chart i').symm (closedUpperHalfPlaneModel.symm y)) : F →L[ℝ] F)) z).flip
          (A.halfSectionChartData.chartValueL volume p 1 i w (A.halfTransition i i' z)) :=
  SectionChartData.chartDerivL_ae_overlap A.aeTransition_halfSectionChartData w
    (A.contDiffOn_halfTransition i i') (fun _ hz ↦ A.halfSectionChartData_transition_of_mem hz)
    (fun z hz ↦ by
      rw [A.fderiv_halfTransition hz]
      exact ContinuousLinearEquiv.toLinearEquiv _ |>.isUnit_det'.ne_zero)
    (fun _ hz ↦ A.halfOverlap_subset_halfImage i' i (A.halfTransition_mem_halfOverlap hz))
    (A.contDiffOn_coordChangeL_halfOverlap i i')
    fun _ hz ↦ A.halfSectionChartData_coordChange_of_mem hz

end TauCeti.FiniteBundleAtlas
