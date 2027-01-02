/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.FirstOrder

/-!
# First-order operators on Sobolev sections over surfaces with boundary

Let `M` be a `C¹` manifold modelled on the closed upper half-plane, for instance a compact surface
with boundary, let `V → M` be a `C¹` real vector bundle with finite-dimensional model fibre `F`,
and let `A` be a finite bundle atlas. Let `L : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F` be a leading part and,
for each chart `i`, let `Zᵢ` be a zeroth-order term, essentially bounded on the interior
`A.halfImage i` of the chart image; a coefficient continuous up to the real axis on the compact
closure of `A.halfImage i` is one. If the formula `L (d uᵢ) + Zᵢ uᵢ` is compatible with the change
of charts, it defines a bounded operator

`W^{1,p}(V) → Lᵖ(T*M ⊗ V)`

from the Sobolev space `TauCeti.BorderedSobolevSection A p 1` of sections to the space
`TauCeti.BorderedSobolevSection A.halfTangentHom p 0` of `Lᵖ` one-forms with values in `V`, for
every `1 ≤ p ≤ ∞` (`TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL`). Here `uᵢ` are the chart
data of a Sobolev section on the interiors in `ℂ` of the chart images, and their weak derivative
replaces the derivative. Compatibility with the change of charts asks, at the interior points of
the overlap of two charts, for the coordinate change `g` of `V` and the chart transition `τ`, that

* `L (g ∘ X ∘ dτ) = g ∘ L X ∘ dτ` for every `X`, and
* `L (d (g v)) + Zᵢ' (g v) = g ∘ Zᵢ v ∘ dτ` for every `v`.

When an operator `D` from sections of `V` to `V`-valued one-forms reads in every chart as
`L (d sᵢ) + Zᵢ sᵢ` on `C¹` sections, the realization agrees with `D` on them
(`TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL_ofContMDiffSection`).

This is the analogue over bases with boundary of `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`;
both are instances of the chartwise realization `TauCeti.SectionChartData.firstOrderDataL`. The
intended application is to real Cauchy–Riemann operators on bundles over compact Riemann surfaces
with boundary, where `L` is the complex antilinear part `∂bar`. This file does not construct them:
it takes the chart formula and its compatibility as hypotheses, its target consists of all
`V`-valued one-forms rather than those of type `(0, 1)`, and it does not restrict to sections with
totally real boundary values.

No boundary condition is imposed, and the compatibility hypotheses concern interior points only:
the chart data live on the interiors of the chart images, whose union has full measure, and the
Sobolev components control the functions up to the real axis. The boundary enters only through the
bound on `Zᵢ` up to the real axis, which makes the zeroth-order term bounded.

The compatibility of the chart formula rests on the weak chain and Leibniz rules for the chart data
on the interiors of the overlaps (`TauCeti.FiniteBundleAtlas.chartDerivL_ae_halfOverlap`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL`: the bounded realization of
  `L (d uᵢ) + Zᵢ uᵢ` from `W^{1,p}` sections to `Lᵖ` one-forms over a base with boundary.

## Main results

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

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace TauCeti

namespace FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (L : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F) {Z : Fin A.n → ℂ → F →L[ℝ] ℂ →L[ℝ] F}
  (hZ : ∀ i, MemLp (Z i) ∞ (volume.restrict (A.halfImage i : Set ℂ)))
  (hL : ∀ ⦃i i' : Fin A.n⦄ ⦃z : ℂ⦄, z ∈ A.halfOverlap i i' → ∀ X : ℂ →L[ℝ] F,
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

/-- The components of the realization, before restricting to Sobolev sections: the chartwise
realization `TauCeti.SectionChartData.firstOrderDataL` of `L (d uᵢ) + Zᵢ uᵢ`. -/
private def halfDataL :
    A.halfSectionChartData.SobolevData volume p 1 →L[ℝ]
      A.halfTangentHom.halfSectionChartData.SobolevData volume p 0 :=
  A.halfSectionChartData.firstOrderDataL A.halfTangentHom.halfSectionChartData volume p
    (fun i ↦ i) (fun i ↦ (halfSectionChartData_image_halfTangentHom A i).le) L hZ

include hL hZ' in
/-- **Compatibility on overlaps.** The components of the realization of an order-one Sobolev
section are those of a one-form. -/
private theorem halfDataL_mem (w : BorderedSobolevSection A p 1) :
    halfDataL A p L hZ w ∈ A.halfTangentHom.halfSectionChartData.sobolevSections volume p 0 :=
  A.halfSectionChartData.firstOrderDataL_mem A.halfTangentHom.halfSectionChartData volume p _ _ L
    _ A.aeTransition_halfSectionChartData A.halfTangentHom.aeTransition_halfSectionChartData
    (τ := A.halfTransition)
    (g := fun i i' z ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) : F →L[ℝ] F))
    (fun _ _ _ hz ↦ A.halfSectionChartData_transition_of_mem hz)
    (fun _ _ _ hz ↦ A.halfSectionChartData_coordChange_of_mem hz)
    (fun i i' z hz ↦ ((A.contDiffOn_coordChangeL_halfOverlap i i').differentiableOn one_ne_zero z
      hz).differentiableAt ((A.isOpen_halfOverlap i i').mem_nhds hz))
    (fun w i i' ↦ A.chartDerivL_ae_halfOverlap p w i i')
    (fun j j' ↦ (halfSectionChartData_overlap_halfTangentHom A j j').le)
    (fun _ _ _ hz ↦ halfSectionChartData_transition_halfTangentHom A
      ((halfSectionChartData_overlap_halfTangentHom A _ _).le hz))
    (fun _ _ _ hz η ↦ halfSectionChartData_coordChange_halfTangentHom_apply A
      ((halfSectionChartData_overlap_halfTangentHom A _ _).le hz) η)
    hL hZ' w

/-- **The realization of a first-order operator over a base with boundary**, with leading part `L`
and zeroth-order terms `Zᵢ` essentially bounded on the interiors `A.halfImage i` of the chart
images, as a bounded operator `W^{1,p}(V) → Lᵖ(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`. In chart `i` it sends a
Sobolev section with chart data `uᵢ` to `L (Duᵢ) + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of `uᵢ`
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
  filter_upwards [(ae_halfImage_halfTangentHom_iff A i).1
      (A.halfSectionChartData.chartValueL_firstOrderDataL_ae A.halfTangentHom.halfSectionChartData
        volume p _ (fun i ↦ (halfSectionChartData_image_halfTangentHom A i).le) L hZ w i),
    (A.halfSectionChartData.hasWeakFDerivOn_chartValueL volume p i w).ae_eq hDu] with z h hz
  rw [← hz]
  exact h

variable {A p L hZ hL hZ'}

/-- **Agreement on `C¹` sections.** If an operator `D` from sections of `V` to `V`-valued one-forms
reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹` sections `s`, the realization sends the Sobolev
section of a `C¹` section `s` to the one-form whose chart data are the readings of `D s`. The
ambient `C¹` instances are restated at the order `((1 : ℕ) : WithTop ℕ∞)` of
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
theorem chartValueL_borderedFirstOrderSobolevL_ofContMDiffSection_ae
    {D : (Π x : M, V x) → Π x : M, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x}
    (hD : ∀ (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) {z : ℂ}, z ∈ A.halfImage i →
      A.halfTangentHom.halfCoord i (D s) z =
        L (fderiv ℝ (A.halfCoord i s) z) + Z i z (A.halfCoord i s z))
    (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) :
    haveI : IsManifold closedUpperHalfPlaneModel ((1 : ℕ) : WithTop ℕ∞) M :=
      inferInstanceAs (IsManifold closedUpperHalfPlaneModel 1 M)
    haveI : ContMDiffVectorBundle ((1 : ℕ) : WithTop ℕ∞) F V closedUpperHalfPlaneModel :=
      inferInstanceAs (ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel)
    A.halfTangentHom.halfSectionChartData.chartValueL volume p 0 i
        (A.borderedFirstOrderSobolevL p L hZ hL hZ'
          (BorderedSobolevSection.ofContMDiffSection A p 1 s) :
          A.halfTangentHom.halfSectionChartData.SobolevData volume p 0)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfTangentHom.halfCoord i (D s) := by
  have : IsManifold closedUpperHalfPlaneModel ((1 : ℕ) : WithTop ℕ∞) M :=
    inferInstanceAs (IsManifold closedUpperHalfPlaneModel 1 M)
  have : ContMDiffVectorBundle ((1 : ℕ) : WithTop ℕ∞) F V closedUpperHalfPlaneModel :=
    inferInstanceAs (ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel)
  have hcoord := BorderedSobolevSection.chartValueL_ofContMDiffSection_ae A p 1 s i
  have hc : ContDiffOn ℝ 1 (A.halfCoord i s) (A.halfImage i) :=
    (A.contDiffOn_halfCoord s.contMDiff i).mono (A.halfImage_subset_halfChartSet i)
  filter_upwards [A.chartValueL_borderedFirstOrderSobolevL_ae p L hZ hL hZ' _
      ((hc.hasWeakFDerivOn_fderiv (μ := volume) (Ω := A.halfImage i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z h hc' hz
  rw [h, hc']
  exact (hD s i hz).symm

/-- **The realization on `C¹` sections.** If an operator `D` from sections of `V` to `V`-valued
one-forms reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹` sections `s`, and `D s` is a
continuous one-form `η` for a `C¹` section `s`, then the realization sends the Sobolev section of
`s` to the Sobolev section of `η`. The ambient instances are restated at the orders
`((1 : ℕ) : WithTop ℕ∞)` and `((0 : ℕ) : WithTop ℕ∞)` of
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
theorem borderedFirstOrderSobolevL_ofContMDiffSection
    {D : (Π x : M, V x) → Π x : M, TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x}
    (hD : ∀ (s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯) (i : Fin A.n) {z : ℂ}, z ∈ A.halfImage i →
      A.halfTangentHom.halfCoord i (D s) z =
        L (fderiv ℝ (A.halfCoord i s) z) + Z i z (A.halfCoord i s z))
    {s : Cₛ^1⟮closedUpperHalfPlaneModel; F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮closedUpperHalfPlaneModel; ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    haveI : IsManifold closedUpperHalfPlaneModel ((1 : ℕ) : WithTop ℕ∞) M :=
      inferInstanceAs (IsManifold closedUpperHalfPlaneModel 1 M)
    haveI : ContMDiffVectorBundle ((1 : ℕ) : WithTop ℕ∞) F V closedUpperHalfPlaneModel :=
      inferInstanceAs (ContMDiffVectorBundle 1 F V closedUpperHalfPlaneModel)
    haveI : IsManifold closedUpperHalfPlaneModel ((0 : ℕ) : WithTop ℕ∞) M :=
      inferInstanceAs (IsManifold closedUpperHalfPlaneModel 0 M)
    haveI : ContMDiffVectorBundle ((0 : ℕ) : WithTop ℕ∞) (ℂ →L[ℝ] F)
        (fun x ↦ TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x) closedUpperHalfPlaneModel :=
      inferInstanceAs (ContMDiffVectorBundle 0 _ _ _)
    A.borderedFirstOrderSobolevL p L hZ hL hZ'
        (BorderedSobolevSection.ofContMDiffSection A p 1 s) =
      BorderedSobolevSection.ofContMDiffSection A.halfTangentHom p 0 η := by
  have : IsManifold closedUpperHalfPlaneModel ((0 : ℕ) : WithTop ℕ∞) M :=
    inferInstanceAs (IsManifold closedUpperHalfPlaneModel 0 M)
  have : ContMDiffVectorBundle ((0 : ℕ) : WithTop ℕ∞) (ℂ →L[ℝ] F)
      (fun x ↦ TangentSpace closedUpperHalfPlaneModel x →L[ℝ] V x) closedUpperHalfPlaneModel :=
    inferInstanceAs (ContMDiffVectorBundle 0 _ _ _)
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (ae_halfImage_halfTangentHom_iff A i).2 ?_
  filter_upwards
    [chartValueL_borderedFirstOrderSobolevL_ofContMDiffSection_ae (p := p) hD s i,
    (BorderedSobolevSection.chartValueL_ofContMDiffSection_ae A.halfTangentHom p 0 η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.halfImage_halfTangentHom i]) le_rfl))]
    with z h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.halfTangentHom.halfCoord i σ z) (funext h)

end FiniteBundleAtlas

end TauCeti
