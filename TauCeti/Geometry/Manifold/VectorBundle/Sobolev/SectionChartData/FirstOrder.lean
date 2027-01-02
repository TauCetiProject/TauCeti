/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# First-order operators on chart data of Sobolev sections

Let `C : TauCeti.SectionChartData E F S` be chart data reading sections as `F`-valued functions on
open subsets of a finite-dimensional real inner product space `E`, and let
`C' : TauCeti.SectionChartData E (E →L[ℝ] F) S'` be chart data of `F`-valued one-forms whose chart
`j` is read on an open subset of the image of chart `σ j` of `C`. This file realizes a first-order
operator with leading part `L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F` and essentially bounded chartwise
zeroth-order terms `Zᵢ` as a bounded map from order-one Sobolev tuples of `C` to `Lᵖ` tuples of
`C'`, for every `1 ≤ p ≤ ∞` (`TauCeti.SectionChartData.firstOrderDataL`). In chart `j` it is
`L (Duᵢ) + Zᵢ uᵢ` for `i = σ j`, where `uᵢ` are the chart data and `Duᵢ` their weak derivative
(`TauCeti.SectionChartData.chartValueL_firstOrderDataL_ae`).

Write `τ` for the chart transitions and `g` for the coordinate changes of `C`. The map sends Sobolev
sections to Sobolev sections of one-forms (`TauCeti.SectionChartData.firstOrderDataL_mem`) when the
transitions of `C` and `C'` preserve almost-everywhere statements
(`TauCeti.SectionChartData.AETransition`), every overlap of `C'` lies in the corresponding overlap
of `C` and has the same transition `τ`, one-forms change chart there by `η ↦ g ∘ η ∘ dτ`, and, on
the overlaps of `C`, the coordinate changes `g` are differentiable, the chart data of order-one
Sobolev sections obey the chain and Leibniz rules, and

* `L (g ∘ X ∘ dτ) = g ∘ L X ∘ dτ` for every `X`, and
* `L (d (g v)) + Zᵢ' (g v) = g ∘ Zᵢ v ∘ dτ` for every `v`.

The chain and Leibniz rules hold on the overlap of charts `i` and `i'` of `C` when the transitions
of `C` preserve almost-everywhere statements, `τ` and `g` are `C¹` on the overlap, the derivative of
`τ` is invertible there, and `τ` maps the overlap into the image of chart `i`
(`TauCeti.SectionChartData.chartDerivL_ae_overlap`). These are the arguments shared by the
realizations over bases without boundary,
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`, and with boundary,
`TauCeti.FiniteBundleAtlas.borderedFirstOrderSobolevL`.

## Main definitions

* `TauCeti.SectionChartData.firstOrderDataL`: the chartwise realization of `L (d uᵢ) + Zᵢ uᵢ`.

## Main results

* `TauCeti.SectionChartData.chartDerivL_ae_overlap`: the chain and Leibniz rules for the weak
  derivatives of the chart data of an order-one Sobolev section on overlaps.
* `TauCeti.SectionChartData.chartValueL_firstOrderDataL_ae`: the chart formula of the realization.
* `TauCeti.SectionChartData.firstOrderDataL_mem`: the realization of a Sobolev section is a Sobolev
  section of one-forms.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S S' : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
  [Module ℝ S']

/-! ### Weak derivatives of chart data on overlaps -/

section Overlap

variable {C : SectionChartData E F S} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The chain and Leibniz rules for chart data on overlaps.** Suppose that on the overlap of
charts `i` and `i'` the chart transition is a `C¹` map `τ` with invertible derivative, mapping the
overlap into the image of chart `i`, and the coordinate change is a `C¹` map `g`. Then at almost
every point of the overlap, the weak derivative of the chart data in chart `i'` of an order-one
Sobolev section is that of `y ↦ g y (uᵢ (τ y))`. -/
theorem chartDerivL_ae_overlap (hC : C.AETransition μ) (w : C.sobolevSections μ p 1)
    {i i' : Fin C.n} {τ : E → E} {g : E → F →L[ℝ] F} (hτ : ContDiffOn ℝ 1 τ (C.overlap i i'))
    (hτC : EqOn (C.transition i i') τ (C.overlap i i'))
    (hdet : ∀ y ∈ C.overlap i i', (fderiv ℝ τ y).det ≠ 0)
    (hmaps : MapsTo τ (C.overlap i i') (C.image i)) (hg : ContDiffOn ℝ 1 g (C.overlap i i'))
    (hgC : EqOn (C.coordChange i i') g (C.overlap i i')) :
    ∀ᵐ y ∂μ.restrict (C.overlap i i'),
      C.chartDerivL μ p i' w y =
        (g y).comp ((C.chartDerivL μ p i w (τ y)).comp (fderiv ℝ τ y)) +
          (fderiv ℝ g y).flip (C.chartValueL μ p 1 i w (τ y)) := by
  let O : TopologicalSpace.Opens E := ⟨C.overlap i i', C.isOpen_overlap i i'⟩
  have hprod := ((C.hasWeakFDerivOn_chartValueL μ p i w).comp_contDiffOn_diffeo (U := O) hτ hdet
    hmaps).contDiffOn_clm_apply_of_ne_zero hg one_ne_zero
  have hcompat : ∀ᵐ y ∂μ.restrict (O : Set E),
      g y (C.chartValueL μ p 1 i w (τ y)) = C.chartValueL μ p 1 i' w y := by
    filter_upwards [(C.compatible_iff μ p 1).1 (compatible_of_mem hC w.property i i'),
      ae_restrict_mem (C.isOpen_overlap i i').measurableSet] with y h hy
    rw [hgC hy, hτC hy] at h
    exact h.symm
  -- `O` is the overlap as an open set; the ascription states its inclusion in the image of chart
  -- `i'` as one of `Opens E`.
  have hO : O ≤ C.image i' := C.overlap_subset_image i i'
  exact ((C.hasWeakFDerivOn_chartValueL μ p i' w).mono hO).ae_eq (hprod.congr_ae hcompat)

end Overlap

/-! ### The realization -/

section Realization

variable (C : SectionChartData E F S) (C' : SectionChartData E (E →L[ℝ] F) S') (μ : Measure E)
  [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : Fin C'.n → Fin C.n)
  (hσ : ∀ j, C'.image j ≤ C.image (σ j)) (L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
  {Z : Fin C.n → E → F →L[ℝ] E →L[ℝ] F} (hZ : ∀ i, MemLp (Z i) ∞ (μ.restrict (C.image i)))

/-- The realization in chart `i`, on the image of chart `i`: `L` applied to the weak derivative of
the chart data, plus the essentially bounded coefficient `Zᵢ` applied to the chart data. -/
private def firstOrderChartL (i : Fin C.n) :
    C.SobolevData μ p 1 →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict (C.image i)) :=
  (L.compLpL p _).comp (C.chartDerivL μ p i) +
    ((ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).holderL (𝕜 := ℝ)
      (μ.restrict (C.image i)) ∞ p p
      (MemLp.toLp (E := F →L[ℝ] E →L[ℝ] F) (Z i) (hZ i))).comp (C.chartValueL μ p 1 i)

/-- Almost everywhere on the image of chart `i`, the realization in chart `i` is
`L (Duᵢ) + Zᵢ uᵢ`. -/
private theorem firstOrderChartL_ae (i : Fin C.n) (w : C.SobolevData μ p 1) :
    firstOrderChartL C μ p L hZ i w =ᵐ[μ.restrict (C.image i)] fun y ↦
      L (C.chartDerivL μ p i w y) + Z i y (C.chartValueL μ p 1 i w y) := by
  filter_upwards [Lp.coeFn_add ((L.compLpL p _) (C.chartDerivL μ p i w))
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).holderL (𝕜 := ℝ)
        (μ.restrict (C.image i)) ∞ p p (MemLp.toLp (E := F →L[ℝ] E →L[ℝ] F) (Z i) (hZ i))
        (C.chartValueL μ p 1 i w)),
    L.coeFn_compLpL (p := p) (C.chartDerivL μ p i w),
    ContinuousLinearMap.coeFn_holder (𝕜 := ℝ) (E := F →L[ℝ] E →L[ℝ] F) (F := F)
      (G := E →L[ℝ] F) (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)) (r := p)
      (MemLp.toLp (E := F →L[ℝ] E →L[ℝ] F) (Z i) (hZ i)) (C.chartValueL μ p 1 i w),
    MemLp.coeFn_toLp (E := F →L[ℝ] E →L[ℝ] F) (hZ i)] with y h₁ h₂ h₃ h₄
  simp only [firstOrderChartL, add_apply, ContinuousLinearMap.comp_apply]
  rw [h₁, Pi.add_apply, h₂, ContinuousLinearMap.holderL_apply_apply, h₃, h₄,
    ContinuousLinearMap.id_apply]

/-- **The realization of a first-order operator on chart data**, with leading part `L` and
essentially bounded zeroth-order terms `Zᵢ`: the continuous linear map from order-one Sobolev
tuples of `C` to `Lᵖ` tuples of `C'` whose chart-`j` data are `L (Duᵢ) + Zᵢ uᵢ` for `i = σ j`
(`TauCeti.SectionChartData.chartValueL_firstOrderDataL_ae`), in the components of the basis
`Module.finBasis ℝ (E →L[ℝ] F)`. -/
def firstOrderDataL : C.SobolevData μ p 1 →L[ℝ] C'.SobolevData μ p 0 :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (hσ j) 0).comp
      (((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c)).compLpL p _).comp
        (firstOrderChartL C μ p L hZ (σ j)))

/-- **The chart formula of the realization.** Almost everywhere on the image of chart `j` of `C'`,
its chart data are `L (Duᵢ) + Zᵢ uᵢ` for `i = σ j`, where `uᵢ` are the chart data of the tuple and
`Duᵢ` is their weak derivative `TauCeti.SectionChartData.chartDerivL`. -/
theorem chartValueL_firstOrderDataL_ae (w : C.SobolevData μ p 1) (j : Fin C'.n) :
    C'.chartValueL μ p 0 j (C.firstOrderDataL C' μ p σ hσ L hZ w) =ᵐ[μ.restrict (C'.image j)]
      fun y ↦ L (C.chartDerivL μ p (σ j) w y) + Z (σ j) y (C.chartValueL μ p 1 (σ j) w y) := by
  have hsub : (C'.image j : Set E) ⊆ C.image (σ j) := hσ j
  have hc (c : Fin (finrank ℝ (E →L[ℝ] F))) :=
    ((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c))).coeFn_compLpL (p := p)
      (μ := μ.restrict (C.image (σ j))) (firstOrderChartL C μ p L hZ (σ j) w)
  filter_upwards [C'.chartValueL_apply_ae μ p 0 j (C.firstOrderDataL C' μ p σ hσ L hZ w),
    ae_all_iff.2 fun c ↦ Wkp.value_restrictL_ae (hσ j) 0
      (((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c)).compLpL p _)
        (firstOrderChartL C μ p L hZ (σ j) w)),
    ae_restrict_of_ae_restrict_of_subset hsub (ae_all_iff.2 hc),
    ae_restrict_of_ae_restrict_of_subset hsub (firstOrderChartL_ae C μ p L hZ (σ j) w)]
    with y h₁ h₂ h₃ h₄
  rw [h₁, ← h₄, ← (finBasis ℝ (E →L[ℝ] F)).sum_repr (firstOrderChartL C μ p L hZ (σ j) w y)]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (· • _) ?_
  refine (h₂ c).trans ?_
  rw [Wkp.value_zero, h₃ c, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The pointwise identity behind the compatibility of the realization on overlaps: if
`X' = g ∘ X ∘ T + (dg) v` and `v' = g v`, then `L X' + Z' v' = g ∘ (L X + Z v) ∘ T`, given that
`L` commutes with `X ↦ g ∘ X ∘ T` and `L (d (g v)) + Z' (g v) = g ∘ Z v ∘ T`. -/
private theorem firstOrder_overlap_eq {L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F} {g : E → F →L[ℝ] F}
    {y : E} (hd : DifferentiableAt ℝ g y) {T : E →L[ℝ] E} {Z₀ Z₁ : F →L[ℝ] E →L[ℝ] F}
    (hL : ∀ X : E →L[ℝ] F, L ((g y).comp (X.comp T)) = (g y).comp ((L X).comp T))
    (hZ : ∀ v : F, L (fderiv ℝ (fun z ↦ g z v) y) + Z₁ (g y v) = (g y).comp ((Z₀ v).comp T))
    {X X' : E →L[ℝ] F} {v v' : F} (hX : X' = (g y).comp (X.comp T) + (fderiv ℝ g y).flip v)
    (hv : v' = g y v) :
    L X' + Z₁ v' = (g y).comp ((L X + Z₀ v).comp T) := by
  -- the derivative of `z ↦ g z v` is that of `g` applied to `v`
  have hfd : fderiv ℝ (fun z ↦ g z v) y = (fderiv ℝ g y).flip v := by
    ext u
    exact fderiv_clm_apply_const_apply hd v u
  rw [hX, hv, map_add, hL, add_assoc, ← hfd, hZ, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

/-- **The realization of a Sobolev section is a Sobolev section of one-forms.** Suppose that on
every overlap of `C` the chart transition is `τ` and the coordinate change is a differentiable `g`,
that the chart data of order-one Sobolev sections of `C` obey the chain and Leibniz rules there
(`hchain`, for instance by `TauCeti.SectionChartData.chartDerivL_ae_overlap`), that every overlap of
`C'` lies in the corresponding overlap of `C`, where one-forms change chart by `η ↦ g ∘ η ∘ dτ`,
and that `hL` and `hZ'` hold. Then the realization of an order-one Sobolev section of `C` is a
Sobolev section of `C'`. -/
theorem firstOrderDataL_mem (hC : C.AETransition μ) (hC' : C'.AETransition μ)
    {τ : Fin C.n → Fin C.n → E → E} {g : Fin C.n → Fin C.n → E → F →L[ℝ] F}
    (hτ : ∀ i i', EqOn (C.transition i i') (τ i i') (C.overlap i i'))
    (hg : ∀ i i', EqOn (C.coordChange i i') (g i i') (C.overlap i i'))
    (hd : ∀ i i', ∀ y ∈ C.overlap i i', DifferentiableAt ℝ (g i i') y)
    (hchain : ∀ (w : C.sobolevSections μ p 1) (i i' : Fin C.n),
      ∀ᵐ y ∂μ.restrict (C.overlap i i'), C.chartDerivL μ p i' w y =
        (g i i' y).comp ((C.chartDerivL μ p i w (τ i i' y)).comp (fderiv ℝ (τ i i') y)) +
          (fderiv ℝ (g i i') y).flip (C.chartValueL μ p 1 i w (τ i i' y)))
    (hov : ∀ j j', C'.overlap j j' ⊆ C.overlap (σ j) (σ j'))
    (hτ' : ∀ j j', EqOn (C'.transition j j') (τ (σ j) (σ j')) (C'.overlap j j'))
    (hg' : ∀ j j', ∀ y ∈ C'.overlap j j', ∀ η : E →L[ℝ] F, C'.coordChange j j' y η =
      (g (σ j) (σ j') y).comp (η.comp (fderiv ℝ (τ (σ j) (σ j')) y)))
    (hL : ∀ ⦃i i' : Fin C.n⦄ ⦃y : E⦄, y ∈ C.overlap i i' → ∀ X : E →L[ℝ] F,
      L ((g i i' y).comp (X.comp (fderiv ℝ (τ i i') y))) =
        (g i i' y).comp ((L X).comp (fderiv ℝ (τ i i') y)))
    (hZ' : ∀ ⦃i i' : Fin C.n⦄ ⦃y : E⦄, y ∈ C.overlap i i' → ∀ v : F,
      L (fderiv ℝ (fun z ↦ g i i' z v) y) + Z i' y (g i i' y v) =
        (g i i' y).comp ((Z i (τ i i' y) v).comp (fderiv ℝ (τ i i') y)))
    (w : C.sobolevSections μ p 1) :
    C.firstOrderDataL C' μ p σ hσ L hZ w ∈ C'.sobolevSections μ p 0 := by
  refine (mem_sobolevSections_iff_forall_compatible hC').2 fun j j' ↦ ?_
  have h₁ := ae_restrict_of_ae_restrict_of_subset (C'.overlap_subset_image j j')
    (C.chartValueL_firstOrderDataL_ae C' μ p σ hσ L hZ w j')
  have h₂ := C'.aeTransition_iff.1 hC' (i := j) (i' := j')
    (C.chartValueL_firstOrderDataL_ae C' μ p σ hσ L hZ w j)
  have h₃ := ae_restrict_of_ae_restrict_of_subset (hov j j')
    ((C.compatible_iff μ p 1).1 (compatible_of_mem hC w.property (σ j) (σ j')))
  have h₄ := ae_restrict_of_ae_restrict_of_subset (hov j j') (hchain w (σ j) (σ j'))
  refine (C'.compatible_iff μ p 0).2 ?_
  filter_upwards [h₁, h₂, h₃, h₄, ae_restrict_mem (C'.isOpen_overlap j j').measurableSet]
    with y h₁ h₂ h₃ h₄ hy
  have hy' := hov j j' hy
  rw [hτ' j j' hy] at h₂
  rw [hg _ _ hy', hτ _ _ hy'] at h₃
  rw [hτ' j j' hy, hg' j j' y hy, h₁, h₂]
  exact firstOrder_overlap_eq (hd _ _ y hy') (hL hy') (hZ' hy') h₄ h₃

end Realization

end SectionChartData

end TauCeti
