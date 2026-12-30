/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Null sets and finite bundle atlases

Let `M` be a `C¹` manifold without boundary modelled on a finite-dimensional real normed space
`E` with a Haar measure `μ`, and let `A`, `A'` be two finite bundle atlases of fibre bundles over
`M`, possibly of different bundles. The chart transitions between the two atlases are `C¹`
diffeomorphisms between open sets of `E`, so they carry null sets to null sets: a property holding
almost everywhere on the image of a chart of `A` holds, at the reading in that chart, almost
everywhere on the part of the image of a chart of `A'` lying over its domain
(`TauCeti.FiniteBundleAtlas.ae_restrict_image_chart_symm`). This is the input to the change of
atlas for Sobolev spaces of sections in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Equiv`. The almost-everywhere filter of `M`
(`TauCeti.Manifold.ae`) is read in the charts of a single atlas
(`TauCeti.FiniteBundleAtlas.ae_iff_forall_ae_restrict_image`).

## Main results

* `TauCeti.FiniteBundleAtlas.ae_restrict_image_chart_symm`: change of atlas preserves null sets,
  chartwise.
* `TauCeti.FiniteBundleAtlas.ae_iff_forall_ae_restrict_image`: a property holds almost everywhere
  on the manifold exactly when it holds almost everywhere in every chart of the atlas.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {F' : Type*} [TopologicalSpace F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']
  (A : FiniteBundleAtlas E M F V) {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Change of atlas preserves null sets, chartwise.** If a property `P` of points of `E` holds
almost everywhere on the image of chart `i` of `A`, then almost everywhere on the image of chart
`i'` of `A'` it holds at the reading in chart `i` of the corresponding point of `M`, wherever that
point lies in the domain of chart `i`. The chart transition from `A'` to `A` is a `C¹`
diffeomorphism between open sets, whose inverse carries null sets to null sets. -/
theorem ae_restrict_image_chart_symm (A' : FiniteBundleAtlas E M F' V') {i : Fin A.n}
    (i' : Fin A'.n) {P : E → Prop}
    (h : ∀ᵐ z ∂μ.restrict (A.image i), P z) :
    ∀ᵐ y ∂μ.restrict (A'.image i'), (A'.chart i').symm y ∈ A.dom i →
      P (A.chart i ((A'.chart i').symm y)) := by
  -- The chart transition `τ` from chart `i'` of `A'` to chart `i` of `A`, on the open set `s` of
  -- points of the image of chart `i'` lying over the domain of chart `i`.
  set τ := (A'.chart i').symm.trans (A.chart i)
  set s : Set E := (A'.image i' : Set E) ∩ (A'.chart i').symm ⁻¹' A.dom i
  have hs : IsOpen s :=
    (A'.continuousOn_chart_symm i').isOpen_inter_preimage (A'.image i').isOpen (A.isOpen_dom i)
  have hsub : s ⊆ τ.source := fun y hy ↦
    ⟨A'.closure_image_subset_target i' (subset_closure hy.1), A.dom_subset_chart_source i hy.2⟩
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) (A'.center i')
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) (A.center i)
  have hτ := ae_restrict_comp_of_differentiableOn μ hs
    (((contDiffOn_symm_trans_of_mem_maximalAtlas hφ hψ).differentiableOn one_ne_zero).mono hsub)
    (τ.injOn.mono hsub) (fun y hy ↦ det_fderiv_symm_trans_ne_zero one_ne_zero hφ hψ (hsub hy))
    (fun y hy ↦ A.mem_image.2 ⟨_, hy.2, rfl⟩) h
  rw [ae_restrict_iff' hs.measurableSet] at hτ
  rw [ae_restrict_iff' (A'.image i').isOpen.measurableSet]
  filter_upwards [hτ] with y hy hyU hdom
  exact hy ⟨hyU, hdom⟩

variable (μ) in
/-- A property of the points of a closed manifold holds almost everywhere exactly when, in every
chart of a finite bundle atlas, it holds at almost every point of the chart image. -/
theorem ae_iff_forall_ae_restrict_image {P : M → Prop} :
    (∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, P x) ↔
      ∀ i, ∀ᵐ y ∂μ.restrict (A.image i), P ((A.chart i).symm y) := by
  rw [Manifold.ae_iff_of_iUnion_source_eq_univ (e := fun i ↦ (A.chart i).restr (A.dom i))
    (fun i ↦ restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _) (A.isOpen_dom i))
    (by simp [(A.isOpen_dom _).interior_eq, inter_eq_right.2 (A.dom_subset_chart_source _),
      A.iUnion_dom]) μ]
  refine forall_congr' fun i ↦ ?_
  rw [ae_restrict_iff' (A.image i).isOpen.measurableSet]
  have htarget (y : E) : y ∈ (((A.chart i).restr (A.dom i)).extend 𝓘(ℝ, E)).target ↔
      y ∈ A.image i := by
    refine Iff.trans ?_ (A.mem_image.trans (Set.ext_iff.1
      ((A.chart i).image_eq_target_inter_inv_preimage (A.dom_subset_chart_source i)) y)).symm
    simp only [mfld_simps, (A.isOpen_dom i).interior_eq]
  refine Filter.eventually_congr (.of_forall fun y ↦ ?_)
  rw [htarget]
  simp only [mfld_simps]
  exact Iff.rfl

end FiniteBundleAtlas

end TauCeti
