/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.ContinuousW1p.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import TauCeti.Topology.CompactOpen

/-!
# Chart readings of continuous `W^{1,p}` sections

Let `V → M` be a real vector bundle with finite-dimensional fibre `F` over a compact manifold, and
let `A` be a finite bundle atlas. When the elements of `W^{1,p}(V)`, the space
`TauCeti.SobolevSection A μ p 1`, have continuous representatives, for instance for `p` above the
dimension of `M`, the reading of such a representative in chart `i` is continuous up to the boundary
of the chart image `A.image i`, whose closure is compact. It is therefore an element of the Banach
space `W^{1,p}(A.image i, F) ∩ C⁰(closure (A.image i), F)` of `TauCeti.ContinuousW1p`, on which
nonlinear changes of coordinates act. This file shows that the reading is a continuous linear map,
and that these readings characterize the space `W^{1,p}(V)` and the smooth maps into it.

## Main definitions

* `TauCeti.SobolevSection.coordContinuousW1pL`: the reading in chart `i`, as a continuous linear map
  from `W^{1,p}(V)` to `W^{1,p}(A.image i, F) ∩ C⁰(closure (A.image i), F)`.

## Main results

* `TauCeti.SobolevSection.isOpen_setOfPred_forall_mk_toSection_mem`: if the elements of `W^{k,p}(V)`
  have continuous representatives, then those whose representative has values in an open subset of
  the total space form an open set.
* `TauCeti.SobolevSection.exists_represents_of_continuousW1p`: a section whose readings are elements
  of `W^{1,p} ∩ C⁰` represents an element of `W^{1,p}(V)`.
* `TauCeti.SobolevSection.contDiffAt_of_continuousW1p`: a map into `W^{1,p}(V)` whose readings are
  given by `C^n` maps into the spaces `W^{1,p} ∩ C⁰` is `C^n`.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9, for Sobolev spaces
  of sections, as in `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ENNReal Topology

universe u

namespace TauCeti

namespace SobolevSection

open ContinuousMap (closureToLp extendZero_of_mem)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-! ### The reading in a chart -/

/-- The reading in chart `i` of the continuous representative, on the closure of the chart image. -/
private def coordMap (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n)
    (w : SobolevSection A μ p k) : C(closure (A.image i : Set E), F) :=
  ⟨fun y ↦ A.coord i (toSection w) y,
    (A.continuousOn_coord_closure (continuous_toSection h w) i).domRestrict⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
private theorem coordMap_apply (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n)
    (w : SobolevSection A μ p k) (y : closure (A.image i : Set E)) :
    coordMap h i w y = A.coord i (toSection w) y := rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
private theorem hasWeakFDerivOn_coordMap (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) :
    HasWeakFDerivOn μ (A.image i) (coordMap h i w).extendZero
      (A.sectionChartData.chartDerivL μ p i w) := by
  refine (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w).congr_ae ?_
  filter_upwards [chartValueL_ae_eq_coord_toSection h w i,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  exact hy.trans (extendZero_of_mem (coordMap h i w) (subset_closure hyi)).symm

/-- Evaluating the reading in chart `i` at a point `y` of the closure of the chart image is a
continuous linear map on `W^{k,p}(V)`. -/
private def coordEvalL (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n) (y : E) :
    SobolevSection A μ p k →L[ℝ] F :=
  ((A.triv i).continuousLinearMapAt ℝ ((A.chart i).symm y)).comp (evalL h ((A.chart i).symm y))

private theorem coordEvalL_apply (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n)
    (y : closure (A.image i : Set E)) (w : SobolevSection A μ p k) :
    coordEvalL h i y w = coordMap h i w y := by
  have hb := (A.closure_image_subset_target_inter_preimage_baseSet i y.property).2
  rw [coordEvalL, ContinuousLinearMap.comp_apply, evalL_apply, coordMap_apply, A.coord_def,
    Trivialization.continuousLinearMapAt_apply_of_mem _ _ hb]

/-- The reading in chart `i` of the continuous representative, as a linear map. -/
private def coordMapₗ (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n) :
    SobolevSection A μ p k →ₗ[ℝ] C(closure (A.image i : Set E), F) where
  toFun := coordMap h i
  map_add' w v := by
    ext y
    simp only [add_apply, ← coordEvalL_apply, map_add]
  map_smul' c w := by
    ext y
    simp only [smul_apply, ← coordEvalL_apply, map_smul, RingHom.id_apply]

private theorem coordMapₗ_apply (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n)
    (w : SobolevSection A μ p k) : coordMapₗ h i w = coordMap h i w := rfl

/-- The reading in chart `i` of the continuous representative, as a continuous linear map from
`W^{k,p}(V)` to the continuous functions on the closure of the chart image. -/
private def coordMapL (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n) :
    SobolevSection A μ p k →L[ℝ] C(closure (A.image i : Set E), F) :=
  -- The closed graph theorem applies, since evaluation of the continuous representative at a point
  -- is continuous.
  .ofSeqClosedGraph (g := coordMapₗ h i) fun w w₀ g hw hg ↦ by
    ext y
    have h₁ : Tendsto (fun n ↦ coordEvalL h i y (w n)) atTop (𝓝 (g y)) := by
      simpa only [Function.comp_def, coordEvalL_apply, coordMapₗ_apply] using
        ((continuous_eval_const y).tendsto g).comp hg
    exact (tendsto_nhds_unique h₁ (((coordEvalL h i y).continuous.tendsto w₀).comp hw)).trans
      (coordEvalL_apply h i y w₀)

private theorem coordMapL_apply (h : HasContinuousRepresentatives A μ p k) (i : Fin A.n)
    (w : SobolevSection A μ p k) : coordMapL h i w = coordMap h i w := by
  rw [coordMapL, ContinuousLinearMap.coeFn_ofSeqClosedGraph, coordMapₗ_apply]

/-- The reading in chart `i`, with its weak derivative. -/
private def coordContinuousW1p (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) : ContinuousW1p μ (A.image i) p F :=
  ContinuousW1p.mk (coordMap h i w) (A.sectionChartData.chartDerivL μ p i w)
    (hasWeakFDerivOn_coordMap h i w)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
private theorem prev_coordContinuousW1p (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) :
    WeakDerivStep.prev _ (coordContinuousW1p h i w) = coordMap h i w :=
  ContinuousW1p.prev_mk (coordMap h i w) (A.sectionChartData.chartDerivL μ p i w)
    (hasWeakFDerivOn_coordMap h i w)

/-- The reading in chart `i`, as a linear map. -/
private def coordContinuousW1pₗ (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n) :
    SobolevSection A μ p 1 →ₗ[ℝ] ContinuousW1p μ (A.image i) p F where
  toFun := coordContinuousW1p h i
  map_add' w v := by
    ext y
    simp only [WeakDerivStep.prev_add, prev_coordContinuousW1p, ← coordMapL_apply, map_add]
  map_smul' c w := by
    ext y
    simp only [WeakDerivStep.prev_smul, prev_coordContinuousW1p, ← coordMapL_apply, map_smul,
      RingHom.id_apply]

private theorem prev_coordContinuousW1pₗ (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) :
    WeakDerivStep.prev _ (coordContinuousW1pₗ h i w) = coordMap h i w :=
  prev_coordContinuousW1p h i w

/-- **The reading of a `W^{1,p}` section in a chart**, as a continuous linear map from `W^{1,p}(V)`
to the Banach space `W^{1,p}(A.image i, F) ∩ C⁰(closure (A.image i), F)`. Its value at `y` is the
chart expression `A.coord i (toSection w) y` of the continuous representative. -/
def coordContinuousW1pL (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n) :
    SobolevSection A μ p 1 →L[ℝ] ContinuousW1p μ (A.image i) p F :=
  -- The closed graph theorem applies, since the reading is continuous into the space `C⁰`.
  .ofSeqClosedGraph (g := coordContinuousW1pₗ h i) fun w w₀ g hw hg ↦ by
    have h₁ : Tendsto (fun n ↦ coordMapL h i (w n)) atTop (𝓝 (WeakDerivStep.prev _ g)) := by
      simpa only [Function.comp_def, WeakDerivStep.prevL_apply, prev_coordContinuousW1pₗ,
        ← coordMapL_apply] using
        ((WeakDerivStep.prevL (closureToLp μ p ℝ (Ω := A.image i) (F := F))).continuous.tendsto
          g).comp hg
    have h₂ := tendsto_nhds_unique h₁ (((coordMapL h i).continuous.tendsto w₀).comp hw)
    ext y
    rw [h₂, prev_coordContinuousW1pₗ, coordMapL_apply]

/-- The value of the reading in chart `i` is the chart expression of the continuous
representative. -/
@[simp]
theorem prev_coordContinuousW1pL_apply (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) (y : closure (A.image i : Set E)) :
    WeakDerivStep.prev _ (coordContinuousW1pL h i w) y = A.coord i (toSection w) y := by
  rw [coordContinuousW1pL, ContinuousLinearMap.coeFn_ofSeqClosedGraph, prev_coordContinuousW1pₗ,
    coordMap_apply]

/-- The weak derivative of the reading in chart `i` is the weak derivative of the chart data. -/
@[simp]
theorem weakFDeriv_coordContinuousW1pL (h : HasContinuousRepresentatives A μ p 1) (i : Fin A.n)
    (w : SobolevSection A μ p 1) :
    WeakDerivStep.weakFDeriv _ (coordContinuousW1pL h i w) =
      A.sectionChartData.chartDerivL μ p i w := by
  rw [coordContinuousW1pL, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact ContinuousW1p.weakFDeriv_mk (coordMap h i w) (A.sectionChartData.chartDerivL μ p i w)
    (hasWeakFDerivOn_coordMap h i w)

/-! ### Reconstruction from the readings -/

/-- The `j`th component of an element of `W^{1,p} ∩ C⁰`, as a scalar Sobolev function. -/
private def componentL (Ω : Opens E) [CompactSpace (closure (Ω : Set E))]
    (j : Fin (finrank ℝ F)) : ContinuousW1p μ Ω p F →L[ℝ] Wkp μ Ω p 1 :=
  WeakDerivStep.toW1pL _ (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j))

private theorem value_componentL (Ω : Opens E) [CompactSpace (closure (Ω : Set E))]
    (j : Fin (finrank ℝ F)) (v : ContinuousW1p μ Ω p F) :
    (Wkp.value 1 (componentL Ω j v) : E → ℝ) =ᵐ[μ.restrict Ω]
      fun y ↦ (finBasis ℝ F).repr ((WeakDerivStep.prev _ v).extendZero y) j := by
  have hv := ContinuousW1p.coeFn_value_toW1pL
    (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)) v
  simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply] at hv
  rw [Wkp.value_one]
  exact hv

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- **Sections with readings in `W^{1,p} ∩ C⁰`.** If in every chart `i` the reading of the section
`s` agrees on the closure of the chart image with an element of `W^{1,p} ∩ C⁰`, then `s` represents
an element of `W^{1,p}(V)`. The open sets `Ω i` are the chart images; they are kept as variables
because the chart images of atlases built from `A` are often only propositionally equal to those of
`A`. -/
theorem exists_represents_of_continuousW1p {s : ∀ x, V x} {Ω : Fin A.n → Opens E}
    [∀ i, CompactSpace (closure (Ω i : Set E))] (hΩ : ∀ i, Ω i = A.image i)
    (v : ∀ i, ContinuousW1p μ (Ω i) p F)
    (hv : ∀ i (y : closure (Ω i : Set E)), WeakDerivStep.prev _ (v i) y = A.coord i s y) :
    ∃ w : SobolevSection A μ p 1, w.Represents s := by
  obtain rfl : Ω = A.image := funext hΩ
  refine exists_represents_iff_forall_exists_value_ae_eq.2 fun i j ↦
    ⟨componentL (A.image i) j (v i), ?_⟩
  filter_upwards [value_componentL (A.image i) j (v i),
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  rw [hy, extendZero_of_mem _ (subset_closure hyi), hv]

/-- **Smooth maps into `W^{1,p}(V)`.** Let `f` be a map from a normed space to `W^{1,p}(V)`. If near
`x₀` the chart data of `f x` in every chart `i` are the values of `g i x`, for maps `g i` into the
spaces `W^{1,p} ∩ C⁰` of the chart images that are `C^n` at `x₀`, then `f` is `C^n` at `x₀`. The
open sets `Ω i` are the chart images, as in
`TauCeti.SobolevSection.exists_represents_of_continuousW1p`. -/
theorem contDiffAt_of_continuousW1p {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞}
    {f : X → SobolevSection A μ p 1} {x₀ : X} {Ω : Fin A.n → Opens E}
    [∀ i, CompactSpace (closure (Ω i : Set E))] (hΩ : ∀ i, Ω i = A.image i)
    {g : ∀ i, X → ContinuousW1p μ (Ω i) p F} (hg : ∀ i, ContDiffAt ℝ n (g i) x₀)
    (hfg : ∀ᶠ x in 𝓝 x₀, ∀ i, A.sectionChartData.chartValueL μ p 1 i (f x)
      =ᵐ[μ.restrict (A.image i)] (WeakDerivStep.prev _ (g i x)).extendZero) :
    ContDiffAt ℝ n f x₀ := by
  obtain rfl : Ω = A.image := funext hΩ
  refine ContDiffAt.of_subtypeVal_comp
    (SectionChartData.isClosed_sobolevSections (A.aeTransition_sectionChartData μ)) ?_
  refine contDiffAt_pi.2 fun (i : Fin A.n) ↦ contDiffAt_pi.2 fun j ↦ ?_
  have hL : ContDiff ℝ n (componentL (μ := μ) (p := p) (F := F) (A.image i) j) :=
    ContinuousLinearMap.contDiff _
  refine (hL.contDiffAt.comp x₀ (hg i)).congr_of_eventuallyEq ?_
  filter_upwards [hfg] with x hx
  refine Wkp.ext 1 (Lp.ext ?_)
  exact (SectionChartData.value_ae_eq_repr_coord (hx i) j).trans
    (value_componentL (A.image i) j (g i x)).symm

/-! ### Sections with values in an open set -/

/-- **Sections with values in an open set.** For an open subset `U` of the total space of `V`, the
elements of `W^{k,p}(V)` whose continuous representative takes values in `U` form an open set. -/
theorem isOpen_setOfPred_forall_mk_toSection_mem (h : HasContinuousRepresentatives A μ p k)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) :
    IsOpen {w : SobolevSection A μ p k | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ U} := by
  have (i : Fin A.n) : CompactSpace (closure (A.image i : Set E)) := A.compactSpace_closure_image i
  -- In chart `i` the condition says that the graph of the reading over the compact space
  -- `closure (A.image i)` lies in an open subset `O i` of `closure (A.image i) × F`.
  let O (i : Fin A.n) : Set (closure (A.image i : Set E) × F) :=
    (fun z ↦ A.totalSpaceChart i (z.1, z.2)) ⁻¹' U
  have hO (i : Fin A.n) : IsOpen (O i) :=
    hU.preimage ((A.continuousOn_totalSpaceChart i).comp_continuous (by fun_prop) fun z ↦
      ⟨A.closure_image_subset_target_inter_preimage_baseSet i z.1.property, mem_univ _⟩)
  have hc (i : Fin A.n) (s : ∀ x, V x) {y : E} (hy : y ∈ closure (A.image i : Set E)) :
      A.totalSpaceChart i (y, A.coord i s y) =
        ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩ :=
    A.totalSpaceChart_coord s (A.closure_image_subset_target_inter_preimage_baseSet i hy).2
  have key : {w : SobolevSection A μ p k | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ U} =
      ⋂ i, coordMapL h i ⁻¹' {f | ∀ y ∈ univ, (y, f y) ∈ O i} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, coordMapL_apply, coordMap_apply, mem_univ,
      true_imp_iff, O]
    refine ⟨fun hw i y ↦ ?_, fun hw x ↦ ?_⟩
    · rw [hc i _ y.property]
      exact hw _
    · obtain ⟨i, hx⟩ := A.exists_mem_dom x
      have hy : A.chart i x ∈ closure (A.image i : Set E) :=
        subset_closure (A.mem_image.2 ⟨x, hx, rfl⟩)
      have := hw i ⟨_, hy⟩
      rwa [hc i _ hy, (A.chart i).left_inv (A.dom_subset_chart_source i hx)] at this
  rw [key]
  exact isOpen_iInter_of_finite fun i ↦
    (ContinuousMap.isOpen_setOfPred_forall_prodMk_mem isCompact_univ (hO i)).preimage
      (coordMapL h i).continuous

end SobolevSection

end TauCeti
