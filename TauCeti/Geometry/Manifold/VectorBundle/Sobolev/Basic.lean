/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic

/-!
# Sobolev spaces of sections of a vector bundle

Let `M` be a `C¹` manifold without boundary modelled on a finite-dimensional real inner product
space `E`, and let `V → M` be a real vector bundle with finite-dimensional model fibre `F`. This
file constructs the Banach space `W^{k,p}(V)` (`TauCeti.SobolevSection A μ p k`) of sections of `V`
whose coordinates in finitely many bundle charts are Sobolev functions of order `k`, for every
natural number `k` and `1 ≤ p ≤ ∞`.

A finite bundle atlas `A : TauCeti.FiniteBundleAtlas E M F V` gives abstract section chart data
`A.sectionChartData` (from `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic`)
on the chart images `A.image i`, whose chart transitions, being `C¹` diffeomorphisms between open
sets, carry null sets to null sets (`TauCeti.FiniteBundleAtlas.aeTransition_sectionChartData`).
The space `W^{k,p}(V)` is `TauCeti.SobolevSection A μ p k`, defined as
`A.sectionChartData.sobolevSections μ p k`, which is therefore a Banach space
(`TauCeti.SobolevSection.instCompleteSpace`). The analogue for bases with boundary is built from
the same chart-data construction in `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic`.

This file also records the chart-data compatibilities for derived atlases (`ofBaseSet` and
`tangentHom` for `V`-valued one-forms), gluing of continuous chart representatives
(`TauCeti.FiniteBundleAtlas.exists_continuous_coord_eqOn_of_ae_eq`), and the `Represents` /
`representative` API for elements of `TauCeti.SobolevSection`.

## Main definitions

* `TauCeti.FiniteBundleAtlas.sectionChartData`: the chart data of a finite bundle atlas.
* `TauCeti.SobolevSection A μ p k`: the Banach space `W^{k,p}(V)`.
* `TauCeti.SobolevSection.Represents`: a section represents an element of `W^{k,p}(V)` when its
  readings are the chart data almost everywhere; `TauCeti.SobolevSection.representative` is a
  chosen such section.

## Main results

* `TauCeti.FiniteBundleAtlas.isFiniteMeasure_restrict_image`: chart images have finite measure for
  a measure that is finite on compact sets.
* `TauCeti.FiniteBundleAtlas.sectionChartData_image_tangentHom`,
  `TauCeti.FiniteBundleAtlas.sectionChartData_overlap_tangentHom`,
  `TauCeti.FiniteBundleAtlas.sectionChartData_transition_tangentHom`: one-form chart data share
  the images, overlaps and transitions of the original atlas.
* `TauCeti.FiniteBundleAtlas.ae_image_ofBaseSet_iff`,
  `TauCeti.FiniteBundleAtlas.ae_image_tangentHom_iff`,
  `TauCeti.FiniteBundleAtlas.ae_overlap_tangentHom_iff`,
  `TauCeti.FiniteBundleAtlas.ae_image_tangentHom_ofBaseSet_iff`: the corresponding
  almost-everywhere statements agree for an arbitrary measure on the model, also for one-forms
  with values in a second bundle read on the same charts.
* `TauCeti.FiniteBundleAtlas.sectionChartData_coordChange_tangentHom_apply`: one-form chart
  readings change by composition with the fibre coordinate change and chart derivative.
* `TauCeti.FiniteBundleAtlas.aeTransition_sectionChartData`: chart transitions of a finite bundle
  atlas preserve null sets.
* `TauCeti.FiniteBundleAtlas.exists_continuous_coord_eqOn_of_ae_eq`: functions continuous on the
  chart images that agree almost everywhere with the chart expressions of a section are the chart
  expressions of a continuous section.
* `TauCeti.SobolevSection.instCompleteSpace`: completeness of `W^{k,p}(V)`.
* `TauCeti.SobolevSection.exists_ae_eq_coord`: every element of `W^{k,p}(V)` consists of the
  coordinates of a section.
* `TauCeti.SobolevSection.eq_of_ae_eq_coord`: an element of `W^{k,p}(V)` is determined by the
  section whose coordinates its chart data are.
* `TauCeti.SobolevSection.chartValueL_add_ae_coord`,
  `TauCeti.SobolevSection.chartValueL_smul_ae_coord`: the chart data of a sum or a multiple are the
  coordinates of the sum or the multiple of the sections.
* `TauCeti.SobolevSection.value_restrictL_ae_eq_repr_coord`: on an open subset of a chart image, the
  restricted chart components are the coordinates of the reading of a representing section.
* `TauCeti.SobolevSection.represents_lowerOrdersL_iff`,
  `TauCeti.SobolevSection.represents_lowerOrderL_iff`: forgetting the highest derivatives keeps
  the representatives; `TauCeti.SobolevSection.exists_represents_of_le` lowers the order of a
  represented section.
* `TauCeti.SobolevSection.exists_represents_iff_forall_memLp_repr_coord`: the sections representing
  elements of `W^{0,p}(V) = Lᵖ(V)` are those whose chart coordinates lie in `Lᵖ`.
* `TauCeti.SobolevSection.exists_represents_iff_forall_exists_value_ae_eq`: the sections
  representing elements of `W^{k,p}(V)` are those whose chart coordinates agree almost everywhere
  with elements of the scalar Sobolev space `W^{k,p}`.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton (1989), Chapter III, §2.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped Manifold ENNReal

universe u

namespace TauCeti

namespace FiniteBundleAtlas

section FiniteMeasure

variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- The image of a chart of a finite bundle atlas has finite measure for a measure that is finite on
compact sets, such as a Haar measure, since its closure is compact. -/
instance isFiniteMeasure_restrict_image (i : Fin A.n) :
    IsFiniteMeasure (μ.restrict (A.image i)) :=
  isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt (A.isCompact_closure_image i).measure_lt_top).ne

end FiniteMeasure

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

open Classical in
/-- The chart data of a finite bundle atlas: a section is read in chart `i` as `A.coord i s` on the
image `A.image i` of the chart, and as `0` off it. At each point the gluing of a family of functions
is read off from the function of any chart containing the point. -/
@[expose] def sectionChartData : SectionChartData E F (∀ x, V x) where
  n := A.n
  image := A.image
  overlap := A.overlap
  isOpen_overlap := A.isOpen_overlap
  overlap_subset_image := A.overlap_subset_image
  transition i i' := (A.overlap i i').piecewise (A.transition i i') id
  coordChange i i' := (A.overlap i i').piecewise
    (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)) 1
  coord i s := (A.image i : Set E).indicator (A.coord i s)
  transition_of_notMem _ _ _ hy := piecewise_eq_of_notMem _ _ _ hy
  coordChange_of_notMem _ _ _ hy := piecewise_eq_of_notMem _ _ _ hy
  coord_of_notMem _ _ _ hy := indicator_of_notMem (fun h ↦ hy (Or.inl h)) _
  coord_add i s t _ hy := by
    simp only [indicator_of_mem hy]
    exact A.coord_add i s t hy
  coord_smul i c s _ hy := by
    simp only [indicator_of_mem hy]
    exact A.coord_smul i c s hy
  coord_eq_coordChange i i' s _ hy := by
    rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ hy,
      indicator_of_mem (A.overlap_subset_image i i' hy),
      indicator_of_mem (A.overlap_subset_image i' i (A.transition_mem_overlap hy))]
    exact A.coord_eq_coordChange s hy
  exists_glue f := by
    classical
    let idx : M → Fin A.n := fun x ↦ (A.exists_mem_dom x).choose
    have hidx (x : M) : x ∈ A.dom (idx x) := (A.exists_mem_dom x).choose_spec
    refine ⟨fun x ↦ (A.triv (idx x)).symm x (f (idx x) (A.chart (idx x) x)), fun i' y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    have hov := A.chart_mem_overlap (hidx x) hx
    refine ⟨idx x, hov, ?_⟩
    rw [piecewise_eq_of_mem _ _ _ hov, piecewise_eq_of_mem _ _ _ hov, indicator_of_mem hy,
      A.coord_eq_coordChange _ hov, A.transition_chart hx, A.coord_chart _ (hidx x),
      (A.triv (idx x)).apply_mk_symm (A.dom_subset_baseSet _ (hidx x))]
    rfl

@[simp]
theorem sectionChartData_image (i : Fin A.n) : A.sectionChartData.image i = A.image i :=
  rfl

/-- The chart images of the section chart data of the atlas `A'.ofBaseSet h` of `V`, built on the
charts of an atlas `A'` of a second fibre bundle, are those of `A'`. -/
theorem sectionChartData_image_ofBaseSet {F' : Type*} [TopologicalSpace F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']
    (A' : FiniteBundleAtlas E M F' V')
    (h : ∀ i, closure (A'.dom i) ⊆ (trivializationAt F V (A'.center i)).baseSet) (i : Fin A'.n) :
    ((A'.ofBaseSet h).sectionChartData.image i : Set E) = A'.image i :=
  congrArg SetLike.coe (image_ofBaseSet (A := A') (h := h) i)

@[simp]
theorem sectionChartData_overlap (i i' : Fin A.n) :
    A.sectionChartData.overlap i i' = A.overlap i i' :=
  rfl

theorem sectionChartData_transition_of_mem {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    A.sectionChartData.transition i i' y = A.transition i i' y := by
  classical
  exact piecewise_eq_of_mem _ _ _ hy

theorem sectionChartData_coordChange_of_mem {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    A.sectionChartData.coordChange i i' y =
      (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) := by
  classical
  simp only [sectionChartData, piecewise_eq_of_mem _ _ _ hy]

theorem sectionChartData_coord_of_mem {i : Fin A.n} (s : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    A.sectionChartData.coord i s y = A.coord i s y :=
  indicator_of_mem hy _

/-- Almost everywhere on the image of chart `i`, a section is read in the chart data of the atlas
as `A.coord i s`. -/
theorem sectionChartData_coord_ae_eq [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    (i : Fin A.n) (s : ∀ x, V x) :
    A.sectionChartData.coord i s =ᵐ[μ.restrict (A.image i)] A.coord i s := by
  filter_upwards [ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy
  exact A.sectionChartData_coord_of_mem s hy

/-- On the image of chart `i`, a function is almost everywhere the reading of a section in the
chart data of the atlas exactly when it is almost everywhere its reading `A.coord i s`. -/
theorem ae_eq_sectionChartData_coord_iff [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) {i : Fin A.n} {s : ∀ x, V x} {f : E → F} :
    f =ᵐ[μ.restrict (A.image i)] A.sectionChartData.coord i s ↔
      f =ᵐ[μ.restrict (A.image i)] A.coord i s :=
  ⟨fun h ↦ h.trans (A.sectionChartData_coord_ae_eq μ i s),
    fun h ↦ h.trans (A.sectionChartData_coord_ae_eq μ i s).symm⟩

omit [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- Almost everywhere on a chart image of the section chart data of a second bundle `V'` read on
the charts of `A` is almost everywhere on the corresponding chart image of `A`. -/
theorem ae_image_ofBaseSet_iff [MeasurableSpace E] (μ : Measure E) {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
    [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) (i : Fin A.n)
    {P : E → Prop} :
    (∀ᵐ y ∂μ.restrict ((A.ofBaseSet h).sectionChartData.image i), P y) ↔
      ∀ᵐ y ∂μ.restrict (A.image i), P y := by
  rw [(A.ofBaseSet h).sectionChartData_image i, image_ofBaseSet]

section FiniteMeasure

variable [T2Space E] [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- The image of chart `i` in the chart data of a finite bundle atlas has finite measure. -/
instance isFiniteMeasure_restrict_sectionChartData_image (i : Fin A.sectionChartData.n) :
    IsFiniteMeasure (μ.restrict (A.sectionChartData.image i)) :=
  A.isFiniteMeasure_restrict_image μ i

/-- The image of chart `i` in the chart data of a finite bundle atlas has finite measure, for
`i` indexed by the charts of the atlas. Instance search does not identify `Fin A.n` with
`Fin A.sectionChartData.n`, so this is a separate instance. -/
instance isFiniteMeasure_restrict_sectionChartData_image' (i : Fin A.n) :
    IsFiniteMeasure (μ.restrict (A.sectionChartData.image i)) :=
  A.isFiniteMeasure_restrict_image μ i

end FiniteMeasure

end FiniteBundleAtlas

namespace FiniteBundleAtlas

section TangentHom

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The chart images of the section chart data of `V`-valued one-forms are those of `A`. -/
theorem sectionChartData_image_tangentHom (i : Fin A.n) :
    (A.tangentHom.sectionChartData.image i : Set E) = A.image i :=
  congrArg SetLike.coe ((A.tangentHom.sectionChartData_image i).trans (image_tangentHom A i))

/-- The chart images of the section chart data of `V`-valued one-forms on the atlas `A'.ofBaseSet h`
of `V`, built on the charts of an atlas `A'` of a second fibre bundle, are those of `A'`. -/
theorem sectionChartData_image_tangentHom_ofBaseSet {F' : Type*} [TopologicalSpace F']
    {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)]
    [FiberBundle F' V'] (A' : FiniteBundleAtlas E M F' V')
    (h : ∀ i, closure (A'.dom i) ⊆ (trivializationAt F V (A'.center i)).baseSet) (i : Fin A'.n) :
    ((A'.ofBaseSet h).tangentHom.sectionChartData.image i : Set E) = A'.image i :=
  ((A'.ofBaseSet h).sectionChartData_image_tangentHom i).trans
    (congrArg SetLike.coe (image_ofBaseSet (A := A') (h := h) i))

/-- The chart overlaps of the section chart data of `V`-valued one-forms are those of `A`. -/
theorem sectionChartData_overlap_tangentHom (i i' : Fin A.n) :
    A.tangentHom.sectionChartData.overlap i i' = A.overlap i i' :=
  (A.tangentHom.sectionChartData_overlap i i').trans (overlap_tangentHom A i i')

/-- On an overlap, the chart transitions of the section chart data of `V`-valued one-forms are
those of `A`. -/
theorem sectionChartData_transition_tangentHom {i i' : Fin A.n} {y : E}
    (hy : y ∈ A.overlap i i') :
    A.tangentHom.sectionChartData.transition i i' y = A.transition i i' y :=
  (A.tangentHom.sectionChartData_transition_of_mem (by rwa [overlap_tangentHom])).trans
    (congrFun (transition_tangentHom A i i') y)

/-- Almost everywhere on a chart image of the section chart data of one-forms is almost everywhere
on the corresponding chart image of `A`. -/
theorem ae_image_tangentHom_iff [MeasurableSpace E] (μ : Measure E) (i : Fin A.n) {P : E → Prop} :
    (∀ᵐ y ∂μ.restrict (A.tangentHom.sectionChartData.image i : Set E), P y) ↔
      ∀ᵐ y ∂μ.restrict (A.image i), P y := by
  rw [sectionChartData_image_tangentHom]

/-- Almost everywhere on an overlap of the section chart data of one-forms is almost everywhere
on the corresponding overlap of `A`. -/
theorem ae_overlap_tangentHom_iff [MeasurableSpace E] (μ : Measure E) (i i' : Fin A.n)
    {P : E → Prop} :
    (∀ᵐ y ∂μ.restrict (A.tangentHom.sectionChartData.overlap i i'), P y) ↔
      ∀ᵐ y ∂μ.restrict (A.overlap i i'), P y := by
  rw [sectionChartData_overlap_tangentHom]

/-- The chart images of the section chart data of `V`-valued one-forms have finite measure, for
the indices of `A`. Instance search does not identify `Fin A.n` with `Fin A.tangentHom.n`, so this
is a separate instance. -/
instance isFiniteMeasure_restrict_sectionChartData_image_tangentHom [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (i : Fin A.n) :
    IsFiniteMeasure (μ.restrict (A.tangentHom.sectionChartData.image i : Set E)) := by
  rw [sectionChartData_image_tangentHom]
  infer_instance

omit [NormedSpace ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- Almost everywhere on a chart image of the section chart data of one-forms with values in a
second bundle `V'`, read on the charts of `A`, is almost everywhere on the corresponding chart
image of `A`. This covers the product atlas `A.prod h`, which is an instance of `A.ofBaseSet`. -/
theorem ae_image_tangentHom_ofBaseSet_iff [MeasurableSpace E] (μ : Measure E)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
    [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
    [∀ x, ContinuousSMul ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) (i : Fin A.n)
    {P : E → Prop} :
    (∀ᵐ y ∂μ.restrict ((A.ofBaseSet h).tangentHom.sectionChartData.image i : Set E), P y) ↔
      ∀ᵐ y ∂μ.restrict (A.image i), P y := by
  rw [((A.ofBaseSet h).sectionChartData_image_tangentHom i).trans
    (congrArg SetLike.coe (image_ofBaseSet i))]

/-- On the overlap of charts `i` and `i'`, the coordinate change of the chart data of `V`-valued
one-forms is `η ↦ g ∘ η ∘ dτ`, for the coordinate change `g` of `V` and the chart transition `τ`. -/
theorem sectionChartData_coordChange_tangentHom_apply {i i' : Fin A.n} {y : E}
    (hy : y ∈ A.overlap i i') (η : E →L[ℝ] F) :
    A.tangentHom.sectionChartData.coordChange i i' y η =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (η.comp (fderiv ℝ (A.transition i i') y)) := by
  have hy' : y ∈ A.tangentHom.overlap i i' := by rwa [overlap_tangentHom]
  have hτ : A.tangentHom.transition i i' y ∈ A.tangentHom.image i := by
    rw [transition_tangentHom, image_tangentHom]
    exact A.overlap_subset_image i' i (A.transition_mem_overlap hy)
  have h := A.tangentHom.coord_eq_coordChange (fun x ↦ (A.tangentHom.triv i).symm x η) hy'
  rw [A.tangentHom.coord_triv_symm η hτ, A.coord_tangentHom_eq_coordChange _ hy,
    ← transition_tangentHom, A.tangentHom.coord_triv_symm η hτ, transition_tangentHom] at h
  rw [A.tangentHom.sectionChartData_coordChange_of_mem hy']
  exact h.symm

end TangentHom

end FiniteBundleAtlas

section Sobolev

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

variable [MeasurableSpace E] [BorelSpace E]

variable (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
  [Fact (1 ≤ p)] (k : ℕ)

/-- The chart transitions of a finite bundle atlas, being `C¹` diffeomorphisms between open sets,
carry null sets to null sets. -/
theorem FiniteBundleAtlas.aeTransition_sectionChartData [IsManifold 𝓘(ℝ, E) 1 M] :
    A.sectionChartData.AETransition μ := by
  refine A.sectionChartData.aeTransition_of_differentiableOn
    (fun i i' ↦ (A.differentiableOn_transition i i').congr fun _ hy ↦
      A.sectionChartData_transition_of_mem hy) (fun _ _ _ hy ↦ ?_) fun _ _ _ hy ↦ ?_
  · rw [A.sectionChartData_transition_of_mem hy]
    exact A.transition_mem_overlap hy
  · rw [A.sectionChartData_transition_of_mem hy,
      A.sectionChartData_transition_of_mem (A.transition_mem_overlap hy)]
    exact A.transition_transition hy

variable {A μ} in
/-- **Continuous representatives of chart expressions glue.** If the chart expression of a section
`s` in every chart `i` agrees almost everywhere on `A.image i` with a function `g i` continuous on
`A.image i`, then the `g i` are the chart expressions of a continuous section. -/
theorem FiniteBundleAtlas.exists_continuous_coord_eqOn_of_ae_eq [IsManifold 𝓘(ℝ, E) 1 M]
    {s : ∀ x, V x} {g : Fin A.n → E → F} (hg : ∀ i, ContinuousOn (g i) (A.image i))
    (hs : ∀ i, A.coord i s =ᵐ[μ.restrict (A.image i)] g i) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧
      ∀ i, EqOn (A.coord i t) (g i) (A.image i) := by
  refine A.exists_continuous_coord_eqOn hg fun i i' ↦ ?_
  -- The `g i` satisfy the cocycle relation of the chart expressions of `s` almost everywhere on
  -- the overlaps, since chart transitions preserve null sets, hence everywhere there, both sides
  -- being continuous on the open overlap.
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ (A.isOpen_overlap i i')
    ((hg i').mono (A.overlap_subset_image i i')) (A.continuousOn_coordChange_transition (hg i))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (A.overlap_subset_image i i') (hs i'),
      A.sectionChartData.aeTransition_iff.1 (A.aeTransition_sectionChartData μ) (i' := i') (hs i),
      ae_restrict_mem (A.isOpen_overlap i i').measurableSet] with y h' h hy
  rw [A.sectionChartData_transition_of_mem hy] at h
  rw [← h', ← h, A.coord_eq_coordChange s hy]

variable [FiniteDimensional ℝ F]

/-- The Sobolev space `W^{k,p}(V)` of sections of `V` with respect to the finite bundle atlas `A`:
the tuples of chartwise Sobolev components of sections, with the maximum of the component norms. -/
abbrev SobolevSection : Type u :=
  A.sectionChartData.sobolevSections μ p k

/-- **Completeness.** The Sobolev space of sections of a vector bundle is a Banach space. -/
instance SobolevSection.instCompleteSpace [IsManifold 𝓘(ℝ, E) 1 M] :
    CompleteSpace (SobolevSection A μ p k) :=
  SectionChartData.completeSpace_sobolevSections (A.aeTransition_sectionChartData μ)

variable {A μ p k} in
/-- **Uniqueness.** Two elements of `W^{k,p}(V)` whose chart data are the coordinates `A.coord i s`
of the same section are equal. -/
theorem SobolevSection.eq_of_ae_eq_coord {w w' : SobolevSection A μ p k} {s : ∀ x, V x}
    (hw : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (hw' : ∀ i, A.sectionChartData.chartValueL μ p k i w' =ᵐ[μ.restrict (A.image i)] A.coord i s) :
    w = w' :=
  SectionChartData.eq_of_ae_eq_coord (s := s)
    (fun i ↦ (hw i).trans (A.sectionChartData_coord_ae_eq μ i s).symm)
    (fun i ↦ (hw' i).trans (A.sectionChartData_coord_ae_eq μ i s).symm)

variable {A μ p k} in
/-- Every element of `W^{k,p}(V)` consists of the chartwise components of a section, read in the
charts of `A` as `A.coord i s`. -/
theorem SobolevSection.exists_ae_eq_coord (w : SobolevSection A μ p k) :
    ∃ s : ∀ x, V x, ∀ i,
      A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s := by
  obtain ⟨s, hs⟩ := SectionChartData.exists_section _ μ p k w
  exact ⟨s, fun i ↦ (hs i).trans (A.sectionChartData_coord_ae_eq μ i s)⟩

variable {A μ p k} in
/-- The chart data of a sum are almost everywhere the readings of the sum of the sections. -/
theorem SobolevSection.chartValueL_add_ae_coord {w w' : SobolevSection A μ p k}
    {s t : ∀ x, V x} {i : Fin A.n}
    (hs : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (ht : A.sectionChartData.chartValueL μ p k i w' =ᵐ[μ.restrict (A.image i)] A.coord i t) :
    A.sectionChartData.chartValueL μ p k i (w + w' : SobolevSection A μ p k)
      =ᵐ[μ.restrict (A.image i)] A.coord i (s + t) :=
  (SectionChartData.chartValueL_add_ae_coord (hs.trans (A.sectionChartData_coord_ae_eq μ i s).symm)
    (ht.trans (A.sectionChartData_coord_ae_eq μ i t).symm)).trans
      (A.sectionChartData_coord_ae_eq μ i (s + t))

variable {A μ p k} in
/-- The chart data of a multiple are almost everywhere the readings of the multiple of the
section. -/
theorem SobolevSection.chartValueL_smul_ae_coord (c : ℝ) {w : SobolevSection A μ p k}
    {s : ∀ x, V x} {i : Fin A.n}
    (hs : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s) :
    A.sectionChartData.chartValueL μ p k i (c • w : SobolevSection A μ p k)
      =ᵐ[μ.restrict (A.image i)] A.coord i (c • s) :=
  (SectionChartData.chartValueL_smul_ae_coord c
    (hs.trans (A.sectionChartData_coord_ae_eq μ i s).symm)).trans
      (A.sectionChartData_coord_ae_eq μ i (c • s))

variable {A μ p k} in
/-- The section `s` represents `w ∈ W^{k,p}(V)`: in every chart of `A` the chart data of `w` agree
almost everywhere with the reading `A.coord i s`. -/
abbrev SobolevSection.Represents (w : SobolevSection A μ p k) (s : ∀ x, V x) : Prop :=
  ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s

variable {A μ p k} in
/-- If the chart data of `w` in chart `i` are the reading of a section `s`, then on every open set
`U` inside the chart image `A.image i` the restriction of the `j`-th chart-`i` component of `w` has
the values of the `j`-th coordinate of `A.coord i s` in the basis `Module.finBasis ℝ F`. -/
theorem SobolevSection.value_restrictL_ae_eq_repr_coord {w : SobolevSection A μ p k}
    {s : ∀ x, V x} {i : Fin A.n}
    (hs : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    {U : Opens E} (hU : U ≤ A.image i) (j : Fin (Module.finrank ℝ F)) :
    (Wkp.value k (Wkp.restrictL hU k ((w : A.sectionChartData.SobolevData μ p k) i j)) : E → ℝ)
      =ᵐ[μ.restrict U] fun y ↦ (Module.finBasis ℝ F).repr (A.coord i s y) j :=
  (Wkp.value_restrictL_ae hU k _).trans (ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 hU) (SectionChartData.value_ae_eq_repr_coord hs j))

variable {A μ p k} in
/-- Representatives of two Sobolev sections add to a representative of their sum. -/
theorem SobolevSection.Represents.add {w w' : SobolevSection A μ p k} {s s' : ∀ x, V x}
    (hs : w.Represents s) (hs' : w'.Represents s') : (w + w').Represents (s + s') :=
  fun i ↦ chartValueL_add_ae_coord (hs i) (hs' i)

variable {A μ p k} in
/-- A scalar multiple of a representative represents the scalar multiple of the section. -/
theorem SobolevSection.Represents.smul (c : ℝ) {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : w.Represents s) : (c • w).Represents (c • s) :=
  fun i ↦ chartValueL_smul_ae_coord c (hs i)

variable {A μ p k} in
/-- Forgetting the `d` highest derivatives of `w ∈ W^{k+d,p}(V)` keeps its representatives: a
section represents the image of `w` in `W^{k,p}(V)` exactly when it represents `w`. -/
@[simp]
theorem SobolevSection.represents_lowerOrdersL_iff (d : ℕ) {w : SobolevSection A μ p (k + d)}
    {s : ∀ x, V x} :
    Represents (A.sectionChartData.lowerOrdersL μ p k d w) s ↔ w.Represents s :=
  forall_congr' fun i ↦ by rw [SectionChartData.chartValueL_lowerOrdersL]

variable {A μ p k} in
/-- Forgetting the highest derivative of `w ∈ W^{k+1,p}(V)` keeps its representatives: a section
represents the image of `w` in `W^{k,p}(V)` exactly when it represents `w`. -/
@[simp]
theorem SobolevSection.represents_lowerOrderL_iff {w : SobolevSection A μ p (k + 1)}
    {s : ∀ x, V x} :
    Represents (A.sectionChartData.lowerOrderL μ p k w) s ↔ w.Represents s := by
  rw [← SectionChartData.lowerOrdersL_one]
  exact represents_lowerOrdersL_iff 1

variable {A μ p k} in
/-- A representative of `w ∈ W^{k+d,p}(V)` represents its image in `W^{k,p}(V)`, which forgets the
`d` highest derivatives. -/
theorem SobolevSection.Represents.lowerOrdersL (d : ℕ) {w : SobolevSection A μ p (k + d)}
    {s : ∀ x, V x} (hs : w.Represents s) :
    Represents (A.sectionChartData.lowerOrdersL μ p k d w) s :=
  (represents_lowerOrdersL_iff d).2 hs

variable {A μ p k} in
/-- A representative of `w ∈ W^{k+1,p}(V)` represents its image in `W^{k,p}(V)`, which forgets the
highest derivative. -/
theorem SobolevSection.Represents.lowerOrderL {w : SobolevSection A μ p (k + 1)} {s : ∀ x, V x}
    (hs : w.Represents s) : Represents (A.sectionChartData.lowerOrderL μ p k w) s :=
  represents_lowerOrderL_iff.2 hs

variable {A μ p} in
/-- A section representing an element of `W^{j',p}(V)` represents an element of `W^{j,p}(V)` for
every `j ≤ j'`: forget the highest derivatives. -/
theorem SobolevSection.exists_represents_of_le {j j' : ℕ} (hj : j ≤ j') {s : ∀ x, V x}
    (h : ∃ w : SobolevSection A μ p j', w.Represents s) :
    ∃ w : SobolevSection A μ p j, w.Represents s := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨w, hw⟩ := h
  exact ⟨A.sectionChartData.lowerOrdersL μ p j e w, hw.lowerOrdersL e⟩

variable {A μ p k} in
/-- A chosen section representing `w ∈ W^{k,p}(V)`. -/
def SobolevSection.representative (w : SobolevSection A μ p k) : ∀ x, V x :=
  (exists_ae_eq_coord w).choose

variable {A μ p k} in
/-- The chosen representative of `w` represents `w`. -/
theorem SobolevSection.represents_representative (w : SobolevSection A μ p k) :
    w.Represents w.representative :=
  (exists_ae_eq_coord w).choose_spec

variable {A μ p k} in
/-- **Sections with Sobolev components.** A section `s` represents an element of `W^{k,p}(V)`
exactly when, in every chart, the components of its reading agree almost everywhere on the chart
image with elements of the scalar Sobolev space `W^{k,p}`. For `k = 0`,
`exists_represents_iff_forall_memLp_repr_coord` states this with `Lᵖ` membership. -/
theorem SobolevSection.exists_represents_iff_forall_exists_value_ae_eq {s : ∀ x, V x} :
    (∃ w : SobolevSection A μ p k, w.Represents s) ↔
      ∀ (i : Fin A.n) (j : Fin (Module.finrank ℝ F)), ∃ u : Wkp μ (A.image i) p k,
        (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict (A.image i)]
          fun y ↦ (Module.finBasis ℝ F).repr (A.coord i s y) j := by
  refine ⟨fun ⟨w, hw⟩ i j ↦ ⟨(w : A.sectionChartData.SobolevData μ p k) i j,
    (SectionChartData.value_ae_eq_repr_coord
      ((A.ae_eq_sectionChartData_coord_iff μ).2 (hw i)) j).trans
        ((A.sectionChartData_coord_ae_eq μ i s).fun_comp
          fun v ↦ (Module.finBasis ℝ F).repr v j)⟩, fun h ↦ ?_⟩
  choose u hu using h
  have hcoord (i : Fin A.n) : A.sectionChartData.chartValueL μ p k i u
      =ᵐ[μ.restrict (A.image i)] A.sectionChartData.coord i s := by
    refine A.sectionChartData.chartValueL_ae_eq_coord μ p k fun j ↦ ?_
    filter_upwards [hu i j, A.sectionChartData_coord_ae_eq μ i s] with y hy hy'
    rw [hy', Module.Basis.coord_apply]
    exact hy
  exact ⟨⟨u, (A.sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨s, hcoord⟩⟩,
    fun i ↦ (hcoord i).trans (A.sectionChartData_coord_ae_eq μ i s)⟩

variable {A μ p} in
/-- **`Lᵖ` sections.** A section `t` represents an element of `W^{0,p}(V) = Lᵖ(V)` exactly when, in
every chart, the coordinates of its reading lie in `Lᵖ` of the chart image. -/
theorem SobolevSection.exists_represents_iff_forall_memLp_repr_coord {t : ∀ x, V x} :
    (∃ w : SobolevSection A μ p 0, w.Represents t) ↔
      ∀ (j : Fin A.n) (m : Fin (Module.finrank ℝ F)),
        MemLp (fun y ↦ (Module.finBasis ℝ F).repr (A.coord j t y) m) p
          (μ.restrict (A.image j)) := by
  refine exists_represents_iff_forall_exists_value_ae_eq.trans
    (forall₂_congr fun j m ↦ ⟨fun ⟨u, hu⟩ ↦ (Lp.memLp _).ae_eq hu, fun h ↦ ⟨h.toLp _, ?_⟩⟩)
  rw [Wkp.value_zero]
  exact h.coeFn_toLp

end Sobolev

end TauCeti
