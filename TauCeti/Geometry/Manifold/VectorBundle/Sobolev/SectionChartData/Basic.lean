/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Abstract chart data for Sobolev spaces of sections

This file constructs the Banach space `C.sobolevSections μ p k` of Sobolev sections of order `k`
and exponent `1 ≤ p ≤ ∞` from abstract chart data `C : TauCeti.SectionChartData E F S`: finitely
many open sets `C.image i` of a finite-dimensional real inner product space `E` on which the
elements `s` of a real vector space `S` of sections are read as `F`-valued functions `C.coord i s`
(for a finite-dimensional model fibre `F`), together with overlaps `C.overlap i i' ⊆ C.image i'`,
chart transitions and linear coordinate changes relating the readings in charts `i` and `i'` on the
overlaps, and a gluing property.

Fixing the standard basis `Module.finBasis ℝ F` of `F`, an element of the space is a tuple of scalar
Sobolev functions `w i j ∈ W^{k,p}(C.image i)` (the components in chart `i`), one for each chart
and each basis vector, that are the components of a single section: there is a section `s` with
`C.chartValueL μ p k i w = C.coord i s` almost everywhere on `C.image i` for every `i`, with respect
to a Haar measure `μ` of `E`. These tuples form the submodule `C.sobolevSections μ p k` of the
finite product of scalar Sobolev spaces, which carries the product norm, the maximum of the
chartwise component norms.

Being the components of a section is equivalent to the chart data satisfying the cocycle relation
on every overlap (`TauCeti.SectionChartData.mem_sobolevSections_iff_forall_compatible`). In one
direction a section is glued from the chart data; in the other the relation is read off from the
section, which needs that chart transitions carry null sets to null sets
(`TauCeti.SectionChartData.AETransition`). Each relation is closed in the product of Sobolev
spaces, because convergence in `Lᵖ` gives almost everywhere convergence along a subsequence, so
the submodule is closed (`TauCeti.SectionChartData.isClosed_sobolevSections`) and complete
(`TauCeti.SectionChartData.completeSpace_sobolevSections`).

Finite bundle atlases over manifolds without boundary instantiate this construction in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic`, and the analogue for bases with boundary is
built from it in `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic`. Constant fibre
maps acting on chartwise Sobolev tuples are in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.FiberMap`.

## Main definitions

* `TauCeti.SectionChartData`: chart data reading sections as functions on open subsets of `E`.
* `TauCeti.SectionChartData.SobolevData.mapL`: a continuous linear map on each chart applied to
  every component of a tuple in that chart.
* `TauCeti.SectionChartData.chartValueL`: the `F`-valued `Lᵖ` function on `C.image i` assembled
  from the chart-`i` Sobolev components of a tuple.
* `TauCeti.SectionChartData.sobolevSections`: the tuples of chartwise Sobolev components of
  sections.
* `TauCeti.SectionChartData.lowerOrderL`: the continuous inclusion of order `k + 1` into order `k`,
  `TauCeti.SectionChartData.lowerOrdersL` that of order `k + d` into order `k`, and
  `TauCeti.SectionChartData.lowerToZeroL` that of order `m` into order `0`.
* `TauCeti.SectionChartData.chartValuesL`: the chart data of a Sobolev section, forgetting all its
  weak derivatives; it is injective (`TauCeti.SectionChartData.chartValuesL_injective`).
* `TauCeti.SectionChartData.componentsL`: the chart-`i` components of a Sobolev section, as
  `W^{k,p}` functions on the image of chart `i`.
* `TauCeti.SectionChartData.chartFunctionalL`: the scalar reading of a Sobolev section in chart `i`
  through a model-fibre functional `ℓ`, whose values are `ℓ` applied to the chart data.
* `TauCeti.SectionChartData.ofComponents`: the linear map into the Sobolev sections from a space of
  sections with chartwise Sobolev components.

## Main results

* `TauCeti.SectionChartData.aeTransition_of_differentiableOn`: differentiable chart transitions
  preserve null sets.
* `TauCeti.SectionChartData.mem_sobolevSections_iff_forall_compatible`: a tuple consists of the
  components of a section exactly when its chart data satisfy the cocycle relations.
* `TauCeti.SectionChartData.isClosed_sobolevSections`,
  `TauCeti.SectionChartData.completeSpace_sobolevSections`: closedness and completeness.
* `TauCeti.SectionChartData.eq_of_ae_eq_coord`: an element of the Sobolev sections is determined by
  the section whose readings its chart data are.
* `TauCeti.SectionChartData.exists_continuousLinearMap_chartValueL_ae_eq`: continuous linear maps
  into the chartwise Sobolev spaces whose values are those of the components of a Sobolev section
  assemble into a continuous linear map between spaces of Sobolev sections keeping the section.
* `TauCeti.SectionChartData.norm_le_sum_of_norm_le`: the norm is at most the sum of the component
  norms.
* `TauCeti.SectionChartData.chartValueL_ae_eq_smul`: multiplying the chart-`i` components of a
  tuple by a scalar function multiplies its chart data by that function.
* `TauCeti.SectionChartData.chartValueL_ae_congr`: tuples whose chart-`i` components have the same
  values have the same chart data in chart `i`.
* `TauCeti.SectionChartData.lowerOrdersL_lowerOrdersL`: order inclusions compose.
* `TauCeti.SectionChartData.chartValueL_eqRec`, `TauCeti.SectionChartData.value_eqRec`:
  chart and scalar readings respect order transport.
* `TauCeti.SectionChartData.chartValueL_lowerOrdersL`,
  `TauCeti.SectionChartData.value_lowerOrdersL`:
  order inclusions preserve chart data and scalar component values.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton (1989), Chapter III, §2.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Topology ENNReal

universe u

namespace TauCeti

/-- Chart data for sections: finitely many open sets `image i` of `E` on which the elements `s` of
a real vector space `S` of sections are read as `F`-valued functions `coord i s`, linearly at each
point of `image i`. On the overlap `overlap i i' ⊆ image i'` of charts `i` and `i'`, read in chart
`i'`, the two readings are related through the chart transition `transition i i'` and the linear
coordinate change `coordChange i i'`. Every family of functions, one per chart, glues to a section
that agrees at each point of `image i'` with the coordinate change of one of them. Off the
overlaps the chart transitions are the identity and the coordinate changes are `1`, and the
readings in chart `i` vanish off the points at which the laws read them: `image i` and the images
of the overlaps `overlap i i'` under the chart transitions `transition i i'`. So chart data are
determined by their sets and their values at these points (`TauCeti.SectionChartData.ext`).
Finite bundle atlases over manifolds with and without boundary give such data. -/
structure SectionChartData (E : Type*) [TopologicalSpace E] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : Type*) [AddCommGroup S] [Module ℝ S] where
  /-- The number of charts. -/
  n : ℕ
  /-- The open set on which sections are read in chart `i`. -/
  image : Fin n → Opens E
  /-- The overlap of charts `i` and `i'`, read in chart `i'`. -/
  overlap : Fin n → Fin n → Set E
  isOpen_overlap : ∀ i i', IsOpen (overlap i i')
  overlap_subset_image : ∀ i i', overlap i i' ⊆ image i'
  /-- The chart transition from chart `i'` to chart `i`. -/
  transition : Fin n → Fin n → E → E
  /-- The coordinate change from chart `i` to chart `i'`, at a point of chart `i'`. -/
  coordChange : Fin n → Fin n → E → F →L[ℝ] F
  /-- A section read in chart `i`. -/
  coord : Fin n → S → E → F
  transition_of_notMem : ∀ i i', ∀ y ∉ overlap i i', transition i i' y = y
  coordChange_of_notMem : ∀ i i', ∀ y ∉ overlap i i', coordChange i i' y = 1
  coord_of_notMem : ∀ i s, ∀ y ∉ (image i : Set E) ∪ ⋃ i', transition i i' '' overlap i i',
    coord i s y = 0
  coord_add : ∀ i s t, ∀ y ∈ image i, coord i (s + t) y = coord i s y + coord i t y
  coord_smul : ∀ i (c : ℝ) s, ∀ y ∈ image i, coord i (c • s) y = c • coord i s y
  coord_eq_coordChange : ∀ i i' s, ∀ y ∈ overlap i i',
    coord i' s y = coordChange i i' y (coord i s (transition i i' y))
  exists_glue : ∀ f : Fin n → E → F, ∃ s, ∀ i', ∀ y ∈ image i', ∃ i, y ∈ overlap i i' ∧
    coord i' s y = coordChange i i' y (f i (transition i i' y))

namespace SectionChartData

section Coordinates

variable {E : Type*} [TopologicalSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData E F S)

/-- **Extensionality.** Chart data are equal when they have the same sets, the same chart
transitions and coordinate changes on the overlaps, and the same readings in chart `i` on the
image of chart `i` and on the images of the overlaps under the chart transitions to chart `i`. -/
@[ext (iff := false)]
theorem ext {C C' : SectionChartData E F S} (hn : C.n = C'.n)
    (himage : ∀ i, C.image i = C'.image (Fin.cast hn i))
    (hoverlap : ∀ i i', C.overlap i i' = C'.overlap (Fin.cast hn i) (Fin.cast hn i'))
    (htransition : ∀ i i', ∀ y ∈ C.overlap i i',
      C.transition i i' y = C'.transition (Fin.cast hn i) (Fin.cast hn i') y)
    (hcoordChange : ∀ i i', ∀ y ∈ C.overlap i i',
      C.coordChange i i' y = C'.coordChange (Fin.cast hn i) (Fin.cast hn i') y)
    (hcoord : ∀ i s, ∀ y ∈ (C.image i : Set E) ∪ ⋃ i', C.transition i i' '' C.overlap i i',
      C.coord i s y = C'.coord (Fin.cast hn i) s y) :
    C = C' := by
  cases C with
  | mk n image overlap _ _ transition coordChange coord htr hcc hco _ _ _ _ =>
  cases C' with
  | mk n' image' overlap' _ _ transition' coordChange' coord' htr' hcc' hco' _ _ _ _ =>
  obtain rfl : n = n' := hn
  simp only [Fin.cast_eq_self] at himage hoverlap htransition hcoordChange hcoord
  obtain rfl : image = image' := funext himage
  obtain rfl : overlap = overlap' := funext fun i ↦ funext (hoverlap i)
  obtain rfl : transition = transition' := by
    funext i i' y
    by_cases hy : y ∈ overlap i i'
    exacts [htransition i i' y hy, (htr i i' y hy).trans (htr' i i' y hy).symm]
  obtain rfl : coordChange = coordChange' := by
    funext i i' y
    by_cases hy : y ∈ overlap i i'
    exacts [hcoordChange i i' y hy, (hcc i i' y hy).trans (hcc' i i' y hy).symm]
  obtain rfl : coord = coord' := by
    funext i s y
    by_cases hy : y ∈ (image i : Set E) ∪ ⋃ i', transition i i' '' overlap i i'
    exacts [hcoord i s y hy, (hco i s y hy).trans (hco' i s y hy).symm]
  rfl

theorem coord_zero (i : Fin C.n) {y : E} (hy : y ∈ C.image i) : C.coord i 0 y = 0 := by
  simpa using C.coord_smul i 0 0 y hy

/-- Chart transitions carry null sets to null sets: a property holding almost everywhere on the
image of chart `i` holds, after composition with the chart transition, almost everywhere on the
overlap of charts `i` and `i'`. -/
def AETransition [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ ⦃i i' : Fin C.n⦄ ⦃P : E → Prop⦄, (∀ᵐ y ∂μ.restrict (C.image i), P y) →
    ∀ᵐ y ∂μ.restrict (C.overlap i i'), P (C.transition i i' y)

theorem aeTransition_iff [MeasurableSpace E] {μ : Measure E} :
    C.AETransition μ ↔ ∀ ⦃i i' : Fin C.n⦄ ⦃P : E → Prop⦄,
      (∀ᵐ y ∂μ.restrict (C.image i), P y) →
        ∀ᵐ y ∂μ.restrict (C.overlap i i'), P (C.transition i i' y) :=
  Iff.rfl

end Coordinates

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData E F S)

/-- **Chart transitions preserve null sets.** Chart transitions that are differentiable on the
overlaps and inverse to each other carry null sets of an additive Haar measure to null sets. -/
theorem aeTransition_of_differentiableOn {μ : Measure E} [μ.IsAddHaarMeasure]
    (hd : ∀ i i', DifferentiableOn ℝ (C.transition i i') (C.overlap i i'))
    (hmaps : ∀ i i', MapsTo (C.transition i i') (C.overlap i i') (C.overlap i' i))
    (hinv : ∀ i i', ∀ y ∈ C.overlap i i', C.transition i' i (C.transition i i' y) = y) :
    C.AETransition μ := by
  refine C.aeTransition_iff.2 fun i i' P h ↦ ?_
  exact ae_restrict_comp_of_leftInvOn μ (C.isOpen_overlap i i').measurableSet.nullMeasurableSet
    (hd i' i) (hmaps i i') (hinv i i')
    (ae_restrict_of_ae_restrict_of_subset (C.overlap_subset_image i' i) h)

end Transition

section Sobolev

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S]

variable (C : SectionChartData E F S) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
  [Fact (1 ≤ p)] (k : ℕ)

/-- Tuples of scalar Sobolev functions of order `k`, one on the image of each chart for each vector
of the standard basis `Module.finBasis ℝ F` of the model fibre. -/
abbrev SobolevData : Type u :=
  ∀ (i : Fin C.n) (_ : Fin (finrank ℝ F)), Wkp μ (C.image i) p k

namespace SobolevData

variable {C μ p k} {p' : ℝ≥0∞} [Fact (1 ≤ p')] {k' : ℕ}

/-- Applies a continuous linear map between scalar Sobolev spaces of the image of chart `i` to
every chart-`i` component of a tuple. -/
def mapL (T : ∀ i : Fin C.n, Wkp μ (C.image i) p k →L[ℝ] Wkp μ (C.image i) p' k') :
    C.SobolevData μ p k →L[ℝ] C.SobolevData μ p' k' :=
  ContinuousLinearMap.piMap fun i ↦ ContinuousLinearMap.piMap fun _ ↦ T i

omit [FiniteDimensional ℝ F] in
@[simp]
theorem mapL_apply (T : ∀ i : Fin C.n, Wkp μ (C.image i) p k →L[ℝ] Wkp μ (C.image i) p' k')
    (w : C.SobolevData μ p k) (i : Fin C.n) (j : Fin (finrank ℝ F)) :
    mapL T w i j = T i (w i j) := by
  rfl

end SobolevData

/-- The `F`-valued `Lᵖ` function on the image of chart `i` whose components in the basis
`Module.finBasis ℝ F` are the values of the chart-`i` entries of a tuple of Sobolev functions. -/
def chartValueL (i : Fin C.n) : C.SobolevData μ p k →L[ℝ] Lp F p (μ.restrict (C.image i)) :=
  ∑ j, ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (finBasis ℝ F j)).compLpL p _).comp
    ((Wkp.valueL k).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (finrank ℝ F) ↦ Wkp μ (C.image i) p k) j).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : Fin C.n ↦ ∀ _ : Fin (finrank ℝ F), Wkp μ (C.image i) p k) i)))

/-- Almost everywhere on the image of chart `i`, the chart data of a tuple are the combination of
the basis vectors of `F` with the values of its chart-`i` components. -/
theorem chartValueL_apply_ae (i : Fin C.n) (w : C.SobolevData μ p k) :
    ∀ᵐ y ∂μ.restrict (C.image i),
      C.chartValueL μ p k i w y = ∑ j, Wkp.value k (w i j) y • finBasis ℝ F j := by
  have heq : C.chartValueL μ p k i w = ∑ j,
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (finBasis ℝ F j)).compLpL p _
        (Wkp.value k (w i j)) := by
    simp [chartValueL]
  have hsum := Lp.coeFn_finsetSum (μ := μ.restrict (C.image i)) (p := p) Finset.univ fun j ↦
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (finBasis ℝ F j)).compLpL p _
      (Wkp.value k (w i j))
  have hj (j : Fin (finrank ℝ F)) := ContinuousLinearMap.coeFn_compLpL (p := p)
    (μ := μ.restrict (C.image i)) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (finBasis ℝ F j))
    (Wkp.value k (w i j))
  filter_upwards [hsum, ae_all_iff.2 hj] with y hy hy'
  rw [heq, hy, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [hy' j]

/-- A tuple whose chart-`i` components are, almost everywhere, the components of the reading of a
section `s` in chart `i` has chart data equal to that reading almost everywhere. -/
theorem chartValueL_ae_eq_coord {w : C.SobolevData μ p k} {s : S} {i : Fin C.n}
    (h : ∀ j, (Wkp.value k (w i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ (finBasis ℝ F).coord j (C.coord i s y)) :
    C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s := by
  filter_upwards [C.chartValueL_apply_ae μ p k i w, ae_all_iff.2 h] with y hy hj
  rw [hy]
  simp_rw [hj, Basis.coord_apply]
  exact (finBasis ℝ F).sum_repr _

variable {C μ p k} in
/-- The components of the chart data of a tuple of Sobolev functions are the values of its
entries: if the chart data in chart `i` agree almost everywhere with a function `f`, for instance
the reading of a section, then the `j`th component of `f` in the basis `Module.finBasis ℝ F` is the
value of the entry `w i j`, almost everywhere on `C.image i`. -/
theorem value_ae_eq_repr_coord {w : C.SobolevData μ p k} {i : Fin C.n} {f : E → F}
    (hf : C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] f) (j : Fin (finrank ℝ F)) :
    (Wkp.value k (w i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ (finBasis ℝ F).repr (f y) j := by
  filter_upwards [C.chartValueL_apply_ae μ p k i w, hf] with y hy hy'
  rw [← hy', hy, (finBasis ℝ F).repr_sum_self]

/-- The chart data in chart `i` of a tuple equal the reading of a section `s` almost everywhere
exactly when its chart-`i` components are, almost everywhere, the components of that reading. -/
theorem chartValueL_ae_eq_coord_iff {w : C.SobolevData μ p k} {s : S} {i : Fin C.n} :
    C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s ↔
      ∀ j, (Wkp.value k (w i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
        fun y ↦ (finBasis ℝ F).coord j (C.coord i s y) := by
  refine ⟨fun h j ↦ ?_, C.chartValueL_ae_eq_coord μ p k⟩
  simpa only [Basis.coord_apply] using value_ae_eq_repr_coord h j

/-- If the chart-`i` components of `w'` are those of `w` multiplied by a function `ψ` on the image
of chart `i`, almost everywhere, then so are the chart data in chart `i`. -/
theorem chartValueL_ae_eq_smul {w w' : C.SobolevData μ p k} {i : Fin C.n} {ψ : E → ℝ}
    (h : ∀ j, (Wkp.value k (w' i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ ψ y * Wkp.value k (w i j) y) :
    C.chartValueL μ p k i w' =ᵐ[μ.restrict (C.image i)]
      fun y ↦ ψ y • C.chartValueL μ p k i w y := by
  filter_upwards [C.chartValueL_apply_ae μ p k i w', C.chartValueL_apply_ae μ p k i w,
    ae_all_iff.2 h] with y hy' hy hj
  rw [hy', hy, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j, mul_smul]

variable {C μ p k} in
/-- Tuples, of any exponents and orders, whose chart-`i` components have the same values almost
everywhere have the same chart data in chart `i` almost everywhere. -/
theorem chartValueL_ae_congr {q : ℝ≥0∞} [Fact (1 ≤ q)] {k' : ℕ} {w : C.SobolevData μ p k}
    {v : C.SobolevData μ q k'} {i : Fin C.n}
    (h : ∀ j, (Wkp.value k (w i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)] Wkp.value k' (v i j)) :
    C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.chartValueL μ q k' i v := by
  filter_upwards [C.chartValueL_apply_ae μ p k i w, C.chartValueL_apply_ae μ q k' i v,
    ae_all_iff.2 h] with y hw hv hj
  rw [hw, hv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j]

/-- Forgetting the highest derivative of every component does not change the chart data. -/
theorem chartValueL_lowerOrderL (i : Fin C.n) (w : C.SobolevData μ p (k + 1)) :
    C.chartValueL μ p k i (fun i j ↦ Wkp.lowerOrderL k (w i j)) =
      C.chartValueL μ p (k + 1) i w := by
  simp only [chartValueL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Wkp.valueL_apply, Wkp.valueL_apply, Wkp.value_succ, Wkp.lowerOrderL_apply]

variable {C μ p k} in
/-- The chart data of a sum of tuples are almost everywhere the reading of the sum of the
sections whose readings the chart data of the summands are. -/
theorem chartValueL_add_ae_coord {w w' : C.SobolevData μ p k} {s t : S} {i : Fin C.n}
    (hs : C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s)
    (ht : C.chartValueL μ p k i w' =ᵐ[μ.restrict (C.image i)] C.coord i t) :
    C.chartValueL μ p k i (w + w') =ᵐ[μ.restrict (C.image i)] C.coord i (s + t) := by
  filter_upwards [hs, ht, ae_restrict_mem (C.image i).isOpen.measurableSet,
    Lp.coeFn_add (C.chartValueL μ p k i w) (C.chartValueL μ p k i w')] with y hy ht hyU hadd
  rw [map_add, hadd, Pi.add_apply, hy, ht, C.coord_add i s t y hyU]

variable {μ p k} in
/-- The chart data of the zero tuple are almost everywhere the reading of the zero section. -/
theorem chartValueL_zero_ae_coord (i : Fin C.n) :
    C.chartValueL μ p k i 0 =ᵐ[μ.restrict (C.image i)] C.coord i 0 := by
  filter_upwards [ae_restrict_mem (C.image i).isOpen.measurableSet,
    Lp.coeFn_zero F p (μ.restrict (C.image i))] with y hyU h0
  rw [map_zero, h0, Pi.zero_apply, C.coord_zero i hyU]

variable {C μ p k} in
/-- The chart data of a multiple of a tuple are almost everywhere the reading of the multiple of
the section whose reading the chart data of the tuple are. -/
theorem chartValueL_smul_ae_coord (c : ℝ) {w : C.SobolevData μ p k} {s : S} {i : Fin C.n}
    (hs : C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s) :
    C.chartValueL μ p k i (c • w) =ᵐ[μ.restrict (C.image i)] C.coord i (c • s) := by
  filter_upwards [hs, ae_restrict_mem (C.image i).isOpen.measurableSet,
    Lp.coeFn_smul c (C.chartValueL μ p k i w)] with y hy hyU hsmul
  rw [map_smul, hsmul, Pi.smul_apply, hy, C.coord_smul i c s y hyU]

/-- The chart-`i'` data of a tuple are related to its chart-`i` data by the coordinate change on
the overlap of the two charts, almost everywhere. -/
def Compatible (w : C.SobolevData μ p k) (i i' : Fin C.n) : Prop :=
  ∀ᵐ y ∂μ.restrict (C.overlap i i'), C.chartValueL μ p k i' w y =
    C.coordChange i i' y (C.chartValueL μ p k i w (C.transition i i' y))

theorem compatible_iff {w : C.SobolevData μ p k} {i i' : Fin C.n} :
    C.Compatible μ p k w i i' ↔ ∀ᵐ y ∂μ.restrict (C.overlap i i'), C.chartValueL μ p k i' w y =
      C.coordChange i i' y (C.chartValueL μ p k i w (C.transition i i' y)) :=
  Iff.rfl

/-- The tuples of chartwise Sobolev components of sections: a tuple `w` belongs to it when some
section `s` has, in every chart `i`, reading equal almost everywhere on `C.image i` to the function
assembled from the chart-`i` components of `w`. -/
def sobolevSections : Submodule ℝ (C.SobolevData μ p k) where
  carrier := {w | ∃ s : S, ∀ i, C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s}
  add_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ ↦
    ⟨s + t, fun i ↦ chartValueL_add_ae_coord (hs i) (ht i)⟩
  zero_mem' := ⟨0, C.chartValueL_zero_ae_coord⟩
  smul_mem' c _ := fun ⟨s, hs⟩ ↦ ⟨c • s, fun i ↦ chartValueL_smul_ae_coord c (hs i)⟩

theorem mem_sobolevSections_iff {w : C.SobolevData μ p k} :
    w ∈ C.sobolevSections μ p k ↔
      ∃ s : S, ∀ i, C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s :=
  Iff.rfl

/-- For a zero-dimensional model fibre, the chart tuples of Sobolev sections have no fibre
components, so the Sobolev section space is a subsingleton. -/
theorem subsingleton_sobolevSections_of_finrank_eq_zero (hF : finrank ℝ F = 0) :
    Subsingleton (C.sobolevSections μ p k) := by
  refine ⟨fun a b ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ ?_)⟩
  exact (Nat.not_lt_zero _ (j.isLt.trans_le hF.le)).elim

variable {C μ p k}

/-- The components of a section satisfy the cocycle relation on every overlap. -/
theorem compatible_of_mem (hC : C.AETransition μ) {w : C.SobolevData μ p k}
    (hw : w ∈ C.sobolevSections μ p k) (i i' : Fin C.n) : C.Compatible μ p k w i i' := by
  obtain ⟨s, hs⟩ := hw
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (C.overlap_subset_image i i') (hs i'),
    C.aeTransition_iff.1 hC (i' := i') (hs i),
    ae_restrict_mem (C.isOpen_overlap i i').measurableSet] with y h' h hy
  rw [h', h, C.coord_eq_coordChange i i' s y hy]

/-- **Gluing.** Chart data satisfying the cocycle relation on every overlap are the components of
a section. -/
theorem mem_sobolevSections_of_forall_compatible {w : C.SobolevData μ p k}
    (hw : ∀ i i', C.Compatible μ p k w i i') : w ∈ C.sobolevSections μ p k := by
  obtain ⟨s, hs⟩ := C.exists_glue fun i ↦ C.chartValueL μ p k i w
  refine ⟨s, fun i' ↦ ?_⟩
  have hall : ∀ᵐ y ∂μ.restrict (C.image i'), ∀ i, y ∈ C.overlap i i' →
      C.chartValueL μ p k i' w y =
        C.coordChange i i' y (C.chartValueL μ p k i w (C.transition i i' y)) := by
    rw [ae_all_iff]
    intro i
    exact ae_restrict_of_ae ((ae_restrict_iff' (C.isOpen_overlap i i').measurableSet).1 (hw i i'))
  filter_upwards [hall, ae_restrict_mem (C.image i').isOpen.measurableSet] with y hy hyU
  obtain ⟨i, hov, hs⟩ := hs i' y hyU
  rw [hy i hov, hs]

/-- A tuple consists of the chartwise Sobolev components of a section exactly when its chart data
satisfy the cocycle relation on every overlap. -/
theorem mem_sobolevSections_iff_forall_compatible (hC : C.AETransition μ)
    {w : C.SobolevData μ p k} : w ∈ C.sobolevSections μ p k ↔ ∀ i i', C.Compatible μ p k w i i' :=
  ⟨compatible_of_mem hC, mem_sobolevSections_of_forall_compatible⟩

/-- Each cocycle relation is a closed condition on tuples of Sobolev functions: convergence in
`Lᵖ` gives almost everywhere convergence along a subsequence. -/
theorem isClosed_setOf_compatible (hC : C.AETransition μ) (i i' : Fin C.n) :
    IsClosed {w : C.SobolevData μ p k | C.Compatible μ p k w i i'} := by
  refine IsSeqClosed.isClosed fun {w w₀} hw hlim ↦ ?_
  have hc (j : Fin C.n) : Tendsto (fun m ↦ C.chartValueL μ p k j (w m)) atTop
      (𝓝 (C.chartValueL μ p k j w₀)) :=
    ((C.chartValueL μ p k j).continuous.tendsto w₀).comp hlim
  -- Almost everywhere convergence of the chart-`i'` data along a subsequence, then of the
  -- chart-`i` data along a further subsequence.
  obtain ⟨ns, hns, hae'⟩ := (tendstoInMeasure_of_tendsto_Lp (hc i')).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hc i).comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hrel : ∀ᵐ y ∂μ.restrict (C.overlap i i'), ∀ m, C.chartValueL μ p k i' (w m) y =
      C.coordChange i i' y (C.chartValueL μ p k i (w m) (C.transition i i' y)) :=
    ae_all_iff.2 fun m ↦ by simpa only [mem_ofPred_eq, compatible_iff] using hw m
  simp only [mem_ofPred_eq, compatible_iff]
  filter_upwards [hrel, ae_restrict_of_ae_restrict_of_subset (C.overlap_subset_image i i') hae',
    C.aeTransition_iff.1 hC (i' := i') hae] with y hy h' h
  refine tendsto_nhds_unique (h'.comp hms.tendsto_atTop) ?_
  refine (((C.coordChange i i' y).continuous.tendsto _).comp h).congr fun m ↦ ?_
  exact (hy (ns (ms m))).symm

/-- The chartwise Sobolev components of sections form a closed subspace of the product of scalar
Sobolev spaces. -/
theorem isClosed_sobolevSections (hC : C.AETransition μ) :
    IsClosed (C.sobolevSections μ p k : Set (C.SobolevData μ p k)) := by
  have : (C.sobolevSections μ p k : Set (C.SobolevData μ p k)) =
      ⋂ i, ⋂ i', {w | C.Compatible μ p k w i i'} := by
    ext w
    simp only [SetLike.mem_coe, mem_sobolevSections_iff_forall_compatible hC, mem_iInter,
      mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun i' ↦ isClosed_setOf_compatible hC i i'

/-- **Completeness.** The chartwise Sobolev components of sections form a Banach space. -/
theorem completeSpace_sobolevSections (hC : C.AETransition μ) :
    CompleteSpace (C.sobolevSections μ p k) :=
  (isClosed_sobolevSections hC).completeSpace_coe

variable (C μ p k)

/-- An element of the Sobolev sections consists of the chartwise components of a section. -/
theorem exists_section (w : C.sobolevSections μ p k) :
    ∃ s : S, ∀ i, C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s :=
  w.property

/-- Two elements of the Sobolev sections are equal when their components have equal values. -/
theorem sobolevSections_ext {w w' : C.sobolevSections μ p k}
    (h : ∀ i j, Wkp.value k ((w : C.SobolevData μ p k) i j) =
      Wkp.value k ((w' : C.SobolevData μ p k) i j)) : w = w' :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ Wkp.ext k (h i j)

variable {C μ p k} in
/-- **Uniqueness.** Two elements of the Sobolev sections whose chart data are the readings of the
same section are equal. -/
theorem eq_of_ae_eq_coord {w w' : C.sobolevSections μ p k} {s : S}
    (hw : ∀ i, C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s)
    (hw' : ∀ i, C.chartValueL μ p k i w' =ᵐ[μ.restrict (C.image i)] C.coord i s) :
    w = w' :=
  C.sobolevSections_ext μ p k fun i j ↦ Lp.ext <|
    (value_ae_eq_repr_coord (hw i) j).trans (value_ae_eq_repr_coord (hw' i) j).symm

variable {C μ p k} in
/-- Two elements of the Sobolev sections with almost everywhere equal chart data are equal. -/
theorem eq_of_chartValueL_ae_eq {w w' : C.sobolevSections μ p k}
    (h : ∀ i, C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.chartValueL μ p k i w') :
    w = w' := by
  obtain ⟨s, hs⟩ := C.exists_section μ p k w'
  exact eq_of_ae_eq_coord (fun i ↦ (h i).trans (hs i)) hs

variable {C μ p k} {q : ℝ≥0∞} [Fact (1 ≤ q)] {k' : ℕ} in
/-- **Maps into Sobolev sections from their components.** If continuous linear maps `Φ i m` from
the Sobolev sections of order `k` and exponent `p` to `W^{k',q}(C.image i)` have, almost everywhere,
the values of the components `w i m`, then there is a continuous linear map into the Sobolev
sections of order `k'` and exponent `q` whose chart data are those of `w`: it keeps the underlying
section. -/
theorem exists_continuousLinearMap_chartValueL_ae_eq
    (Φ : ∀ (i : Fin C.n) (_ : Fin (finrank ℝ F)),
      C.sobolevSections μ p k →L[ℝ] Wkp μ (C.image i) q k')
    (hΦ : ∀ i m w, Wkp.value k' (Φ i m w) =ᵐ[μ.restrict (C.image i)]
      Wkp.value k ((w : C.SobolevData μ p k) i m)) :
    ∃ T : C.sobolevSections μ p k →L[ℝ] C.sobolevSections μ q k',
      ∀ w i, C.chartValueL μ q k' i (T w) =ᵐ[μ.restrict (C.image i)] C.chartValueL μ p k i w := by
  -- The chart data of the assembled tuple are those of `w`, component by component.
  have hchart (w : C.sobolevSections μ p k) (i : Fin C.n) :
      C.chartValueL μ q k' i (fun i m ↦ Φ i m w) =ᵐ[μ.restrict (C.image i)]
        C.chartValueL μ p k i w :=
    chartValueL_ae_congr (hΦ i · w)
  refine ⟨(ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi (Φ i)).codRestrict
    (C.sobolevSections μ q k') fun w ↦ ?_, fun w i ↦ hchart w i⟩
  obtain ⟨s, hs⟩ := C.exists_section μ p k w
  exact (C.mem_sobolevSections_iff μ q k').2 ⟨s, fun i ↦ (hchart w i).trans (hs i)⟩

/-- The norm of an element of the Sobolev sections, the maximum of its component norms, is at most
any sum of bounds for the component norms. -/
theorem norm_le_sum_of_norm_le {w : C.sobolevSections μ p k}
    {b : Fin C.n → Fin (finrank ℝ F) → ℝ} (h : ∀ i j, ‖(w : C.SobolevData μ p k) i j‖ ≤ b i j) :
    ‖w‖ ≤ ∑ i, ∑ j, b i j := by
  have hb (i : Fin C.n) (j : Fin (finrank ℝ F)) : 0 ≤ b i j := (norm_nonneg _).trans (h i j)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hb i j)).2 fun i ↦ ?_
  refine ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ hb i j)).2 fun j ↦
    (h i j).trans (Finset.single_le_sum (fun j _ ↦ hb i j) (Finset.mem_univ j))).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, b i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hb i j) (Finset.mem_univ i))

variable {C μ p k} in
/-- Every chartwise component of an element of the Sobolev sections has norm at most the norm of the
element, the maximum of the component norms. -/
theorem norm_component_le (w : C.sobolevSections μ p k) (i : Fin C.n) (j : Fin (finrank ℝ F)) :
    ‖(w : C.SobolevData μ p k) i j‖ ≤ ‖w‖ :=
  (norm_le_pi_norm _ j).trans (norm_le_pi_norm (w : C.SobolevData μ p k) i)

/-- The continuous inclusion of the Sobolev sections of order `k + 1` into those of order `k`,
forgetting the highest derivative of every component. -/
def lowerOrderL : C.sobolevSections μ p (k + 1) →L[ℝ] C.sobolevSections μ p k :=
  ((SobolevData.mapL fun _ ↦ Wkp.lowerOrderL k).comp
    (C.sobolevSections μ p (k + 1)).subtypeL).codRestrict (C.sobolevSections μ p k) fun w ↦ by
      obtain ⟨s, hs⟩ := w.property
      refine ⟨s, fun i ↦ ?_⟩
      convert hs i using 2
      rw [← C.chartValueL_lowerOrderL μ p k i w]
      rfl

@[simp]
theorem lowerOrderL_apply (w : C.sobolevSections μ p (k + 1)) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    (C.lowerOrderL μ p k w : C.SobolevData μ p k) i j =
      Wkp.lowerOrder k ((w : C.SobolevData μ p (k + 1)) i j) := by
  rw [← Wkp.lowerOrderL_apply]
  rfl

/-- The tuple underlying the Sobolev section with its highest derivative forgotten is obtained by
forgetting the highest derivative of every component of the tuple. -/
theorem coe_lowerOrderL (w : C.sobolevSections μ p (k + 1)) :
    (C.lowerOrderL μ p k w : C.SobolevData μ p k) =
      SobolevData.mapL (fun _ ↦ Wkp.lowerOrderL k) (w : C.SobolevData μ p (k + 1)) := by
  funext i j
  rw [lowerOrderL_apply, SobolevData.mapL_apply, Wkp.lowerOrderL_apply]

/-- Forgetting the highest derivative does not change the chart data. -/
@[simp]
theorem chartValueL_coe_lowerOrderL (w : C.sobolevSections μ p (k + 1)) (i : Fin C.n) :
    C.chartValueL μ p k i (C.lowerOrderL μ p k w) = C.chartValueL μ p (k + 1) i w := by
  rw [← C.chartValueL_lowerOrderL μ p k i w]
  refine congrArg (C.chartValueL μ p k i) (funext fun i' ↦ funext fun j ↦ ?_)
  rw [lowerOrderL_apply, Wkp.lowerOrderL_apply]

/-- The chart data of the Sobolev sections: in every chart, the `F`-valued `Lᵖ` function on the
chart image that reads the section there. This forgets all weak derivatives; its norm, the maximum
over the charts of the `Lᵖ` norms of the chart data, is the `Lᵖ` norm of the section measured in
the charts. -/
def chartValuesL : C.sobolevSections μ p k →L[ℝ] ∀ i, Lp F p (μ.restrict (C.image i)) :=
  ContinuousLinearMap.pi fun i ↦ (C.chartValueL μ p k i).comp (C.sobolevSections μ p k).subtypeL

@[simp]
theorem chartValuesL_apply (w : C.sobolevSections μ p k) (i : Fin C.n) :
    C.chartValuesL μ p k w i = C.chartValueL μ p k i w :=
  (rfl)

/-- The chart-`i` components of the Sobolev sections: the `W^{k,p}` functions `w i j` on the image
of chart `i`, one for each vector `j` of the basis `Module.finBasis ℝ F`. -/
def componentsL (i : Fin C.n) :
    C.sobolevSections μ p k →L[ℝ] (Fin (finrank ℝ F) → Wkp μ (C.image i) p k) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun i : Fin C.n ↦ ∀ _ : Fin (finrank ℝ F), Wkp μ (C.image i) p k) i).comp
    (C.sobolevSections μ p k).subtypeL

@[simp]
theorem componentsL_apply (i : Fin C.n) (w : C.sobolevSections μ p k) :
    C.componentsL μ p k i w = (w : C.SobolevData μ p k) i :=
  (rfl)

/-- The scalar reading of the Sobolev sections in chart `i` through a model-fibre functional
`ℓ : F →L[ℝ] ℝ`: the combination `∑ j, ℓ (finBasis ℝ F j) • w i j` of the chart-`i` components.
Its values are `ℓ` applied to the chart data (`TauCeti.SectionChartData.value_chartFunctionalL_ae`).
-/
def chartFunctionalL (i : Fin C.n) (ℓ : F →L[ℝ] ℝ) :
    C.sobolevSections μ p k →L[ℝ] Wkp μ (C.image i) p k :=
  ∑ j, ℓ (finBasis ℝ F j) • (ContinuousLinearMap.proj j).comp (C.componentsL μ p k i)

@[simp]
theorem chartFunctionalL_apply (i : Fin C.n) (ℓ : F →L[ℝ] ℝ) (w : C.sobolevSections μ p k) :
    C.chartFunctionalL μ p k i ℓ w = ∑ j, ℓ (finBasis ℝ F j) • (w : C.SobolevData μ p k) i j := by
  simp [chartFunctionalL]

/-- Almost everywhere on the image of chart `i`, the scalar reading through `ℓ` is `ℓ` applied to
the chart data. -/
theorem value_chartFunctionalL_ae (i : Fin C.n) (ℓ : F →L[ℝ] ℝ) (w : C.sobolevSections μ p k) :
    Wkp.value k (C.chartFunctionalL μ p k i ℓ w) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ ℓ (C.chartValueL μ p k i w y) := by
  rw [chartFunctionalL_apply]
  filter_upwards [Wkp.value_finsetSum_ae (mu := μ) k Finset.univ
      (fun j ↦ ℓ (finBasis ℝ F j) • (w : C.SobolevData μ p k) i j),
    C.chartValueL_apply_ae μ p k i w,
    ae_all_iff.2 fun j ↦ Wkp.value_smul_ae (mu := μ) k (ℓ (finBasis ℝ F j))
      ((w : C.SobolevData μ p k) i j)] with y hy hv hsmul
  rw [hy, hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- An element of the Sobolev sections is determined by its chart data. -/
theorem chartValuesL_injective : Function.Injective (C.chartValuesL μ p k) := fun w w' h ↦
  eq_of_chartValueL_ae_eq fun i ↦ by rw [← chartValuesL_apply, ← chartValuesL_apply, h]

variable {C μ p k} in
/-- Two Sobolev sections, possibly of different orders, have the same chart data exactly when their
chart data agree in every chart. -/
theorem chartValuesL_eq_iff {k' : ℕ} {w : C.sobolevSections μ p k}
    {w' : C.sobolevSections μ p k'} :
    C.chartValuesL μ p k w = C.chartValuesL μ p k' w' ↔
      ∀ i, C.chartValueL μ p k i w = C.chartValueL μ p k' i w' := by
  simp only [funext_iff, chartValuesL_apply]

/-- Forgetting the highest derivative does not change the chart data. -/
@[simp]
theorem chartValuesL_lowerOrderL (w : C.sobolevSections μ p (k + 1)) :
    C.chartValuesL μ p k (C.lowerOrderL μ p k w) = C.chartValuesL μ p (k + 1) w :=
  funext fun i ↦ C.chartValueL_coe_lowerOrderL μ p k w i

/-- The continuous inclusion of the Sobolev sections of order `k + d` into those of order `k`,
forgetting the `d` highest derivatives of every component. -/
def lowerOrdersL : (d : ℕ) → C.sobolevSections μ p (k + d) →L[ℝ] C.sobolevSections μ p k
  | 0 => ContinuousLinearMap.id ℝ _
  | d + 1 => (lowerOrdersL d).comp (C.lowerOrderL μ p (k + d))

@[simp]
theorem lowerOrdersL_zero (w : C.sobolevSections μ p k) : C.lowerOrdersL μ p k 0 w = w :=
  (rfl)

theorem lowerOrdersL_succ (d : ℕ) :
    C.lowerOrdersL μ p k (d + 1) = (C.lowerOrdersL μ p k d).comp (C.lowerOrderL μ p (k + d)) :=
  (rfl)

theorem lowerOrdersL_one : C.lowerOrdersL μ p k 1 = C.lowerOrderL μ p k := by rfl

/-- Forgetting the highest derivatives does not change the chart data. -/
@[simp]
theorem chartValuesL_lowerOrdersL (d : ℕ) (w : C.sobolevSections μ p (k + d)) :
    C.chartValuesL μ p k (C.lowerOrdersL μ p k d w) = C.chartValuesL μ p (k + d) w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [lowerOrdersL_succ, ContinuousLinearMap.comp_apply, ih, chartValuesL_lowerOrderL]
    -- The orders `k + d + 1` and `k + (d + 1)` agree by the definition of `Nat.add`.
    rfl

/-- The inclusion of the Sobolev sections of order `k + d` into those of order `k` is injective. -/
theorem lowerOrdersL_injective (d : ℕ) : Function.Injective (C.lowerOrdersL μ p k d) :=
  fun w w' h ↦ C.chartValuesL_injective μ p (k + d) <| by
    simpa using congrArg (C.chartValuesL μ p k) h

/-- Lowering the order preserves the chart reading in each chart. -/
@[simp]
theorem chartValueL_lowerOrdersL (d : ℕ) (w : C.sobolevSections μ p (k + d)) (i : Fin C.n) :
    C.chartValueL μ p k i (C.lowerOrdersL μ p k d w) = C.chartValueL μ p (k + d) i w := by
  simpa only [chartValuesL_apply] using congrFun (C.chartValuesL_lowerOrdersL μ p k d w) i

/-- Lowering the order preserves the scalar `Lᵖ` component values. -/
@[simp]
theorem value_lowerOrdersL (d : ℕ) (w : C.sobolevSections μ p (k + d)) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    Wkp.value k ((C.lowerOrdersL μ p k d w : C.SobolevData μ p k) i j) =
      Wkp.value (k + d) ((w : C.SobolevData μ p (k + d)) i j) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [lowerOrdersL_succ, ContinuousLinearMap.comp_apply, ih, lowerOrderL_apply]
    exact (Wkp.value_succ (k + d) ((w : C.SobolevData μ p (k + (d + 1))) i j)).symm

/-- Chart data are unchanged by equality transport of the Sobolev order. -/
@[simp]
theorem chartValuesL_eqRec {a b : ℕ} (h : a = b) (w : C.sobolevSections μ p a) :
    C.chartValuesL μ p b (h ▸ w) = C.chartValuesL μ p a w := by
  subst b
  rfl

/-- A reading in one chart is unchanged by equality transport of the Sobolev order. -/
@[simp]
theorem chartValueL_eqRec {a b : ℕ} (h : a = b) (w : C.sobolevSections μ p a)
    (i : Fin C.n) :
    C.chartValueL μ p b i (h ▸ w : C.sobolevSections μ p b) =
      C.chartValueL μ p a i w := by
  simpa only [chartValuesL_apply] using congrFun (C.chartValuesL_eqRec μ p h w) i

/-- Scalar component values are unchanged by equality transport of the Sobolev order. -/
@[simp]
theorem value_eqRec {a b : ℕ} (h : a = b) (w : C.sobolevSections μ p a)
    (i : Fin C.n) (j : Fin (finrank ℝ F)) :
    Wkp.value b (((h ▸ w : C.sobolevSections μ p b) : C.SobolevData μ p b) i j) =
      Wkp.value a ((w : C.SobolevData μ p a) i j) := by
  subst b
  rfl

/-- Order inclusions compose, with the source order reassociated by `Nat.add_assoc`. -/
@[simp]
theorem lowerOrdersL_lowerOrdersL (d e : ℕ) (w : C.sobolevSections μ p ((k + d) + e)) :
    C.lowerOrdersL μ p k d (C.lowerOrdersL μ p (k + d) e w) =
      C.lowerOrdersL μ p k (d + e) ((Nat.add_assoc k d e) ▸ w) := by
  apply C.chartValuesL_injective μ p k
  rw [chartValuesL_lowerOrdersL, chartValuesL_lowerOrdersL,
    chartValuesL_lowerOrdersL, chartValuesL_eqRec]

/-- Forgetting the highest derivative does not increase the norm. -/
theorem norm_lowerOrderL_le (w : C.sobolevSections μ p (k + 1)) :
    ‖C.lowerOrderL μ p k w‖ ≤ ‖w‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
  rw [lowerOrderL_apply]
  exact (Wkp.norm_lowerOrder_le k _).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))

/-- The continuous inclusion of the Sobolev sections of order `m` into those of order `0`,
forgetting all derivatives of every component. Unlike `TauCeti.SectionChartData.lowerOrdersL`
with `k = 0`, its source order is `m` itself rather than `0 + m`. -/
def lowerToZeroL : (m : ℕ) → C.sobolevSections μ p m →L[ℝ] C.sobolevSections μ p 0
  | 0 => ContinuousLinearMap.id ℝ _
  | m + 1 => (lowerToZeroL m).comp (C.lowerOrderL μ p m)

@[simp]
theorem lowerToZeroL_zero (w : C.sobolevSections μ p 0) : C.lowerToZeroL μ p 0 w = w :=
  (rfl)

/-- Forgetting all derivatives after forgetting the highest one is forgetting all derivatives. -/
@[simp]
theorem lowerToZeroL_lowerOrderL (w : C.sobolevSections μ p (k + 1)) :
    C.lowerToZeroL μ p k (C.lowerOrderL μ p k w) = C.lowerToZeroL μ p (k + 1) w :=
  (rfl)

/-- Forgetting all derivatives does not change the chart data. -/
@[simp]
theorem chartValuesL_lowerToZeroL (w : C.sobolevSections μ p k) :
    C.chartValuesL μ p 0 (C.lowerToZeroL μ p k w) = C.chartValuesL μ p k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← lowerToZeroL_lowerOrderL, ih, chartValuesL_lowerOrderL]

/-- Forgetting all derivatives is `TauCeti.SectionChartData.lowerOrdersL` from order `0 + k`. -/
theorem lowerOrdersL_eqRec_eq_lowerToZeroL (w : C.sobolevSections μ p k) :
    C.lowerOrdersL μ p 0 k ((zero_add k).symm ▸ w) = C.lowerToZeroL μ p k w := by
  apply C.chartValuesL_injective μ p 0
  rw [chartValuesL_lowerOrdersL, chartValuesL_eqRec, chartValuesL_lowerToZeroL]

/-- Forgetting all derivatives is injective. -/
theorem lowerToZeroL_injective : Function.Injective (C.lowerToZeroL μ p k) := fun w w' h ↦
  C.chartValuesL_injective μ p k <| by
    rw [← chartValuesL_lowerToZeroL, h, chartValuesL_lowerToZeroL]


section Components

variable {T : Type*} [AddCommGroup T] [Module ℝ T] (ι : T →ₗ[ℝ] S)
  (h : ∀ t i j, ∃ w : Wkp μ (C.image i) p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (C.image i)]
    fun y ↦ (finBasis ℝ F).coord j (C.coord i (ι t) y))

/-- **Sections with Sobolev components.** Given a linear map `ι` from a real vector space `T` to the
sections, such that every component of the reading of every `ι t` in every chart is a `W^{k,p}`
function, the linear map sending `t` to the element of the Sobolev sections whose components in
chart `i` are those of `C.coord i (ι t)` in the basis `Module.finBasis ℝ F`. -/
def ofComponents : T →ₗ[ℝ] C.sobolevSections μ p k where
  toFun t := ⟨fun i j ↦ (h t i j).choose,
    ⟨ι t, fun i ↦ C.chartValueL_ae_eq_coord μ p k fun j ↦ (h t i j).choose_spec⟩⟩
  map_add' t t' := C.sobolevSections_ext μ p k fun i j ↦ Lp.ext <| by
    filter_upwards [(h (t + t') i j).choose_spec, (h t i j).choose_spec, (h t' i j).choose_spec,
      Wkp.value_add k (h t i j).choose (h t' i j).choose ▸ Lp.coeFn_add _ _,
      ae_restrict_mem (C.image i).isOpen.measurableSet] with y h₀ h₁ h₂ hadd hy
    simp only [Submodule.coe_add, Pi.add_apply] at hadd ⊢
    rw [h₀, hadd, h₁, h₂, map_add, C.coord_add i _ _ y hy, map_add]
  map_smul' c t := C.sobolevSections_ext μ p k fun i j ↦ Lp.ext <| by
    filter_upwards [(h (c • t) i j).choose_spec, (h t i j).choose_spec,
      Wkp.value_smul k c (h t i j).choose ▸ Lp.coeFn_smul _ _,
      ae_restrict_mem (C.image i).isOpen.measurableSet] with y h₀ h₁ hsmul hy
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply] at hsmul ⊢
    rw [h₀, hsmul, h₁, map_smul, C.coord_smul i c _ y hy, map_smul, smul_eq_mul]

/-- The components in chart `i` of `C.ofComponents μ p k ι h t` are the components of
`C.coord i (ι t)` in the basis `Module.finBasis ℝ F`, almost everywhere on the image of the
chart. -/
theorem value_ofComponents_ae (t : T) (i : Fin C.n) (j : Fin (finrank ℝ F)) :
    (Wkp.value k ((C.ofComponents μ p k ι h t : C.SobolevData μ p k) i j) : E → ℝ)
      =ᵐ[μ.restrict (C.image i)] fun y ↦ (finBasis ℝ F).coord j (C.coord i (ι t) y) :=
  (h t i j).choose_spec

/-- The chart data in chart `i` of `C.ofComponents μ p k ι h t` are the reading `C.coord i (ι t)`,
almost everywhere on the image of the chart. -/
theorem chartValueL_ofComponents_ae (t : T) (i : Fin C.n) :
    C.chartValueL μ p k i (C.ofComponents μ p k ι h t) =ᵐ[μ.restrict (C.image i)]
      C.coord i (ι t) :=
  C.chartValueL_ae_eq_coord μ p k fun j ↦ (h t i j).choose_spec

/-- If `C.ofComponents μ p k ι h t` vanishes, the reading of `ι t` in every chart vanishes almost
everywhere on the image of the chart. -/
theorem coord_ae_eq_zero_of_ofComponents_eq_zero {t : T} (ht : C.ofComponents μ p k ι h t = 0)
    (i : Fin C.n) : C.coord i (ι t) =ᵐ[μ.restrict (C.image i)] 0 := by
  have h0 : C.chartValueL μ p k i (C.ofComponents μ p k ι h t : C.SobolevData μ p k) = 0 := by
    rw [ht, ZeroMemClass.coe_zero, map_zero]
  have hz := Lp.coeFn_zero F p (μ.restrict (C.image i))
  rw [← h0] at hz
  exact (C.chartValueL_ofComponents_ae μ p k ι h t i).symm.trans hz

end Components

end Sobolev

end SectionChartData

end TauCeti
