/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.MeasureTheory.Measure.Glue
public import TauCeti.Geometry.Manifold.Measure.Chart.Basic
public import TauCeti.Geometry.Manifold.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import TauCeti.MeasureTheory.Integral.Bochner.Alternating
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# The measure of a top form

A top-degree form `φ` on a `k`-dimensional manifold `M` determines a measure `|φ|` on `M`
(`TauCeti.RoughForm.measure`): on the source of each preferred chart it is coordinate Lebesgue
measure weighted by the absolute value of the coefficient `φ(∂₁, …, ∂ₖ)` of `φ` in that chart.
The coordinate measure is the Haar measure of the model space normalized by the same basis, which
gives the cube spanned by `∂₁, …, ∂ₖ` measure `1`, and `|φ|` of a subset of the chart source is the
integral of `|φ(∂₁, …, ∂ₖ)|` over its coordinate image. This is the manifold version of
Mathlib's `AlternatingMap.measure`, and it follows the same convention: the dimension is supplied
by a `Fact (finrank ℝ E = k)` instance, and the basis is `Module.finBasisOfFinrankEq`.

Under a change of chart the coefficient is multiplied by the Jacobian determinant of the
transition map, so its absolute value transforms exactly as Lebesgue measure does. Hence the local
measures agree on chart overlaps and, on a Lindelöf manifold, glue to a unique measure on the
Borel `σ`-algebra. No orientation is used, the form may vanish, and manifolds with boundary or
corners are allowed. The same computation shows that a differentiable homeomorphism `Φ : M → N`
carries `|Φ^* ψ|` to `|ψ|` (`Homeomorph.measurePreserving_measure_mpullback`), also when `M` and `N`
are modelled on different spaces of the same dimension; in particular a diffeomorphism preserving
`ψ` preserves `|ψ|`. More generally, a differentiable measurable embedding `f : M → N`, such as the
inclusion of an open subset, carries `|f^* ψ|` to the restriction of `|ψ|` to its range
(`MeasurableEmbedding.map_measure_mpullback`).

For a continuous form the measure is locally finite, and if moreover the form vanishes nowhere,
every nonempty open set has positive measure. Applied to the symplectic volume form `ωⁿ / n!`,
this construction gives the Liouville measure of a symplectic manifold.

## Main definitions

* `TauCeti.RoughForm.measure φ`: the measure `|φ|` of a top form.

## Main results

* `TauCeti.RoughForm.measure_apply_of_subset`: the measure of a subset of a chart source, in
  coordinates.
* `TauCeti.RoughForm.eq_measure_iff`: these values characterize `|φ|`.
* `TauCeti.RoughForm.measure_smul`, `TauCeti.RoughForm.measure_neg`,
  `TauCeti.RoughForm.measure_zero`: `|c • φ| = |c| • |φ|`.
* `TauCeti.RoughForm.isLocallyFiniteMeasure_measure`: the measure of a continuous form is locally
  finite.
* `TauCeti.RoughForm.aemeasurable_ofReal_abs_inChartAt`: the coordinate density of a continuous
  form is a.e.-measurable on chart images, for any measure on the model space.
* `TauCeti.RoughForm.setIntegral_measure_of_subset`: integration against the measure of a
  continuous form over a subset of a chart source, in coordinates.
* `TauCeti.RoughForm.isOpenPosMeasure_measure`: the measure of a continuous nowhere-vanishing form
  is positive on nonempty open sets.
* `TauCeti.RoughForm.nullSingletonClass_measure`: in positive dimension points are null.
* `TauCeti.RoughForm.measure_eq_zero_of_isNullSet`: chartwise null sets are null for `|φ|`.
* `TauCeti.RoughForm.measure_eq_withDensity_addHaar`: on the model space `E`, `|φ|` is the Haar
  measure of a basis `b` with density `|φ(b)|`.
* `TauCeti.RoughForm.measure_smul_continuousDet`: on `E`, the top form `f • det_b` has measure the
  Haar measure of `b` with density `|f|`.
* `Homeomorph.measurePreserving_measure_mpullback`: a differentiable homeomorphism `Φ` carries
  `|Φ^* ψ|` to `|ψ|`.
* `MeasurableEmbedding.map_measure_mpullback`, `MeasurableEmbedding.measure_mpullback`: a
  differentiable measurable embedding `f` carries `|f^* ψ|` to the restriction of `|ψ|` to its
  range, so `|f^* ψ|` is the pullback of `|ψ|` along `f`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and their integrals).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped ENNReal Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] {k : ℕ} [hk : Fact (finrank ℝ E = k)]

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

omit [FiniteDimensional ℝ E] in
/-- Transporting a basis along the identity equivalence does not change it. -/
private theorem map_basis_refl {ι : Type*} (b : Module.Basis ι ℝ E) :
    b.map (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv = b :=
  Module.Basis.eq_of_apply_eq fun _ ↦ rfl

omit [FiniteDimensional ℝ E] in
/-- The image of a measure under the identity equivalence is the measure itself. -/
private theorem map_measure_refl [MeasurableSpace E] (μ : Measure E) :
    μ.map (ContinuousLinearEquiv.refl ℝ E) = μ := by
  rw [ContinuousLinearEquiv.coe_refl', Measure.map_id]

namespace TauCeti

namespace RoughForm

/-! ### The measure in one chart -/

/-- The measure supplied by the preferred chart at `α`: coordinate Lebesgue measure weighted by
the absolute coefficient of `φ`, carried to the chart source. -/
private def chartMeasure (φ : RoughForm I M ℝ k) (α : M) : Measure M :=
  (((finBasisOfFinrankEq ℝ E hk.out).addHaar.withDensity fun y ↦
      ENNReal.ofReal |φ.inChartAt α y (finBasisOfFinrankEq ℝ E hk.out)|).comap
    ((extChartAt I α).source.domRestrict (extChartAt I α))).map Subtype.val

omit [IsManifold I 1 M] in
private theorem chartMeasure_apply (φ : RoughForm I M ℝ k) (α : M) {s : Set M}
    (hs : MeasurableSet s) :
    chartMeasure φ α s =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal |φ.inChartAt α y (finBasisOfFinrankEq ℝ E hk.out)|
          ∂(finBasisOfFinrankEq ℝ E hk.out).addHaar := by
  rw [chartMeasure, Measure.map_apply measurable_subtypeVal hs,
    (measurableEmbedding_extChartAt_restrict α).comap_apply, image_domRestrict,
    withDensity_apply _ ((hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α
      inter_subset_right)]

omit [IsManifold I 1 M] in
private theorem chartMeasure_restrict_source (φ : RoughForm I M ℝ k) (α : M) :
    (chartMeasure φ α).restrict (extChartAt I α).source = chartMeasure φ α := by
  ext s hs
  rw [Measure.restrict_apply hs,
    chartMeasure_apply φ α (hs.inter (isOpen_extChartAt_source α).measurableSet),
    chartMeasure_apply φ α hs, inter_assoc, inter_self]

/-- The chart measures agree on chart overlaps: this is the change of variables along the chart
transition, applied to the identity map. -/
private theorem chartMeasure_restrict_overlap (φ : RoughForm I M ℝ k) (α β : M) :
    (chartMeasure φ α).restrict ((extChartAt I α).source ∩ (extChartAt I β).source) =
      (chartMeasure φ β).restrict ((extChartAt I α).source ∩ (extChartAt I β).source) := by
  set U := (extChartAt I α).source ∩ (extChartAt I β).source
  have hU : MeasurableSet U :=
    (isOpen_extChartAt_source α).measurableSet.inter (isOpen_extChartAt_source β).measurableSet
  ext s hs
  have hcov := φ.setLIntegral_ofReal_abs_inChartAt_mpullback (finBasisOfFinrankEq ℝ E hk.out)
    (ContinuousLinearEquiv.refl ℝ E) (injOn_id _) (fun x _ ↦ mdifferentiableAt_id)
    (hs.inter hU).isChartMeasurable (inter_subset_right : s ∩ U ⊆ U)
    (finBasisOfFinrankEq ℝ E hk.out).addHaar
  rw [mpullback_id, image_id, map_basis_refl, map_measure_refl] at hcov
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, chartMeasure_apply φ α (hs.inter hU),
    chartMeasure_apply φ β (hs.inter hU),
    inter_eq_left.2 (inter_subset_right.trans inter_subset_left),
    inter_eq_left.2 (inter_subset_right.trans inter_subset_right), hcov]

variable [LindelofSpace M]

/-- The chart measures glue to a unique measure on the manifold. -/
private theorem existsUnique_restrict_eq_chartMeasure (φ : RoughForm I M ℝ k) :
    ∃! ν : Measure M, ∀ α : M, ν.restrict (extChartAt I α).source = chartMeasure φ α := by
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (extChartAt I x).source) fun x ↦ extChartAt_source_mem_nhds x
  simpa only [chartMeasure_restrict_source] using
    existsUnique_restrict_eq (μ := chartMeasure φ)
      (fun α : M ↦ (isOpen_extChartAt_source α).measurableSet) ht hcover
      fun α _ β ↦ chartMeasure_restrict_overlap φ α β

/-! ### The measure of a top form -/

/-- The **measure `|φ|` of a top form** `φ` on a manifold modelled on a space of dimension `k`:
the unique measure which, on the source of each preferred chart, is coordinate Lebesgue measure
weighted by the absolute value of the coefficient `φ(∂₁, …, ∂ₖ)`. Here `∂₁, …, ∂ₖ` is the basis
`Module.finBasisOfFinrankEq` of the model space, and Lebesgue measure is normalized by it. The
measure does not depend on an orientation. It is characterized by
`TauCeti.RoughForm.eq_measure_iff`. -/
def measure (φ : RoughForm I M ℝ k) : Measure M :=
  (existsUnique_restrict_eq_chartMeasure φ).exists.choose

private theorem measure_restrict_source (φ : RoughForm I M ℝ k) (α : M) :
    φ.measure.restrict (extChartAt I α).source = chartMeasure φ α :=
  (existsUnique_restrict_eq_chartMeasure φ).exists.choose_spec α

/-- **The measure of a top form in coordinates.** The measure `|φ|` of a measurable subset `s` of
a chart source is the integral, over the coordinate image of `s`, of the absolute value of the
coefficient of `φ` in that chart. -/
theorem measure_apply_of_subset (φ : RoughForm I M ℝ k) {α : M} {s : Set M}
    (hs : MeasurableSet s) (hsub : s ⊆ (extChartAt I α).source) :
    φ.measure s =
      ∫⁻ y in (extChartAt I α) '' s,
        ENNReal.ofReal |φ.inChartAt α y (finBasisOfFinrankEq ℝ E hk.out)|
          ∂(finBasisOfFinrankEq ℝ E hk.out).addHaar := by
  rw [← Measure.restrict_eq_self φ.measure hsub, measure_restrict_source,
    chartMeasure_apply φ α hs, inter_eq_left.2 hsub]

/-- The measure `|φ|` is the only measure given in every chart by the coordinate formula of
`TauCeti.RoughForm.measure_apply_of_subset`. -/
theorem eq_measure_iff {φ : RoughForm I M ℝ k} {ν : Measure M} :
    ν = φ.measure ↔ ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (extChartAt I α).source →
      ν s = ∫⁻ y in (extChartAt I α) '' s,
        ENNReal.ofReal |φ.inChartAt α y (finBasisOfFinrankEq ℝ E hk.out)|
          ∂(finBasisOfFinrankEq ℝ E hk.out).addHaar := by
  refine ⟨fun h α s hs hsub ↦ h ▸ φ.measure_apply_of_subset hs hsub, fun h ↦ ?_⟩
  refine (existsUnique_restrict_eq_chartMeasure φ).unique (fun α ↦ ?_) (measure_restrict_source φ)
  ext s hs
  rw [Measure.restrict_apply hs, chartMeasure_apply φ α hs,
    h α _ (hs.inter (isOpen_extChartAt_source α).measurableSet) inter_subset_right]

/-- Scaling a top form by `c` scales its measure by `|c|`. -/
@[simp]
theorem measure_smul (c : ℝ) (φ : RoughForm I M ℝ k) :
    (c • φ).measure = ENNReal.ofReal |c| • φ.measure := by
  refine (eq_measure_iff.2 fun α s hs hsub ↦ ?_).symm
  rw [smul_apply, φ.measure_apply_of_subset hs hsub, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hs.image_extChartAt α hsub) fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul, inChartAt_apply, inChartAt_apply,
    Pi.smul_apply, _root_.smul_apply, smul_eq_mul]

/-- A top form and its negative have the same measure. -/
@[simp]
theorem measure_neg (φ : RoughForm I M ℝ k) : (-φ).measure = φ.measure := by
  rw [← neg_one_smul ℝ φ, measure_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]

/-- The zero form has zero measure. -/
@[simp]
theorem measure_zero : (0 : RoughForm I M ℝ k).measure = 0 := by
  rw [← zero_smul ℝ (0 : RoughForm I M ℝ k), measure_smul, abs_zero, ENNReal.ofReal_zero,
    zero_smul]

/-! ### Local finiteness and positivity -/

/-- **The measure of a continuous top form is locally finite.** Near each point the coordinate
coefficient is bounded, so a small neighbourhood has finite measure. In particular the measure of
a continuous top form on a compact manifold is finite. -/
theorem isLocallyFiniteMeasure_measure {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) :
    IsLocallyFiniteMeasure φ.measure := by
  refine ⟨fun x ↦ ?_⟩
  set b := finBasisOfFinrankEq ℝ E hk.out
  have hg : ContinuousOn (fun y ↦ |φ.inChartAt x y b|) (extChartAt I x).target :=
    continuous_abs.comp_continuousOn
      ((continuous_eval_const (b : Fin k → E)).comp_continuousOn
        (hφ.continuousOn_inChartAt x))
  -- Near each point the coordinate density is bounded, so its integral is finite.
  obtain ⟨U, hUo, hxU, hUsub, hU⟩ :=
    exists_isOpen_setLIntegral_image_extChartAt_lt_top hg b.addHaar
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  rwa [φ.measure_apply_of_subset hUo.measurableSet hUsub]

omit [FiniteDimensional ℝ E] hk [LindelofSpace M] in
/-- The coordinate density `|φ(v)|` of a continuous top form in the chart at `α` is
a.e.-measurable, for any measure on `E`, on the coordinate image of a measurable subset of the
chart source. -/
theorem aemeasurable_ofReal_abs_inChartAt [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) (v : Fin k → E) {α : M} {s : Set M}
    (hs : MeasurableSet s) (hsα : s ⊆ (extChartAt I α).source) {μ : Measure E} :
    AEMeasurable (fun y ↦ ENNReal.ofReal |φ.inChartAt α y v|) (μ.restrict (extChartAt I α '' s)) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (continuous_abs.comp_continuousOn
    ((continuous_eval_const v).comp_continuousOn
      ((hφ.continuousOn_inChartAt α).mono
        ((image_mono hsα).trans (extChartAt I α).image_source_eq_target.subset))))).aemeasurable
    (hs.image_extChartAt α hsα)

/-- **Integration in coordinates** against the measure of a continuous top form: over a measurable
subset `s` of a chart source, the integral of `g` against `|φ|` is the coordinate integral, over
the image of `s`, of `g` read in the chart weighted by the absolute coefficient of `φ`. No
measurability or integrability of `g` is needed. -/
theorem setIntegral_measure_of_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) {α : M} {s : Set M}
    (hs : MeasurableSet s) (hsub : s ⊆ (extChartAt I α).source) (g : M → F) :
    ∫ x in s, g x ∂φ.measure =
      ∫ y in (extChartAt I α) '' s,
        |φ.inChartAt α y (finBasisOfFinrankEq ℝ E hk.out)| • g ((extChartAt I α).symm y)
          ∂(finBasisOfFinrankEq ℝ E hk.out).addHaar := by
  have hρ := aemeasurable_ofReal_abs_inChartAt hφ (finBasisOfFinrankEq ℝ E hk.out) hs hsub
    (μ := (finBasisOfFinrankEq ℝ E hk.out).addHaar)
  rw [← inter_eq_left.2 hsub] at hρ
  rw [← Measure.restrict_restrict_of_subset hsub, measure_restrict_source, chartMeasure,
    setIntegral_map_comap_withDensity_extChartAt α _ hs hρ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), inter_eq_left.2 hsub]
  exact setIntegral_congr_fun (hs.image_extChartAt α hsub) fun y _ ↦ by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **The measure of a continuous nowhere-vanishing top form is positive on nonempty open sets.**
In a chart the coefficient of such a form vanishes nowhere, and a nonempty open subset of a chart
source has a coordinate image of positive Lebesgue measure, even at boundary or corner points. -/
theorem isOpenPosMeasure_measure {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (h0 : ∀ x, φ x ≠ 0) : φ.measure.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  set b := finBasisOfFinrankEq ℝ E hk.out
  set e := extChartAt I x
  set V := U ∩ e.source
  have hV : IsOpen V := hU.inter (isOpen_extChartAt_source x)
  have hVsub : V ⊆ e.source := inter_subset_right
  have hA : MeasurableSet (e '' V) := hV.measurableSet.image_extChartAt x hVsub
  refine ((?_ : 0 < φ.measure V).trans_le (measure_mono inter_subset_left)).ne'
  rw [φ.measure_apply_of_subset hV.measurableSet hVsub]
  -- The coordinate image of `V` has positive Lebesgue measure.
  have hApos : 0 < b.addHaar (e '' V) := measure_image_extChartAt_inter_source_pos hU
    ⟨x, hx, mem_extChartAt_source x⟩ _
  -- The coordinate density is measurable and vanishes nowhere on that image.
  have hd := aemeasurable_ofReal_abs_inChartAt hφ b hV.measurableSet hVsub (μ := b.addHaar)
  have hpos : ∀ y ∈ e '' V, ENNReal.ofReal |φ.inChartAt x y b| ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : φ.inChartAt x (e z) ≠ 0 := by
      have h0' : (0 : RoughForm I M ℝ k).inChartAt x (e z) = 0 := by
        ext v
        simp only [inChartAt_apply, Pi.zero_apply, FunLike.coe_zero]
      rw [← h0', Ne, inChartAt_chart_eq_iff (hVsub hz)]
      exact h0 z
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact ((φ.inChartAt x (e z)).map_basis_ne_zero_iff b).2 hz0
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' hd]
  intro h
  have hnull : ∀ᵐ y ∂b.addHaar, y ∉ e '' V :=
    ((ae_restrict_iff' hA).1 h).mono fun y hy hyA ↦ hpos y hyA (hy hyA)
  exact hApos.ne' (measure_eq_zero_iff_ae_notMem.2 hnull)

/-- **In positive dimension points are null for the measure of a top form.** A point of a chart
source has a single point as coordinate image, which is null for Lebesgue measure. -/
instance nullSingletonClass_measure [Nontrivial E] (φ : RoughForm I M ℝ k) :
    NullSingletonClass φ.measure where
  measure_singleton x := by
    have hsub : {x} ⊆ (extChartAt I x).source := singleton_subset_iff.2 (mem_extChartAt_source x)
    -- A point is measurable, even without separation axioms: its chart image is.
    have hx : MeasurableSet {x} :=
      (measurableSet_image_extChartAt_iff x hsub).1 (image_singleton ▸ measurableSet_singleton _)
    rw [φ.measure_apply_of_subset hx hsub, image_singleton]
    exact setLIntegral_measure_zero _ _ (measure_singleton _)

/-- **Chartwise null sets are null for the measure of a top form.** A set whose images in the
charts are null for Lebesgue measure (`TauCeti.IsNullSet`) has measure zero for `|φ|`, for every
top form `φ`, since in each chart `|φ|` has a density with respect to Lebesgue measure. The set
need not be measurable. -/
theorem measure_eq_zero_of_isNullSet [mE : MeasurableSpace E] [hE : BorelSpace E]
    (φ : RoughForm I M ℝ k) {s : Set M} (hs : IsNullSet I s) : φ.measure s = 0 := by
  obtain rfl : mE = borel E := hE.measurable_eq
  set b := finBasisOfFinrankEq ℝ E hk.out
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (extChartAt I x).source) fun x ↦ extChartAt_source_mem_nhds x
  -- Countably many chart sources cover `M`, so it suffices to treat `s` in one chart source.
  have hs_sub : s ⊆ ⋃ α ∈ t, s ∩ (extChartAt I α).source := fun x hx ↦ by
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x)
    exact mem_iUnion₂.2 ⟨α, hα, hx, hxα⟩
  refine measure_mono_null hs_sub ((measure_biUnion_null_iff ht).2 fun α _ ↦ ?_)
  -- Enlarge `s ∩ e.source` to the measurable set `e.symm '' Z`, where `Z` is a measurable
  -- Lebesgue-null hull of the chart image of `s ∩ e.source`.
  set e := extChartAt I α
  set Z := toMeasurable b.addHaar (e '' (s ∩ e.source)) ∩ e.target
  have hZ : Z ⊆ e.target := inter_subset_right
  have hu_sub : e.symm '' Z ⊆ e.source := by
    rw [e.symm_image_eq_source_inter_preimage hZ]
    exact inter_subset_left
  have himage : e '' (e.symm '' Z) = Z := e.image_symm_image_of_subset_target hZ
  have hu : MeasurableSet (e.symm '' Z) := by
    rw [← measurableSet_image_extChartAt_iff α hu_sub, himage]
    exact (measurableSet_toMeasurable _ _).inter (measurableSet_extChartAt_target α)
  have hsu : s ∩ e.source ⊆ e.symm '' Z := fun x hx ↦
    ⟨e x, ⟨subset_toMeasurable _ _ ⟨x, hx, rfl⟩, e.map_source hx.2⟩, e.left_inv hx.2⟩
  refine measure_mono_null hsu ?_
  rw [φ.measure_apply_of_subset hu hu_sub, himage]
  refine setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left ?_)
  rw [measure_toMeasurable]
  exact hs.chartwise α _

/-! ### Top forms on the model space -/

section ModelSpace

/-- **The measure of a top form on the model space.** On `E`, regarded as a manifold in the
identity chart, `|φ|` is the Haar measure normalized by any basis `b` of `E`, weighted by the
absolute value `|φ_x(b)|` of the coefficient of `φ` in that basis. -/
theorem measure_eq_withDensity_addHaar [mE : MeasurableSpace E]
    [hE : BorelSpace E] (φ : RoughForm 𝓘(ℝ, E) E ℝ k) (b : Basis (Fin k) ℝ E) :
    φ.measure = b.addHaar.withDensity fun x ↦ ENNReal.ofReal |φ x b| := by
  obtain rfl : mE = borel E := hE.measurable_eq
  set b₀ := finBasisOfFinrankEq ℝ E hk.out
  refine (eq_measure_iff.2 fun α s hs _ ↦ ?_).symm
  -- In the identity chart, the coefficients of `φ` are those of `φ` itself.
  have hchart (y : E) : φ.inChartAt α y b₀ = φ y b₀ := by
    -- `simp` cannot rewrite the chart under the dependently typed `mfderiv`, so `rw` does it.
    rw [inChartAt_apply, extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
      mfderivWithin_univ, mfderiv_id]
    -- `id y` is `y` and the identity map fixes each `b₀ i`, both by definition; `simp` cannot use
    -- `ContinuousLinearMap.id_apply` on the tangent space `TangentSpace 𝓘(ℝ, E) y` here.
    rfl
  -- The density `|φ_y(b)|` against the Haar measure of `b` may be computed in `b₀` instead.
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, image_id]
  refine congr($(b₀.addHaar_withDensity_ofReal_abs_apply_eq b fun y ↦ φ y) s).trans ?_
  rw [withDensity_apply _ hs]
  exact setLIntegral_congr_fun hs fun y _ ↦ congrArg (fun t ↦ ENNReal.ofReal |t|) (hchart y).symm

/-- **The measure of a constant top form on the model space.** If a top form `φ` on `E` takes the
same value `c` on a basis `b` at every point, then `|φ|` is `|c|` times the Haar measure
normalized by `b`. -/
theorem measure_eq_smul_addHaar [MeasurableSpace E] [BorelSpace E]
    {φ : RoughForm 𝓘(ℝ, E) E ℝ k} (b : Basis (Fin k) ℝ E) {c : ℝ} (h : ∀ x, φ x b = c) :
    φ.measure = ENNReal.ofReal |c| • b.addHaar := by
  simp_rw [measure_eq_withDensity_addHaar φ b, h, withDensity_const]

omit [FiniteDimensional ℝ E] hk in
/-- A density `f` times the determinant of a basis `b` of `E`, read as a top form on the model
space, takes the value `f x` on `b` at `x`. -/
theorem smul_continuousDet_apply_self (b : Basis (Fin k) ℝ E) (f : E → ℝ) (x : E) :
    (fun y ↦ f y • b.continuousDet : RoughForm 𝓘(ℝ, E) E ℝ k) x b = f x := by
  -- The value at `x` is a form on the tangent space at `x`, which is `E` itself; `change` reads
  -- it as a form on `E`, where the scalar action unfolds.
  change (f x • b.continuousDet) b = _
  rw [_root_.smul_apply, b.continuousDet_self, smul_eq_mul, mul_one]

/-- **The measure of a density times a determinant.** On `E`, the top form `x ↦ f x • det_b`
built from a function `f` and a basis `b` has measure the Haar measure normalized by `b`, with
density `|f|`. -/
theorem measure_smul_continuousDet [MeasurableSpace E] [BorelSpace E] (b : Basis (Fin k) ℝ E)
    (f : E → ℝ) :
    RoughForm.measure (I := 𝓘(ℝ, E)) (fun x ↦ f x • b.continuousDet : RoughForm 𝓘(ℝ, E) E ℝ k) =
      b.addHaar.withDensity fun x ↦ ENNReal.ofReal |f x| := by
  -- The coefficient of `f • det_b` in `b` is `f`. The form is a function on `E` only up to
  -- unfolding `TangentSpace`, so the rewriting tactics cannot see it and the steps are explicit.
  exact (measure_eq_withDensity_addHaar _ b).trans (congrArg _ (funext fun x ↦
    congrArg (fun t ↦ ENNReal.ofReal |t|) (smul_continuousDet_apply_self b f x)))

end ModelSpace

end RoughForm

end TauCeti

/-! ### Pullback along measurable embeddings -/

namespace MeasurableEmbedding

open TauCeti

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [hk' : Fact (finrank ℝ E' = k)] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace M] [LindelofSpace N] {f : M → N}

/-- The chart-local case of `MeasurableEmbedding.map_measure_mpullback`: on a measurable set `A`
inside a chart source at `x` and mapped by `f` into a chart source at `f x`, the measure of `f^* ψ`
is the measure of `ψ` on `f '' A`. -/
private theorem measure_mpullback_apply_of_subset (hf : MeasurableEmbedding f)
    (hfd : MDifferentiable I J f) (ψ : RoughForm J N ℝ k) {x : M} {A : Set M}
    (hA : MeasurableSet A)
    (hAsub : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J (f x)).source) :
    (mpullback I J f ψ).measure A = ψ.measure (f '' A) := by
  -- Compare the model spaces through the linear equivalence carrying the basis normalizing the
  -- coordinate measure of `E` to that of `E'`.
  set b := finBasisOfFinrankEq ℝ E hk.out
  set b' := finBasisOfFinrankEq ℝ E' hk'.out
  set C : E ≃L[ℝ] E' := (b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  have hb : b.map C.toLinearEquiv = b' := by
    simp [C, Basis.map_equiv]
  have hμ : b.addHaar.map C = b'.addHaar := by
    simpa [C] using (b.measurePreserving_equiv b' (Equiv.refl _)).map_eq
  rw [RoughForm.measure_apply_of_subset _ hA (hAsub.trans inter_subset_left),
    ψ.measure_apply_of_subset (hf.measurableSet_image.2 hA)
      (image_subset_iff.2 (hAsub.trans inter_subset_right)),
    ψ.setLIntegral_ofReal_abs_inChartAt_mpullback _ C
      hf.injective.injOn (fun x _ ↦ hfd x) hA.isChartMeasurable hAsub,
    hb, hμ]

/-- **Change of variables for the measure of a top form along an embedding.** A differentiable
measurable embedding `f : M → N` between manifolds modelled on spaces of the same dimension, such
as the inclusion of an open subset, carries the measure of the pulled-back form `f^* ψ` to the
restriction of the measure of `ψ` to the range of `f`. No orientation is involved. -/
theorem map_measure_mpullback (hf : MeasurableEmbedding f) (hfd : MDifferentiable I J f)
    (ψ : RoughForm J N ℝ k) :
    (mpullback I J f ψ).measure.map f = ψ.measure.restrict (range f) := by
  -- Countably many open sets `V x`, each mapped by `f` into a chart source at `f x`, cover `M`.
  -- Their images, together with the complement of the range of `f`, cover `N`.
  set V : M → Set M := fun x ↦ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J (f x)).source
  have hV (x : M) : IsOpen (V x) :=
    (isOpen_extChartAt_source x).inter ((isOpen_extChartAt_source _).preimage hfd.continuous)
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover V fun x ↦
    (hV x).mem_nhds ⟨mem_extChartAt_source x, mem_extChartAt_source (f x)⟩
  set U : Option M → Set N := fun o ↦ o.elim (range f)ᶜ fun x ↦ f '' V x
  refine Measure.ext_of_biUnion_eq_univ (S := insert none (some '' t)) (s := U)
    ((ht.image _).insert _) (eq_univ_of_forall fun y ↦ ?_) ?_
  · by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ z ∈ t, V z)
      exact mem_iUnion₂.2 ⟨some z, mem_insert_of_mem _ (mem_image_of_mem _ hz),
        mem_image_of_mem f hxz⟩
    · exact mem_iUnion₂.2 ⟨none, mem_insert _ _, hy⟩
  rintro (_ | z) -
  · -- Off the range of `f`, both measures vanish.
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hf.map_apply,
      Measure.restrict_apply' hf.measurableSet_range]
    simp [U, inter_assoc]
  simp only [U, Option.elim_some]
  ext s hs
  -- Both sides are the measure of the chart piece `f ⁻¹' s ∩ V z` and of its image.
  have hrange : s ∩ f '' V z ⊆ range f := inter_subset_right.trans (image_subset_range f _)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hf.map_apply,
    Measure.restrict_apply' hf.measurableSet_range, inter_eq_left.2 hrange, preimage_inter,
    preimage_image_eq _ hf.injective, ← image_preimage_inter]
  exact measure_mpullback_apply_of_subset hf hfd ψ
    ((hf.measurable hs).inter (hV z).measurableSet) inter_subset_right

/-- **The measure of a top form pulled back along an embedding.** For a differentiable measurable
embedding `f : M → N` between manifolds modelled on spaces of the same dimension, the measure of
`f^* ψ` is the pullback along `f` of the measure of `ψ`: it gives a set `s` the measure of
`f '' s`. -/
theorem measure_mpullback (hf : MeasurableEmbedding f) (hfd : MDifferentiable I J f)
    (ψ : RoughForm J N ℝ k) : (mpullback I J f ψ).measure = ψ.measure.comap f := by
  rw [← hf.comap_map (mpullback I J f ψ).measure, hf.map_measure_mpullback hfd, hf.comap_restrict,
    preimage_range, Measure.restrict_univ]

end MeasurableEmbedding

/-! ### Invariance under differentiable homeomorphisms -/

namespace Homeomorph

open TauCeti

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [hk' : Fact (finrank ℝ E' = k)] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace M] [LindelofSpace N]

/-- **Change of variables for the measure of a top form.** A differentiable homeomorphism
`Φ : M → N` between manifolds modelled on spaces of the same dimension carries the measure of the
pulled-back form `Φ^* ψ` to the measure of `ψ`. In particular a diffeomorphism preserving a top
form preserves its measure. No orientation is involved. -/
theorem measurePreserving_measure_mpullback (Φ : M ≃ₜ N) (hΦ : MDifferentiable I J Φ)
    (ψ : RoughForm J N ℝ k) :
    MeasurePreserving Φ (mpullback I J Φ ψ).measure ψ.measure :=
  ⟨Φ.measurable, by
    rw [Φ.measurableEmbedding.map_measure_mpullback hΦ, Φ.range_coe, Measure.restrict_univ]⟩

end Homeomorph
