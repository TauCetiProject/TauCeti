/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Measures read in the charts of a manifold

A measure `μ` on a manifold is read in the preferred chart at `x` as the pushforward by
`extChartAt I x` of `μ` restricted to the chart source. This file collects the basic facts about
these chart pushforwards, two estimates for measures on the model seen through a chart, and the
integral of a kernel read in a chart against a measure with a density in that chart.

It also integrates in an arbitrary chart `e : OpenPartialHomeomorph M E` in which `μ` reads as a
weighted measure `w(y) dν(y)` on the chart target: integrals over the chart source become weighted
integrals over the chart target, and functions supported in the preimage of a compact subset of
the target are integrable.

## Main results

* `TauCeti.map_restrict_extChartAt_source_apply_image`: the chart pushforward gives the chart
  image of a measurable subset of the source the measure of the subset.
* `TauCeti.setLIntegral_eq_setLIntegral_map_extChartAt`: lower integrals over a subset of a chart
  source are lower integrals in the chart against the chart pushforward, with no measurability
  assumption.
* `TauCeti.restrict_extChartAt_source_eq_of_map_eq`: two measures with the same chart pushforward
  agree on the chart source.
* `TauCeti.map_withDensity_restrict_extChartAt_source`: reweighting by a continuous function read
  in the chart multiplies a chart density by that function.
* `TauCeti.setIntegral_map_extChartAt`: the integral over a measurable subset `s` of a compact
  subset `K` of a chart source is the integral over the chart image of `K`, against the chart
  pushforward of the measure restricted to `s`, of the integrand read in the chart.
* `TauCeti.integral_eq_setIntegral_smul_extChartAt_symm`: the integral of a function supported in
  a chart source is the integral over the chart target of the function read in the chart, weighted
  by the chart density.
* `TauCeti.setIntegral_map_comap_withDensity_extChartAt`: integrals against a weighted coordinate
  measure carried to a chart source are weighted coordinate integrals.
* `TauCeti.measure_image_extChartAt_inter_source_pos`: the chart image of the part of an open set
  in the chart source has positive measure when that part is nonempty, even at boundary or corner
  points.
* `TauCeti.exists_isOpen_setLIntegral_image_extChartAt_lt_top`: a function continuous on the chart
  target has finite integral over the chart image of a small open neighbourhood of `x`.
* `TauCeti.integral_mul_eq_setIntegral_target`: if `μ` has the density `ρ` in a chart `e`,
  `K(x, y) = F(e x, e y)` on the product of the chart sources, `K` vanishes elsewhere, and `F(z, w)`
  vanishes for `w` outside a compact subset of the chart target, then
  `∫ K(x, y) u(y) dμ(y) = ∫_{e.target} ρ(w) F(e x, w) u(e⁻¹ w) dν(w)`.
* `OpenPartialHomeomorph.setIntegral_source_eq_setIntegral_target_smul`: for a measure that reads
  in a chart `e` as `w(y) dν(y)`, the integral over the chart source is computed in coordinates,
  `∫_{e.source} F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`.
* `OpenPartialHomeomorph.integral_eq_setIntegral_target_smul`: the same formula for the integral
  over `M` of a function continuous on the chart source and vanishing off it.
* `OpenPartialHomeomorph.integrable_of_support_subset_symm_image`: for such a measure, a function
  continuous on the chart source and supported in the preimage of a compact subset of the chart
  target is integrable.
* `OpenPartialHomeomorph.map_restrict_source_eq_map_comap`: the chart pushforward of a measure
  restricted to the chart source is the pushforward of its pullback to the source along the chart.
* `OpenPartialHomeomorph.ae_comp_symm_map_iff` transports almost-everywhere predicates
  between the chart source and its pushforward without any measurability assumption on the
  predicate.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_map_iff`: a function read in a chart is
  a.e.-strongly measurable for the chart pushforward exactly when it is on the chart source.
* `OpenPartialHomeomorph.integrable_comp_symm_map_iff`: a function read in a chart is integrable
  for the chart pushforward exactly when it is integrable on the chart source.
* `OpenPartialHomeomorph.aestronglyMeasurable_comp_symm_restrict_target` transports a.e. strong
  measurability to the chart target when the density is positive.
* `OpenPartialHomeomorph.integrableOn_target_smul_comp_symm` transports integrability to the
  chart target after weighting by an almost everywhere nonnegative density.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti

section ExtChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Measures on the model seen through a chart -/

/-- The chart image of the part of an open set `U` in the source of the preferred chart at `x`
has positive measure, when that part is nonempty, for every measure on the model that is positive
on nonempty open sets. This holds also at boundary or corner points, where the chart image need not
be open. -/
theorem measure_image_extChartAt_inter_source_pos {U : Set M} (hU : IsOpen U) {x : M}
    (hne : (U ∩ (extChartAt I x).source).Nonempty) (ν : Measure E) [ν.IsOpenPosMeasure] :
    0 < ν (extChartAt I x '' (U ∩ (extChartAt I x).source)) := by
  let e := extChartAt I x
  obtain ⟨z, hzU, hz⟩ := hne
  rw [inter_comm U, e.image_source_inter_eq', inter_comm]
  -- The chart image of `U ∩ e.source` contains `e z` in the closure of its interior.
  refine Measure.measure_pos_of_nonempty_interior _ (Nonempty.of_closure ⟨e z, ?_⟩)
  exact extChartAt_mem_closure_interior (I := I) (x₀ := x)
    (subset_closure (mem_interior_iff_mem_nhds.2 (hU.mem_nhds hzU))) hz

/-- A function continuous on the target of the preferred chart at `x` has finite integral, for a
measure on a finite-dimensional model that is finite on compact sets, over the chart image of a
small open neighbourhood of `x` in the chart source. -/
theorem exists_isOpen_setLIntegral_image_extChartAt_lt_top [FiniteDimensional ℝ E] {g : E → ℝ}
    {x : M} (hg : ContinuousOn g (extChartAt I x).target) (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt I x).source ∧
      ∫⁻ y in extChartAt I x '' U, ENNReal.ofReal (g y) ∂ν < ∞ := by
  let e := extChartAt I x
  have hxe : x ∈ e.source := mem_extChartAt_source x
  -- Near `e x` in the model, the function stays below `g (e x) + 1`.
  let V := {y | g y < g (e x) + 1} ∩ Metric.ball (e x) 1
  have hV : V ∈ 𝓝[range I] (e x) := by
    refine Filter.inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))
    rw [← nhdsWithin_extChartAt_target_eq' hxe]
    exact (hg (e x) (e.map_source hxe)).eventually_lt_const (lt_add_one _)
  have hU : e.source ∩ e ⁻¹' V ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds' hxe)
    (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hxe hV)
  refine ⟨interior (e.source ∩ e ⁻¹' V), isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
    interior_subset.trans inter_subset_left, ?_⟩
  have himage : e '' interior (e.source ∩ e ⁻¹' V) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz).2
  refine setLIntegral_lt_top_of_le_nnreal ?_ ⟨(g (e x) + 1).toNNReal, fun y hy ↦ ?_⟩
  · exact ((measure_mono (himage.trans inter_subset_right)).trans_lt measure_ball_lt_top).ne
  · exact ENNReal.ofReal_le_ofReal (himage hy).1.le

/-! ### Chart pushforwards of measures on the manifold -/

variable [MeasurableSpace M] [BorelSpace M] [BorelSpace E] {μ : Measure M}

/-- The pushforward of `μ` restricted to a chart source gives a measurable set of the model the
measure of its preimage in the chart source. -/
theorem map_restrict_extChartAt_source_apply (x : M) {A : Set E} (hA : MeasurableSet A) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) A =
      μ ((extChartAt I x) ⁻¹' A ∩ (extChartAt I x).source) := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt x).aemeasurable hsrc) hA,
    Measure.restrict_apply' hsrc]

/-- The pushforward of `μ` restricted to a chart source gives the coordinate image of a measurable
subset of the source the measure that `μ` gives the subset. -/
theorem map_restrict_extChartAt_source_apply_image {x : M} {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (extChartAt I x).source) :
    (μ.restrict (extChartAt I x).source).map (extChartAt I x) ((extChartAt I x) '' s) = μ s := by
  rw [map_restrict_extChartAt_source_apply x (hs.image_extChartAt x hsub),
    (extChartAt I x).injOn.preimage_image_inter hsub]

/-- **Integration in a chart.** Over a subset `s` of a chart source, the lower integral of `φ`
against `μ` is the lower integral, over the chart image of `s`, of `φ` read in the chart against the
chart pushforward of `μ`. No measurability of `s` or `φ` is needed. -/
theorem setLIntegral_eq_setLIntegral_map_extChartAt {x : M} {s : Set M}
    (hsub : s ⊆ (extChartAt I x).source) (φ : M → ℝ≥0∞) :
    ∫⁻ z in s, φ z ∂μ = ∫⁻ y in extChartAt I x '' s, φ ((extChartAt I x).symm y)
      ∂(μ.restrict (extChartAt I x).source).map (extChartAt I x) := by
  set e := extChartAt I x
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source x).measurableSet
  -- `measurableEmbedding_extChartAt_restrict` is stated for the Borel σ-algebra of `E`.
  have hR : MeasurableEmbedding (e.source.domRestrict e) := by
    obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
    exact measurableEmbedding_extChartAt_restrict x
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal hsrc
  -- The chart pushforward of `μ` is the pushforward of `μ` pulled back to the chart source.
  have hmap : (μ.restrict e.source).map e = (μ.comap Subtype.val).map (e.source.domRestrict e) := by
    ext A hA
    rw [map_restrict_extChartAt_source_apply x hA, hR.map_apply, hval.comap_apply]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply, Subtype.exists,
      exists_and_right, exists_eq_right]
    tauto
  -- `φ` read in the chart and composed with the chart is `φ` on the chart source.
  have hφ : ∀ z : e.source, φ (e.symm (e.source.domRestrict e z)) = φ z := fun z ↦ by
    rw [Set.domRestrict_apply, e.left_inv z.property]
  have hpre : e.source.domRestrict e ⁻¹' (e '' s) = Subtype.val ⁻¹' s := by
    ext z
    exact e.injOn.mem_image_iff hsub z.property
  -- Pulled back to the chart source, `μ` restricted to `s` pushes forward to `μ` restricted to `s`.
  have hleft : ((μ.comap (Subtype.val : e.source → M)).restrict (Subtype.val ⁻¹' s)).map
      Subtype.val = μ.restrict s := by
    rw [hval.restrict_comap, hval.map_comap, Subtype.range_coe, Measure.restrict_restrict hsrc,
      Subtype.image_preimage_coe, inter_eq_right.2 hsub, inter_eq_right.2 hsub]
  rw [hmap, hR.restrict_map, hR.lintegral_map, hpre, ← hleft, hval.lintegral_map]
  simp only [hφ]

/-- Two measures with the same pushforward from a chart source agree on that source. -/
theorem restrict_extChartAt_source_eq_of_map_eq {x : M} {α β : Measure M}
    (h : (α.restrict (extChartAt I x).source).map (extChartAt I x) =
      (β.restrict (extChartAt I x).source).map (extChartAt I x)) :
    α.restrict (extChartAt I x).source = β.restrict (extChartAt I x).source := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    ← map_restrict_extChartAt_source_apply_image (hB.inter hsrc) inter_subset_right, h,
    map_restrict_extChartAt_source_apply_image (hB.inter hsrc) inter_subset_right]

/-- In a chart where `μ` has a continuous density `w`, reweighting `μ` by a nonnegative continuous
function `h` read in the chart multiplies the chart density by `h`. -/
theorem map_withDensity_restrict_extChartAt_source {x : M} {ν : Measure E}
    {w h : E → ℝ} (hwc : ContinuousOn w (extChartAt I x).target)
    (hhc : ContinuousOn h (extChartAt I x).target) (hh : ∀ y ∈ (extChartAt I x).target, 0 ≤ h y)
    (hw : (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y)) :
    ((μ.restrict (extChartAt I x).source).withDensity
        fun z ↦ ENNReal.ofReal (h (extChartAt I x z))).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (h y * w y) := by
  let e := extChartAt I x
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source x).measurableSet
  have htgt : MeasurableSet e.target := measurableSet_extChartAt_target x
  -- The weight `h`, extended measurably by zero off the target.
  classical
  let g : E → ℝ≥0∞ := e.target.piecewise (fun y ↦ ENNReal.ofReal (h y)) 0
  have hg : Measurable g :=
    (ENNReal.continuous_ofReal.comp_continuousOn hhc).measurable_piecewise continuousOn_const htgt
  have hae : AEMeasurable e (μ.restrict e.source) := (continuousOn_extChartAt x).aemeasurable hsrc
  have hcomp : (fun z ↦ ENNReal.ofReal (h (e z))) =ᵐ[μ.restrict e.source] g ∘ hae.mk e := by
    refine Filter.EventuallyEq.trans ?_ (hae.ae_eq_mk.fun_comp g)
    filter_upwards [ae_restrict_mem hsrc] with z hz
    have hgz : g (e z) = ENNReal.ofReal (h (e z)) := piecewise_eq_of_mem _ _ _ (e.map_source hz)
    rw [Function.comp_apply, hgz]
  rw [withDensity_congr_ae hcomp,
    Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le hae.ae_eq_mk),
    Measure.map_withDensity_comp hae.measurable_mk.aemeasurable hg.aemeasurable,
    ← Measure.map_congr hae.ae_eq_mk, hw,
    ← withDensity_mul₀ (f := fun y ↦ ENNReal.ofReal (w y))
      ((ENNReal.continuous_ofReal.comp_continuousOn hwc).aemeasurable htgt) hg.aemeasurable]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem htgt] with y hy
  have hgy : g y = ENNReal.ofReal (h y) := piecewise_eq_of_mem _ _ _ hy
  rw [Pi.mul_apply, hgy, mul_comm, ENNReal.ofReal_mul (hh y hy)]

/-- **Integrals read in a chart.** In a chart where `μ` has a nonnegative continuous density `w`,
the `μ`-integral of a function `F` continuous on the chart source and vanishing off it is the
integral of `w · (F ∘ e⁻¹)` over the chart target. -/
theorem integral_eq_setIntegral_smul_extChartAt_symm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [SecondCountableTopology G] {x : M} {ν : Measure E} {w : E → ℝ}
    (hwc : ContinuousOn w (extChartAt I x).target) (hw0 : ∀ y ∈ (extChartAt I x).target, 0 ≤ w y)
    (hw : (μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (ν.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y))
    {F : M → G} (hF : ContinuousOn F (extChartAt I x).source)
    (hF0 : ∀ z ∉ (extChartAt I x).source, F z = 0) :
    ∫ z, F z ∂μ = ∫ y in (extChartAt I x).target, w y • F ((extChartAt I x).symm y) ∂ν := by
  let e := extChartAt I x
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source x).measurableSet
  have htgt : MeasurableSet e.target := measurableSet_extChartAt_target x
  have hae : AEMeasurable e (μ.restrict e.source) := (continuousOn_extChartAt x).aemeasurable hsrc
  -- `F ∘ e⁻¹` is continuous on the target, where the chart pushforward of `μ` lives.
  have hFe : AEStronglyMeasurable (fun y ↦ F (e.symm y)) ((μ.restrict e.source).map e) := by
    rw [hw]
    exact ((hF.comp (continuousOn_extChartAt_symm x) fun y hy ↦
      e.map_target hy).aestronglyMeasurable htgt).mono_ac (withDensity_absolutelyContinuous _ _)
  have hFF : EqOn F (fun z ↦ F (e.symm (e z))) e.source := fun z hz ↦ by
    simp only [e.left_inv hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0, setIntegral_congr_fun hsrc hFF,
    ← integral_map hae hFe, hw, MeasureTheory.integral_withDensity_ofReal
      (hwc.aemeasurable htgt) (ae_restrict_of_forall_mem htgt hw0)]

/-- **Integration in coordinates** against a weighted coordinate measure carried to a chart source:
pull `ν.withDensity ρ` back along the preferred chart at `x` and push it to `M`. Over a measurable
set `s`, the integral of `g` against this measure is the coordinate integral, over the image of
the part of `s` in the chart source, of `g` read in the chart weighted by `ρ`. No measurability or
integrability of `g` is needed. -/
theorem setIntegral_map_comap_withDensity_extChartAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : M) (ν : Measure E) {ρ : E → ℝ≥0∞} {s : Set M} (hs : MeasurableSet s)
    (hρ : AEMeasurable ρ (ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source))))
    (hρ_top : ∀ᵐ y ∂ν.restrict (extChartAt I x '' (s ∩ (extChartAt I x).source)), ρ y < ∞)
    (g : M → F) :
    ∫ z in s, g z ∂((ν.withDensity ρ).comap
        ((extChartAt I x).source.domRestrict (extChartAt I x))).map Subtype.val =
      ∫ y in extChartAt I x '' (s ∩ (extChartAt I x).source),
        (ρ y).toReal • g ((extChartAt I x).symm y) ∂ν := by
  set e := extChartAt I x
  -- `measurableEmbedding_extChartAt_restrict` is stated for the Borel σ-algebra of `E`.
  have hR : MeasurableEmbedding (e.source.domRestrict e) := by
    obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
    exact measurableEmbedding_extChartAt_restrict x
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source x).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  -- Read `g` on the chart source through the coordinate map `e`.
  have hg (μ : Measure e.source) : ∫ z, g z ∂μ =
      ∫ z, (fun y ↦ g (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [Set.domRestrict_apply, e.left_inv z.property])
  rw [hval.restrict_map, hval.integral_map, hR.restrict_comap, himage, hg]
  refine (hR.integral_map (fun y ↦ g (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    inter_eq_right.2 (himage ▸ image_subset_range _ _),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ hρ_top _ hA]

end ExtChart

/-! ### Set integrals over a compact subset of a chart source -/

section CompactChart

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables along a chart.** For a measurable set `s` inside a compact subset `K` of
the source of the extended chart `ψ` at `x`, and a function `g` continuous on `K`, the integral of
`g` over `s` is the integral over `ψ '' K` of `g ∘ ψ.symm` against the pushforward along `ψ` of
`μ` restricted to `s`. -/
theorem setIntegral_map_extChartAt {x : M} {K : Set M} (hK : IsCompact K)
    (hKx : K ⊆ (extChartAt I x).source) {s : Set M} (hs : MeasurableSet s) (hsK : s ⊆ K)
    {g : M → F} (hg : ContinuousOn g K) :
    ∫ z in extChartAt I x '' K, g ((extChartAt I x).symm z) ∂(μ.restrict s).map (extChartAt I x) =
      ∫ a in s, g a ∂μ := by
  set ψ := extChartAt I x
  have hψc : ContinuousOn ψ K := (continuousOn_extChartAt x).mono hKx
  have hk : IsCompact (ψ '' K) := hK.image_of_continuousOn hψc
  have hψm : AEMeasurable ψ (μ.restrict s) := (hψc.mono hsK).aemeasurable hs
  have hνk : ((μ.restrict s).map ψ).restrict (ψ '' K) = (μ.restrict s).map ψ :=
    Measure.restrict_eq_self_of_ae_mem <| (ae_map_iff hψm hk.measurableSet).2 <|
      ae_restrict_of_forall_mem hs fun a ha ↦ mem_image_of_mem ψ (hsK ha)
  have hc : ContinuousOn (fun z ↦ g (ψ.symm z)) (ψ '' K) := by
    refine hg.comp ((continuousOn_extChartAt_symm x).mono ?_) ?_ <;>
      rintro _ ⟨a, ha, rfl⟩
    · exact ψ.map_source (hKx ha)
    · simpa only [mem_preimage, ψ.left_inv (hKx ha)] using ha
  have hm : AEStronglyMeasurable (fun z ↦ g (ψ.symm z)) ((μ.restrict s).map ψ) := by
    simpa only [hνk] using
      hc.aestronglyMeasurable_of_isCompact (μ := (μ.restrict s).map ψ) hk hk.measurableSet
  rw [hνk, integral_map hψm hm]
  exact setIntegral_congr_fun hs fun a ha ↦ by simp only [ψ.left_inv (hKx (hsK ha))]

end CompactChart

/-! ### Integrals against a measure with a density in a chart -/

section ChartDensity

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] {μ : Measure M}
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E}
  {e : OpenPartialHomeomorph M E}

/-- **A kernel read in a chart.** Let `μ` have the density `ρ` in the chart `e`, and let `K` be a
continuous function on `M × M` equal to `F (e x, e y)` on the product of the chart sources and to
`0` elsewhere, where `F (z, w)` vanishes for `w` outside a compact subset of the chart target. Then
`∫ K(x, y) u(y) dμ(y) = ∫_{e.target} ρ(w) F(e x, w) u(e⁻¹ w) dν(w)` at points `x` of the chart
source. -/
theorem integral_mul_eq_setIntegral_target {ρ : E → ℝ}
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
      ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) ∂ν)
    {K : M × M → ℂ} (hK : Continuous K) {F : E × E → ℂ}
    (hKF : ∀ p ∈ e.source ×ˢ e.source, K p = F (e p.1, e p.2))
    (hK0 : ∀ p ∉ e.source ×ˢ e.source, K p = 0) {B : Set E} (hB : IsCompact B)
    (hBt : B ⊆ e.target) (hFB : ∀ z, ∀ w ∉ B, F (z, w) = 0) {u : M → ℂ} (hu : Continuous u)
    {x : M} (hx : x ∈ e.source) :
    ∫ y, K (x, y) * u y ∂μ = ∫ w in e.target, (ρ w : ℂ) * F (e x, w) * u (e.symm w) ∂ν := by
  -- The integrand vanishes off the compact set `e⁻¹(B)` inside the chart source.
  have hB' : IsCompact (e.symm '' B) := hB.image_of_continuousOn (e.continuousOn_symm.mono hBt)
  have hfB : ∀ y ∉ e.symm '' B, K (x, y) * u y = 0 := fun y hy ↦ by
    by_cases hys : y ∈ e.source
    · rw [hKF (x, y) ⟨hx, hys⟩, hFB _ _ fun h ↦ hy ⟨_, h, e.left_inv hys⟩, zero_mul]
    · rw [hK0 (x, y) fun h ↦ hys h.2, zero_mul]
  rw [hint (fun y ↦ K (x, y) * u y) ((hK.comp (continuous_const.prodMk continuous_id)).mul hu)
    (HasCompactSupport.intro hB' hfB) ((closure_minimal (Function.support_subset_iff'.2 hfB)
      hB'.isClosed).trans (image_subset_iff.2 fun w hw ↦ e.map_target (hBt hw)))]
  refine setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
  simp only [hKF (x, e.symm w) ⟨hx, e.map_target hw⟩, e.right_inv hw, mul_assoc]

end ChartDensity

end TauCeti

/-! ### Integrals read in a chart -/

namespace OpenPartialHomeomorph

variable {M E G : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {e : OpenPartialHomeomorph M E} {μ : Measure M} {ν : Measure E} {w : E → ℝ}

/-- **Integrals in a chart.** Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the
chart target, with `w` a.e. measurable and nonnegative almost everywhere there. A function `F`
whose reading `F ∘ e⁻¹` is a.e. strongly measurable for the pushforward has integral
`∫_{e.source} F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`. -/
theorem setIntegral_source_eq_setIntegral_target_smul
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ᵐ y ∂ν.restrict e.target, 0 ≤ w y)
    {F : M → G}
    (hF : AEStronglyMeasurable (F ∘ e.symm) ((μ.restrict e.source).map e)) :
    ∫ x in e.source, F x ∂μ = ∫ y in e.target, w y • F (e.symm y) ∂ν := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hsrc
  rw [integral_congr_ae (g := fun x ↦ (F ∘ e.symm) (e x)) ((ae_restrict_mem hsrc).mono fun x hx ↦ by
      simp [e.left_inv hx]),
    ← integral_map he hF, hμ,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun y ↦ ENNReal.ofReal (w y))
      hw.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hw0] with y hy
  simp [ENNReal.toReal_ofReal hy]

/-- Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the chart target, with `w`
measurable and nonnegative there. A function `F` continuous on the chart source and vanishing off
it has integral `∫ F dμ = ∫_{e.target} w(y) F(e⁻¹ y) dν(y)`. -/
theorem integral_eq_setIntegral_target_smul [SecondCountableTopology E]
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ y ∈ e.target, 0 ≤ w y) {F : M → G}
    (hF : ContinuousOn F e.source) (hF0 : ∀ x ∉ e.source, F x = 0) :
    ∫ x, F x ∂μ = ∫ y in e.target, w y • F (e.symm y) ∂ν := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
  refine setIntegral_source_eq_setIntegral_target_smul hμ hw
    (ae_restrict_of_forall_mem e.open_target.measurableSet hw0) ?_
  rw [hμ]
  exact ((hF.comp e.continuousOn_symm e.mapsTo_symm).aestronglyMeasurable
    e.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- A function continuous on the chart source and supported in the preimage `e⁻¹(K)` of a compact
subset `K` of the chart target is integrable for `μ`, when `μ` reads in the chart as a measure
finite on compact sets with a continuous density. -/
theorem integrable_of_support_subset_symm_image [T2Space E] [IsFiniteMeasureOnCompacts ν]
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : ContinuousOn w e.target) {F : M → G} (hF : ContinuousOn F e.source) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hFK : Function.support F ⊆ e.symm '' K) :
    Integrable F μ := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  have htgt : MeasurableSet e.target := e.open_target.measurableSet
  have hKs : e.symm '' K ⊆ e.source := (image_mono hKt).trans e.symm_image_target_eq_source.le
  have hG : ContinuousOn (F ∘ e.symm) e.target := hF.comp e.continuousOn_symm e.mapsTo_symm
  have hwG : ContinuousOn (fun y ↦ (ENNReal.ofReal (w y)).toReal • (F ∘ e.symm) y) e.target := by
    simp only [ENNReal.toReal_ofReal']
    exact ((continuous_id.max continuous_const).comp_continuousOn hw).smul hG
  -- Read in the chart, the weighted function is continuous on the target and supported in `K`.
  have hint : Integrable (F ∘ e.symm) ((ν.restrict e.target).withDensity
      fun y ↦ ENNReal.ofReal (w y)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' (f := fun y ↦ ENNReal.ofReal (w y))
      ((ENNReal.continuous_ofReal.comp_continuousOn hw).aemeasurable htgt)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := K) ?_ ?_
    · rw [IntegrableOn, Measure.restrict_restrict_of_subset hKt]
      exact (hwG.mono hKt).integrableOn_compact hK
    filter_upwards [ae_restrict_mem htgt] with y hy hyK
    -- At a point of the target outside `K`, `F ∘ e⁻¹` vanishes.
    have : F (e.symm y) = 0 := by
      by_contra h
      obtain ⟨x, hxK, hxy⟩ := hFK h
      exact hyK (e.symm.injOn (by simpa using hKt hxK) (by simpa using hy) hxy ▸ hxK)
    simp [this]
  have hmap : Integrable (F ∘ e.symm) ((μ.restrict e.source).map e) := by rwa [hμ]
  rw [← integrableOn_iff_integrable_of_support_subset (hFK.trans hKs), IntegrableOn]
  refine ((integrable_map_measure hmap.aestronglyMeasurable
    (e.continuousOn.aemeasurable hsrc)).1 hmap).congr ?_
  filter_upwards [ae_restrict_mem hsrc] with x hx
  simp [e.left_inv hx]

section Borel

variable [BorelSpace M]

/-- The chart pushforward of `μ` restricted to the source of `e` is the pushforward, along the
restriction of `e` to its source, of `μ` pulled back to the source. -/
theorem map_restrict_source_eq_map_comap :
    (μ.restrict e.source).map e = (μ.comap Subtype.val).map (e.source.domRestrict e) := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hsrc) hA,
    Measure.restrict_apply' hsrc,
    e.isOpenEmbedding_restrict.measurableEmbedding.map_apply,
    (MeasurableEmbedding.subtypeVal hsrc).comap_apply]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply, Subtype.exists,
    exists_and_right, exists_eq_right]
  tauto

/-- A predicate holds almost everywhere on the chart source exactly when its pullback along
the inverse chart holds almost everywhere for the chart pushforward. -/
theorem ae_comp_symm_map_iff {p : M → Prop} :
    (∀ᵐ y ∂(μ.restrict e.source).map e, p (e.symm y)) ↔ ∀ᵐ x ∂μ.restrict e.source, p x := by
  rw [map_restrict_source_eq_map_comap, e.isOpenEmbedding_restrict.measurableEmbedding.ae_map_iff,
    ae_restrict_iff_subtype e.open_source.measurableSet]
  simp only [Set.domRestrict_apply, e.left_inv (Subtype.property _)]

/-- A function read in a chart, `F ∘ e.symm`, is a.e.-strongly measurable for the chart pushforward
of `μ` exactly when `F` is for `μ` restricted to the chart source. -/
theorem aestronglyMeasurable_comp_symm_map_iff {G' : Type*} [TopologicalSpace G']
    {F : M → G'} :
    AEStronglyMeasurable (F ∘ e.symm) ((μ.restrict e.source).map e) ↔
      AEStronglyMeasurable F (μ.restrict e.source) := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  rw [map_restrict_source_eq_map_comap,
    e.isOpenEmbedding_restrict.measurableEmbedding.aestronglyMeasurable_map_iff,
    ← map_comap_subtypeVal hsrc,
    (MeasurableEmbedding.subtypeVal hsrc).aestronglyMeasurable_map_iff]
  refine aestronglyMeasurable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [e.left_inv z.property]

/-- A function read in a chart, `F ∘ e.symm`, is integrable for the chart pushforward of `μ`
exactly when `F` is integrable for `μ` on the chart source. -/
theorem integrable_comp_symm_map_iff {G' : Type*} [NormedAddCommGroup G'] {F : M → G'} :
    Integrable (F ∘ e.symm) ((μ.restrict e.source).map e) ↔ IntegrableOn F e.source μ := by
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  rw [map_restrict_source_eq_map_comap,
    e.isOpenEmbedding_restrict.measurableEmbedding.integrable_map_iff, IntegrableOn,
    ← map_comap_subtypeVal hsrc, (MeasurableEmbedding.subtypeVal hsrc).integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [e.left_inv z.property]

/-- Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the chart target, with `w`
measurable and positive there. A function `F` which is a.e.-strongly measurable for `μ` restricted
to the chart source is read in the chart as a function a.e.-strongly measurable for `ν` on the
chart target. -/
theorem aestronglyMeasurable_comp_symm_restrict_target {G' : Type*} [TopologicalSpace G']
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ y ∈ e.target, 0 < w y) {F : M → G'}
    (hF : AEStronglyMeasurable F (μ.restrict e.source)) :
    AEStronglyMeasurable (F ∘ e.symm) (ν.restrict e.target) := by
  refine (aestronglyMeasurable_comp_symm_map_iff.2 hF).mono_ac ?_
  rw [hμ]
  refine withDensity_absolutelyContinuous' hw.ennreal_ofReal ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  exact (ENNReal.ofReal_pos.2 (hw0 y hy)).ne'

/-- Let `μ` read in the chart `e` as the measure `w(y) dν(y)` on the chart target, with `w`
a.e. measurable and nonnegative almost everywhere there. A function `F` integrable for `μ`
on the chart source is read in the chart as the function `w • F ∘ e.symm`, integrable for `ν`
on the chart target. -/
theorem integrableOn_target_smul_comp_symm
    (hμ : (μ.restrict e.source).map e =
      (ν.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (ν.restrict e.target)) (hw0 : ∀ᵐ y ∂ν.restrict e.target, 0 ≤ w y)
    {F : M → G}
    (hF : IntegrableOn F e.source μ) :
    IntegrableOn (fun y ↦ w y • F (e.symm y)) e.target ν := by
  have hmap : Integrable (F ∘ e.symm) ((μ.restrict e.source).map e) :=
    integrable_comp_symm_map_iff.2 hF
  rw [hμ, integrable_withDensity_iff_integrable_smul₀' hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmap
  refine hmap.congr ?_
  filter_upwards [hw0] with y hy
  simp [ENNReal.toReal_ofReal hy]

end Borel

end OpenPartialHomeomorph
