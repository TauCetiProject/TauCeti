/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Measures with a smooth positive density on a manifold

A measure `μ` on a manifold `M` modelled on a real normed space `E` has a **smooth positive
density** when in every chart `e` of the maximal smooth atlas it is `ρ(y) dy` for a function `ρ`
smooth and positive on the chart target (`TauCeti.HasSmoothPositiveDensity`): the integral against
`μ` of a continuous complex-valued function `f` with compact support in the chart source is
`∫_{e.target} ρ(y) f(e⁻¹ y) dy`. Here `dy` is the measure `volume` of the `MeasureSpace E` instance
on the model space, which is Lebesgue measure for `CoordinateSpace n`. The notion is meant for
finite-dimensional `E`: otherwise no nonzero `f` has compact support. These are the measures for
which formal adjoints and transposes of differential and pseudodifferential operators on `M` are
taken. The Riemannian volume of a smooth metric is one
(`TauCeti.hasSmoothPositiveDensity_riemannianVolume`).

The measure `volume` on `E` itself is one when it is an additive Haar measure, such as Lebesgue
measure (`TauCeti.hasSmoothPositiveDensity_volume`): in a chart `e` of the maximal atlas of `E`,
its density is the absolute Jacobian determinant `|det D(e⁻¹)(y)|`, by the change of variables
formula.

The restriction `μ.comap Subtype.val` of such a measure to an open subset `U` of a smooth Hausdorff
manifold `M` again has a smooth positive density
(`TauCeti.HasSmoothPositiveDensity.comap_subtypeVal`): a chart of the maximal atlas of `U` extends
to one of `M` with the same target, and a continuous compactly supported function on `U` extends by
zero to one on `M`, so `μ.comap Subtype.val` has, in each chart of `U`, the density of `μ` in the
extended chart. Formal adjoints and transposes taken with respect to `μ` therefore restrict to open
subsets, such as chart domains, within the same class of measures.

Conversely, a measure that has a smooth positive density and is finite on compact sets reads in
every chart of the maximal atlas as the measure `ρ(y) dy` on the chart target:
`(μ|_{e.source}).map e = ρ(y) dy|_{e.target}`
(`TauCeti.HasSmoothPositiveDensity.exists_map_restrict_source_eq_withDensity`). The defining
identity only tests continuous compactly supported functions, and these determine a measure that
is finite on compact sets, by the uniqueness part of the Riesz–Markov–Kakutani theorem on the
chart target (`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_of_isOpen`). So such
a measure is a positive continuous density measure
(`TauCeti.HasSmoothPositiveDensity.isPositiveDensityMeasure`), and in particular positive on
nonempty open sets. These results and the comparison below assume that `E` is finite-dimensional and
`M` is Hausdorff. The chart reading needs `volume` only to be finite on compact sets; for the last
statement and the comparison, `volume` is an additive Haar measure on `E` and `M` is a smooth
manifold.

Two such measures `μ`, `μ'` on a second countable manifold differ by a smooth positive weight:
`μ' = ρ μ` with `ρ` smooth and positive (`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`).
This is the smooth counterpart of `TauCeti.IsPositiveDensityMeasure.exists_eq_withDensity`, which
supplies a continuous weight. In a chart `e` of the maximal atlas the two measures read as
`w(y) dy` and `w'(y) dy`, while `ρ μ` reads as `ρ(e⁻¹ y) w(y) dy`. Two continuous densities of the
same measure on an open set agree everywhere there, so `ρ ∘ e⁻¹ = w' / w` on the chart target, and
`ρ` is smooth. Weighting by such a `ρ` compares a smooth positive density with a reference one, for
instance with the Riemannian volume of an auxiliary metric. Only the preferred charts of `μ'` enter
this argument (`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity_of_forall_chartAt`).

## Main definitions

* `TauCeti.HasSmoothPositiveDensity E μ`: the measure `μ` on a manifold modelled on `E` is given in
  every chart of the maximal atlas by a smooth positive density with respect to the measure
  `volume` of the `MeasureSpace E` instance (Lebesgue measure for `CoordinateSpace n`).

## Main results

* `TauCeti.hasSmoothPositiveDensity_iff`: unfolding the definition.
* `TauCeti.HasSmoothPositiveDensity.exists_integral_real_eq`: the same chart formula for
  real-valued functions.
* `TauCeti.HasSmoothPositiveDensity.exists_contDiffOn_integral_eq`: the chart formula without
  the positivity of the density.
* `TauCeti.hasSmoothPositiveDensity_volume`: the measure `volume` on a finite-dimensional real
  normed space, when it is an additive Haar measure, has a smooth positive density for the maximal
  atlas.
* `TauCeti.HasSmoothPositiveDensity.comap_subtypeVal`: the restriction of a measure with a smooth
  positive density to an open subset of a smooth Hausdorff manifold has a smooth positive density.
* `TauCeti.HasSmoothPositiveDensity.withDensity`: weighting a measure with a smooth positive density
  by a smooth positive function gives a measure with a smooth positive density.
* `TauCeti.integral_eq_setIntegral_target_of_eqOn_symm`: the chart formula for a density passes to
  a subchart with the same inverse.
* `TauCeti.map_restrict_source_eq_withDensity_of_forall_integral_eq`: a measure finite on compact
  sets whose integrals of continuous functions with compact support in a chart source are
  `∫_{e.target} ρ(y) f(e⁻¹ y) dy` reads in the chart as `ρ(y) dy`.
* `TauCeti.HasSmoothPositiveDensity.exists_map_restrict_source_eq_withDensity`: hence a measure
  with a smooth positive density that is finite on compact sets reads in every chart of the
  maximal atlas as a measure with a smooth positive density on the chart target.
* `TauCeti.HasSmoothPositiveDensity.exists_measure_le_smul`: on a compact subset of a chart
  target, such a measure read in the chart and Lebesgue measure bound each other up to constants.
* `TauCeti.HasSmoothPositiveDensity.isPositiveDensityMeasure`: such a measure is a positive
  continuous density measure.
* `TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`: on a second countable manifold, two
  measures with smooth positive densities that are finite on compact sets differ by a smooth
  positive weight.
* `TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity_of_forall_chartAt`: the same, when the
  second measure is only known to read as a smooth positive density in the preferred charts.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16,
  the section on densities.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]

variable (E) in
/-- A measure `μ` on a manifold `M` modelled on a real normed space `E` **has a smooth positive
density** when in every chart `e` of the maximal smooth atlas it is `ρ(y) dy` for a function `ρ`
smooth and positive on the chart target: the integral against `μ` of every continuous
complex-valued function `f` with compact support in the chart source is
`∫_{e.target} ρ(y) f(e⁻¹ y) dy`, where `dy` is the measure `volume` of the `MeasureSpace E` instance
(Lebesgue measure for `CoordinateSpace n`). It is meant for finite-dimensional `E`: otherwise no
nonzero `f` has compact support, and the condition on `μ` is empty. -/
def HasSmoothPositiveDensity (μ : Measure M) : Prop :=
  ∀ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
    ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
      ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
        ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)

/-- Unfolding `TauCeti.HasSmoothPositiveDensity`: in every chart of the maximal atlas, integration
against `μ` is integration in coordinates against a smooth positive density. -/
theorem hasSmoothPositiveDensity_iff {μ : Measure M} :
    HasSmoothPositiveDensity E μ ↔
      ∀ e : OpenPartialHomeomorph M E, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M →
        ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) :=
  Iff.rfl

/-- The chart formula of `TauCeti.HasSmoothPositiveDensity` for real-valued functions: in every
chart `e` of the maximal atlas there is a smooth positive density `ρ` with
`∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for every continuous real function `f` with compact
support in the chart source. -/
theorem HasSmoothPositiveDensity.exists_integral_real_eq {μ : Measure M}
    (hμ : HasSmoothPositiveDensity E μ) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
      ∀ f : M → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
        ∫ x, f x ∂μ = ∫ y in e.target, ρ y * f (e.symm y) := by
  obtain ⟨ρ, hρ, hρpos, hint⟩ := hasSmoothPositiveDensity_iff.1 hμ e he
  refine ⟨ρ, hρ, hρpos, fun f hf hfc hfs ↦ ?_⟩
  have h := hint (fun x ↦ (f x : ℂ)) (by fun_prop) (hfc.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero f).trans hfs)
  exact_mod_cast h

/-- The chart formula of `TauCeti.HasSmoothPositiveDensity` without the positivity of the density:
in every chart `e` of the maximal atlas there is a smooth `ρ` with
`∫ f dμ = ∫_{e.target} ρ(y) f(e⁻¹ y) dy` for every continuous complex function `f` with compact
support in the chart source. This is the form of the hypothesis taken by operators with smooth
kernels. -/
theorem HasSmoothPositiveDensity.exists_contDiffOn_integral_eq {μ : Measure M}
    (hμ : HasSmoothPositiveDensity E μ) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
      ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
        ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) :=
  (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩

/-- **Lebesgue measure has a smooth positive density.** On a finite-dimensional real normed space
`E`, `volume` has a smooth positive density when it is an additive Haar measure. The density used in
the proof, in a chart `e` of the maximal atlas, is the absolute Jacobian determinant
`|det D(e⁻¹)(y)|`. -/
theorem hasSmoothPositiveDensity_volume [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] :
    HasSmoothPositiveDensity E (volume : Measure E) := by
  refine hasSmoothPositiveDensity_iff.2 fun e he ↦ ?_
  have hs : ContDiffOn ℝ ∞ e e.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he)
  have hs' : ContDiffOn ℝ ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas he)
  refine ⟨fun y ↦ |(fderiv ℝ e.symm y).det|,
    e.symm.contDiffOn_abs_det_fderiv_of_contDiffOn (by simp) hs' hs,
    fun y hy ↦ abs_pos.2 (e.symm.det_fderiv_ne_zero_of_contDiffOn hs' hs (by simp) hy),
    fun f _ _ hfs ↦ ?_⟩
  have hd : ∀ y ∈ e.symm.source, HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    fun y hy ↦ ((hs'.differentiableOn (by simp)).differentiableAt
      (e.open_target.mem_nhds hy)).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfs h),
    ← e.symm_target, integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  simp [Complex.real_smul]

/-- **Smooth positive densities restrict to open subsets.** If `μ` has a smooth positive density on
a smooth Hausdorff manifold `M`, then so has its restriction `μ.comap Subtype.val` to an open subset
`U`, for the charts of the maximal atlas of `U`. The density used in the proof, in a chart `e` of
`U`, is that of `μ` in a chart of `M` extending `e`. -/
theorem HasSmoothPositiveDensity.comap_subtypeVal [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasSmoothPositiveDensity E μ)
    (U : TopologicalSpace.Opens M) :
    HasSmoothPositiveDensity E (μ.comap (Subtype.val : U → M)) := by
  intro e he
  obtain ⟨ρ, hρ, hρpos, hint⟩ := hμ _ (e.liftOpenEmbedding_mem_maximalAtlas he)
  refine ⟨ρ, hρ, hρpos, fun f hf hfc hfs ↦ ?_⟩
  -- Extend `f` by zero to `M`; its support lies in the source of the extended chart.
  set g : M → ℂ := Subtype.val.extend f 0
  have hgs : tsupport g ⊆ (e.liftOpenEmbedding U.isOpenEmbedding').source := by
    rw [hfc.tsupport_extend_zero continuous_subtypeVal Subtype.val_injective]
    exact image_mono hfs
  have hg0 : ∀ x ∉ (U : Set M), g x = 0 := fun x hx ↦
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)
  calc ∫ x, f x ∂μ.comap Subtype.val = ∫ x : U, g x ∂μ.comap Subtype.val := by
        simp only [g, Subtype.val_injective.extend_apply]
    _ = ∫ x, g x ∂μ := (integral_eq_subtype_comap_of_ae_eq_zero U.isOpen.measurableSet
        (ae_restrict_of_forall_mem U.isOpen.measurableSet.compl hg0)).symm
    _ = ∫ y in e.target, (ρ y : ℂ) * g ((e.liftOpenEmbedding U.isOpenEmbedding').symm y) :=
        hint g (hfc.continuous_extend_zero U.isOpen hf) (hfc.extend_zero continuous_subtypeVal)
          hgs
    _ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) := by
        simp only [g, OpenPartialHomeomorph.liftOpenEmbedding_symm, Function.comp_apply,
          Subtype.val_injective.extend_apply]

/-! ### Densities read in a chart -/

/-- **Smooth positive weights preserve smooth positive densities.** If `μ` has a smooth positive
density and `w` is a smooth positive function, then `w μ` has a smooth positive density. The density
used in the proof, in a chart `e`, is `ρ(y) w(e⁻¹ y)` for a density `ρ` of `μ`. Conversely, on a
second countable smooth Hausdorff manifold, with `E` finite-dimensional and `volume` an additive
Haar measure, two such measures that are finite on compact sets differ by such a weight
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`). -/
theorem HasSmoothPositiveDensity.withDensity [OpensMeasurableSpace M]
    {μ : Measure M} (hμ : HasSmoothPositiveDensity E μ) {w : M → ℝ}
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (hwpos : ∀ x, 0 < w x) :
    HasSmoothPositiveDensity E (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  intro e he
  obtain ⟨ρ, hρ, hρpos, h⟩ := hμ e he
  have hwe : ContDiffOn ℝ ∞ (fun y ↦ w (e.symm y)) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hw.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  refine ⟨fun y ↦ ρ y * w (e.symm y), hρ.mul hwe, fun y hy ↦ mul_pos (hρpos y hy) (hwpos _),
    fun f hf hfc hfs ↦ ?_⟩
  -- `∫ f d(w μ) = ∫ w f dμ`, and `w f` has compact support in the chart source.
  have hwm : Measurable fun x ↦ ENNReal.ofReal (w x) :=
    ENNReal.measurable_ofReal.comp hw.continuous.measurable
  have hwf := h (fun x ↦ (w x : ℂ) * f x) ((Complex.continuous_ofReal.comp hw.continuous).mul hf)
    hfc.mul_left (tsupport_mul_subset_right.trans hfs)
  rw [integral_withDensity_eq_integral_toReal_smul hwm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hwpos _).le, Complex.real_smul]
  rw [hwf]
  congr 1 with y
  push_cast
  ring

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- **The chart formula in a subchart.** Let integration against `μ` of every continuous
complex-valued function with compact support in the source of `e₁` read in `e₁` with the density
`ρ`. If a partial homeomorphism `e` has the same inverse as `e₁` on its target, which is contained
in the target of `e₁`, then integration against `μ` reads in `e` with the same density `ρ`. -/
theorem integral_eq_setIntegral_target_of_eqOn_symm [OpensMeasurableSpace E] {μ : Measure M}
    {e e₁ : OpenPartialHomeomorph M E} (hee₁ : EqOn e.symm e₁.symm e.target)
    (het : e.target ⊆ e₁.target) {ρ : E → ℝ}
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e₁.source →
      ∫ x, f x ∂μ = ∫ y in e₁.target, (ρ y : ℂ) * f (e₁.symm y))
    (f : M → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfe : tsupport f ⊆ e.source) :
    ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y) := by
  -- A point `x` of `e.source` lies in `e₁.source`, and `e₁ x = e x`.
  have hsrc {x : M} (hx : x ∈ e.source) :=
    OpenPartialHomeomorph.mem_source_and_apply_eq_of_eqOn_symm het hee₁ hx (e.map_source hx)
  rw [hint f hf hfc (hfe.trans fun x hx ↦ (hsrc hx).1),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e₁.open_target.measurableSet het
      fun y hy ↦ ?_]
  · exact setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ by rw [hee₁ hy]
  -- Off `e.target`, the point `x = e₁⁻¹ y` is not in `e.source`: otherwise `y = e₁ x = e x`.
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦ hy.2 ?_)
  have hy' := (hsrc (hfe h)).2
  rw [e₁.right_inv hy.1] at hy'
  exact hy' ▸ e.map_source (hfe h)

section Chart

variable [FiniteDimensional ℝ E] [BorelSpace E] [T2Space M] [OpensMeasurableSpace M]
  {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

omit [ChartedSpace E M] in
/-- **A density determines the measure in a chart.** Let `E` be finite-dimensional with `volume`
finite on compact sets, and `M` Hausdorff. Let `μ` be finite on compact sets, and let integration
against `μ` of every continuous complex-valued function `f` with compact support in the source of
the chart `e` be `∫_{e.target} ρ(y) f(e⁻¹ y) dy`, for a function `ρ` continuous and nonnegative on
the chart target. Then `μ` reads in the chart as the measure `ρ(y) dy` on the chart target:
`(μ|_{e.source}).map e = ρ(y) dy|_{e.target}`. -/
theorem map_restrict_source_eq_withDensity_of_forall_integral_eq
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {e : OpenPartialHomeomorph M E} {ρ : E → ℝ}
    (hρ : ContinuousOn ρ e.target) (hρ0 : ∀ y ∈ e.target, 0 ≤ ρ y)
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
      ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    (μ.restrict e.source).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
  have hs : MeasurableSet e.target := e.open_target.measurableSet
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hsrc
  -- Both measures vanish off the chart target and are finite on its compact subsets.
  refine Measure.ext_of_integral_eq_on_compactlySupported_of_isOpen e.open_target ?_ ?_
    (fun K hK hKs ↦ ?_) (fun K hK hKs ↦ ?_) fun g hg ↦ ?_
  · rw [Measure.map_apply_of_aemeasurable he hs.compl, Measure.restrict_apply' hsrc]
    exact measure_mono_null (fun x hx ↦ hx.1 (e.map_source hx.2)) measure_empty
  · rw [withDensity_apply _ hs.compl, Measure.restrict_restrict hs.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  · rw [Measure.map_apply_of_aemeasurable he hK.isClosed.measurableSet,
      Measure.restrict_apply' hsrc]
    refine (measure_mono fun x (hx : x ∈ e ⁻¹' K ∩ e.source) ↦
      (⟨e x, hx.1, e.left_inv hx.2⟩ : x ∈ e.symm '' K)).trans_lt
      (hK.image_of_continuousOn (e.continuousOn_symm.mono hKs)).measure_lt_top
  · rw [withDensity_apply _ hK.isClosed.measurableSet,
      Measure.restrict_restrict hK.isClosed.measurableSet, inter_eq_left.2 hKs]
    exact ((hρ.mono hKs).integrableOn_compact hK).lintegral_lt_top
  -- Test against `g`: read `g` on `M` through the chart, as the function `F` extended by zero.
  set F : M → ℂ := e.source.indicator ((fun y ↦ (g y : ℂ)) ∘ e)
  have hKsrc : e.symm '' tsupport g ⊆ e.source :=
    (image_mono hg).trans e.symm_image_target_eq_source.le
  have hgℂ : tsupport (fun y ↦ (g y : ℂ)) = tsupport g :=
    tsupport_comp_eq Complex.ofReal_eq_zero g
  have hFK : tsupport F ⊆ e.symm '' tsupport g := hgℂ ▸
    e.tsupport_indicator_comp_subset_image (g.hasCompactSupport.comp_left Complex.ofReal_zero)
      (hgℂ ▸ hg)
  have hF : Continuous F := e.continuous_indicator_comp
    (Complex.continuous_ofReal.comp g.continuous) (g.hasCompactSupport.comp_left
      Complex.ofReal_zero) (hgℂ ▸ hg)
  have key := hint F hF ((g.hasCompactSupport.isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono hg)).of_isClosed_subset (isClosed_tsupport F) hFK) (hFK.trans hKsrc)
  -- Both sides of `key` are the integrals of `g` against the two measures.
  have hL : ∫ x, F x ∂μ = ((∫ y, g y ∂(μ.restrict e.source).map e : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, integral_map (f := fun y ↦ (g y : ℂ)) he
      (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable,
      integral_indicator hsrc, Function.comp_def]
  have hR : ∫ y in e.target, (ρ y : ℂ) * F (e.symm y) = ((∫ y, g y ∂(volume.restrict
      e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y) : ℝ) : ℂ) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hρ.aemeasurable hs).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun hs fun y hy ↦ ?_
    simp [F, e.map_target hy, e.right_inv hy, ENNReal.toReal_ofReal (hρ0 y hy)]
  exact_mod_cast hL.symm.trans (key.trans hR)

/-- **A smooth positive density in every chart.** Let `E` be finite-dimensional with `volume` finite
on compact sets, and `M` Hausdorff. A measure with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets reads in every chart `e` of the
maximal atlas as `ρ(y) dy` on the chart target, for a function `ρ` smooth and positive there. -/
theorem HasSmoothPositiveDensity.exists_map_restrict_source_eq_withDensity
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hμ : HasSmoothPositiveDensity E μ) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
      (μ.restrict e.source).map e =
        (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
  obtain ⟨ρ, hρ, hρ0, hint⟩ := hμ e he
  exact ⟨ρ, hρ, hρ0, map_restrict_source_eq_withDensity_of_forall_integral_eq hρ.continuousOn
    (fun y hy ↦ (hρ0 y hy).le) hint⟩

/-- **Lebesgue measure and a smooth positive density bound each other on compacts.** Let `E` be
finite-dimensional with `volume` finite on compact sets, and `M` Hausdorff. Let `μ` have a smooth
positive density and be finite on compact sets. On a compact subset `K` of the target of a chart `e`
of the maximal atlas, the measure `volume` and the reading `ρ(y) dy` of `μ` in the chart dominate
each other up to finite constants. -/
theorem HasSmoothPositiveDensity.exists_measure_le_smul
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hμ : HasSmoothPositiveDensity E μ) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ e.target) :
    ∃ c D : ℝ≥0∞, c ≠ ⊤ ∧ D ≠ ⊤ ∧
      volume.restrict K ≤ c • (μ.restrict e.source).map e ∧
      ((μ.restrict e.source).map e).restrict K ≤ D • volume := by
  obtain ⟨ρ, hρ, hρ0, hmap⟩ := hμ.exists_map_restrict_source_eq_withDensity he
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hρK : ContinuousOn ρ K := hρ.continuousOn.mono hKt
  -- `ρ` lies between two positive constants on the compact set `K`.
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ y ∈ K, c ≤ ρ y := by
    rcases K.eq_empty_or_nonempty with hK' | hK'
    · exact ⟨1, one_pos, by simp [hK']⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hK' hρK
    exact ⟨ρ y₀, hρ0 y₀ (hKt hy₀), fun y hy ↦ hmin hy⟩
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hρK
  have hres : ((volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ y)).restrict K =
      (volume.restrict K).withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
    rw [restrict_withDensity hKm, Measure.restrict_restrict hKm, inter_eq_left.2 hKt]
  refine ⟨(ENNReal.ofReal c)⁻¹, ENNReal.ofReal D, by simpa using hc0, ENNReal.ofReal_ne_top,
    ?_, ?_⟩ <;> rw [hmap]
  · have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc0
    calc volume.restrict K
        = (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • volume.restrict K) := by
          rw [smul_smul, ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, one_smul]
      _ ≤ (ENNReal.ofReal c)⁻¹ •
            ((volume.restrict K).withDensity fun y ↦ ENNReal.ofReal (ρ y)) := by
          gcongr
          rw [← withDensity_const]
          exact withDensity_mono (ae_restrict_of_forall_mem hKm fun y hy ↦
            ENNReal.ofReal_le_ofReal (hc y hy))
      _ ≤ _ := by
          rw [← hres]
          gcongr
          exact Measure.restrict_le_self
  · rw [hres]
    calc (volume.restrict K).withDensity (fun y ↦ ENNReal.ofReal (ρ y))
        ≤ (volume.restrict K).withDensity fun _ ↦ ENNReal.ofReal D :=
          withDensity_mono (ae_restrict_of_forall_mem hKm fun y hy ↦
            ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hD y hy)))
      _ = ENNReal.ofReal D • volume.restrict K := withDensity_const _
      _ ≤ ENNReal.ofReal D • volume := by
          gcongr
          exact Measure.restrict_le_self

/-- On a smooth Hausdorff manifold, with `E` finite-dimensional and `volume` an additive Haar
measure, a measure with a smooth positive density (`TauCeti.HasSmoothPositiveDensity`) that is
finite on compact sets is a positive continuous density measure
(`TauCeti.IsPositiveDensityMeasure`); in particular it is positive on nonempty open sets
(`TauCeti.IsPositiveDensityMeasure.isOpenPosMeasure`). -/
theorem HasSmoothPositiveDensity.isPositiveDensityMeasure
    [IsManifold 𝓘(ℝ, E) ∞ M] [(volume : Measure E).IsAddHaarMeasure]
    (hμ : HasSmoothPositiveDensity E μ) : IsPositiveDensityMeasure 𝓘(ℝ, E) μ := by
  refine (isPositiveDensityMeasure_iff_of_isAddHaarMeasure volume).2 fun x ↦ ?_
  obtain ⟨ρ, hρ, hρ0, h⟩ :=
    hμ.exists_map_restrict_source_eq_withDensity (IsManifold.chart_mem_maximalAtlas x)
  exact ⟨ρ, by simpa using hρ.continuousOn, by simpa using hρ0, by simpa using h⟩

omit [OpensMeasurableSpace M] in
/-- **Smooth chart densities give a smooth weight.** On a second countable smooth Hausdorff
manifold, with `E` finite-dimensional and `volume` an additive Haar measure, let `μ` have a smooth
positive density and be finite on compact sets, and let `μ'` read in the preferred chart at every
point as `w'(y) dy` on the chart target, for a function `w'` smooth and positive there. Then `μ'` is
`μ` weighted by a smooth positive function: `μ' = ρ μ`. Only the preferred charts of `μ'` are
tested, so this also shows that `μ'` has a smooth positive density
(`TauCeti.hasSmoothPositiveDensity_of_forall_chartAt`). -/
theorem HasSmoothPositiveDensity.exists_eq_withDensity_of_forall_chartAt
    [IsManifold 𝓘(ℝ, E) ∞ M] [(volume : Measure E).IsAddHaarMeasure] [BorelSpace M]
    [SecondCountableTopology M] {μ' : Measure M} (hμ : HasSmoothPositiveDensity E μ)
    (hμ' : ∀ x, ∃ w' : E → ℝ, ContDiffOn ℝ ∞ w' (chartAt E x).target ∧
      (∀ y ∈ (chartAt E x).target, 0 < w' y) ∧
      (μ'.restrict (chartAt E x).source).map (chartAt E x) =
        (volume.restrict (chartAt E x).target).withDensity fun y ↦ ENNReal.ofReal (w' y)) :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      μ' = μ.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
  have hμ'pos : IsPositiveDensityMeasure 𝓘(ℝ, E) μ' :=
    (isPositiveDensityMeasure_iff_of_isAddHaarMeasure volume).2 fun x ↦ by
      obtain ⟨w', hw', hw'pos, hw'μ⟩ := hμ' x
      rw [extChartAt_modelWithCornersSelf_eq]
      exact ⟨w', hw'.continuousOn, hw'pos, hw'μ⟩
  obtain ⟨ρ, hρc, hρpos, rfl⟩ := hμ.isPositiveDensityMeasure.exists_eq_withDensity hμ'pos
  refine ⟨ρ, fun x ↦ ?_, hρpos, rfl⟩
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  obtain ⟨w, hw, hwpos, hwμ⟩ := hμ.exists_map_restrict_source_eq_withDensity he
  obtain ⟨w', hw', hw'pos, hwμ'⟩ := hμ' x
  -- Read in the chart, `ρ μ` has density `(ρ ∘ e⁻¹) w`.
  have hh : ContinuousOn (fun y ↦ ρ (e.symm y)) e.target :=
    hρc.comp_continuousOn e.continuousOn_symm
  have hmap : ((μ.restrict e.source).withDensity
        fun z ↦ ENNReal.ofReal (ρ (e.symm (e z)))).map e =
      (volume.restrict e.target).withDensity fun y ↦ ENNReal.ofReal (ρ (e.symm y) * w y) := by
    have key := map_withDensity_restrict_extChartAt_source (I := 𝓘(ℝ, E)) (x := x) (μ := μ)
      (ν := volume) (w := w) (h := fun y ↦ ρ (e.symm y))
    rw [extChartAt_modelWithCornersSelf_eq] at key
    exact key hw.continuousOn hh (fun y _ ↦ (hρpos (e.symm y)).le) hwμ
  have hcongr : ((μ.restrict e.source).withDensity fun z ↦ ENNReal.ofReal (ρ (e.symm (e z)))) =
      (μ.restrict e.source).withDensity fun z ↦ ENNReal.ofReal (ρ z) :=
    withDensity_congr_ae <| (ae_restrict_mem hsrc).mono fun z hz ↦ by simp only [e.left_inv hz]
  rw [hcongr, ← restrict_withDensity hsrc, hwμ'] at hmap
  -- Two continuous densities of the same measure agree on the open chart target.
  have hc (f : E → ℝ) (hf : ContinuousOn f e.target) :
      ContinuousOn (fun y ↦ ENNReal.ofReal (f y)) e.target :=
    ENNReal.continuous_ofReal.comp_continuousOn hf
  have hcw : ContinuousOn (fun y ↦ ρ (e.symm y) * w y) e.target := hh.mul hw.continuousOn
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((hc _ hw'.continuousOn).aemeasurable e.open_target.measurableSet)
    ((hc _ hcw).aemeasurable e.open_target.measurableSet)).1 hmap
  have heq : EqOn (fun y ↦ ρ (e.symm y)) (fun y ↦ w' y / w y) e.target := fun y hy ↦ by
    have h := Measure.eqOn_open_of_ae_eq (by simpa using hae) e.open_target
      (hc _ hw'.continuousOn) (hc _ hcw) hy
    rw [ENNReal.ofReal_eq_ofReal_iff (hw'pos y hy).le (mul_pos (hρpos _) (hwpos y hy)).le] at h
    simp only [h, mul_div_cancel_right₀ _ (hwpos y hy).ne']
  -- Hence `ρ = (w' / w) ∘ e` is smooth on the chart source.
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ w' (e z) / w (e z)) e.source :=
    ((hw'.div hw fun y hy ↦ (hwpos y hy).ne').contMDiffOn.comp
      (contMDiffOn_of_mem_maximalAtlas he) fun z hz ↦ e.map_source hz)
  refine (hsm.congr fun z hz ↦ ?_).contMDiffAt (e.open_source.mem_nhds (mem_chart_source E x))
  have h := heq (e.map_source hz)
  simp only [e.left_inv hz] at h
  exact h

omit [OpensMeasurableSpace M] in
/-- **Comparison of smooth densities.** On a second countable smooth Hausdorff manifold, with `E`
finite-dimensional and `volume` an additive Haar measure, two measures with smooth positive
densities that are finite on compact sets differ by a smooth positive weight: `μ' = ρ μ`. -/
theorem HasSmoothPositiveDensity.exists_eq_withDensity [IsManifold 𝓘(ℝ, E) ∞ M]
    [(volume : Measure E).IsAddHaarMeasure] [BorelSpace M] [SecondCountableTopology M]
    {μ' : Measure M} [IsFiniteMeasureOnCompacts μ'] (hμ : HasSmoothPositiveDensity E μ)
    (hμ' : HasSmoothPositiveDensity E μ') :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      μ' = μ.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
  hμ.exists_eq_withDensity_of_forall_chartAt fun x ↦
    hμ'.exists_map_restrict_source_eq_withDensity (IsManifold.chart_mem_maximalAtlas x)

end Chart

end TauCeti
