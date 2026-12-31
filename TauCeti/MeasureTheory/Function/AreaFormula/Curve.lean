/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
public import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The area formula for curves

This file specializes the area formula with multiplicity to maps from a real interval. For a
curve Lipschitz on a compact interval, the integral of a weight against its speed is the
one-dimensional Hausdorff integral of the weight summed over each fiber, including infinite
fibers. For the constant weight one, the speed integrates to the length, and the formula becomes
the Lipschitz case of the Banach indicatrix formula `ContinuousOn.eVariationOn_eq_lintegral_encard`,
which holds for every continuous curve in an extended metric space.

When the curve is injective on the open interval `(a, b)` — covering both injective arcs and
simple closed curves — pushing forward the speed-weighted interval measure `(‖deriv γ ·‖ₑ) dt` on
`[a, b]` along `γ` yields `μHE[1].restrict (γ '' Icc a b)`
(`LipschitzOnWith.map_withDensity_enorm_deriv_eq_euclideanHausdorffMeasure_restrict`). For a curve
of constant speed `l`, this becomes
`(l : ℝ≥0∞) • (volume.restrict (Icc a b)).map γ = μHE[1].restrict (γ '' Icc a b)`
(`HasConstantSpeedOnWith.smul_map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict`). For a
unit-speed curve `HasUnitSpeedOn γ (Icc a b)`, Lebesgue measure on `[a, b]` (or on `(a, b)` via
`domRestrict`) pushes forward directly to `μHE[1]` on the trace
(`HasUnitSpeedOn.map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict`,
`HasUnitSpeedOn.map_domRestrict_Ioo_eq_euclideanHausdorffMeasure_restrict`), identifying lower
Lebesgue integrals (`HasUnitSpeedOn.setLIntegral_euclideanHausdorffMeasure_image_eq`), Bochner
integrability (`HasUnitSpeedOn.integrableOn_image_euclideanHausdorffMeasure_iff`), and Bochner
integrals (`HasUnitSpeedOn.setIntegral_euclideanHausdorffMeasure_image_eq`) over `γ '' Icc a b`
with parameter integrals over `[a, b]`.

The curve need only be Lipschitz on the parameter interval `[a, b]`; no global Lipschitz condition
or injectivity at the endpoints is assumed.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, Section 3.3 (the area formula for Lipschitz maps).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Away from the endpoint values, a curve injective on the interior visits each point
of its trace exactly once. -/
private theorem Set.InjOn.ae_encard_fiber_eq_indicator {V : Type*} [EMetricSpace V]
    [MeasurableSpace V] [BorelSpace V] {γ : ℝ → V} {a b : ℝ} (hinj : InjOn γ (Ioo a b)) :
    (fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞)) =ᵐ[μHE[1]] (γ '' Icc a b).indicator 1 := by
  rw [Measure.euclideanHausdorffMeasure_one]
  have := Measure.nullSingletonClass_hausdorff V zero_lt_one
  filter_upwards [μH[1].ae_ne (γ a), μH[1].ae_ne (γ b)] with y ha hb
  have hf : InjOn γ (Icc a b ∩ γ ⁻¹' {y}) := by
    apply hinj.mono
    rintro t ⟨ht, hty⟩
    rw [mem_preimage, mem_singleton_iff] at hty
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
    · exact ha hty.symm
    · exact hb hty.symm
  rw [← hf.encard_image, image_inter_preimage]
  by_cases hy : y ∈ γ '' Icc a b <;> simp [hy]

namespace LipschitzOnWith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : ℝ≥0} {γ : ℝ → V} {a b : ℝ}

/-- The weighted area formula for a curve Lipschitz on a compact interval. The weight is attached
to the parameter, and the right-hand side sums it over every fiber, including infinite fibers. -/
theorem lintegral_enorm_deriv_mul_eq_lintegral_tsum (hγ : LipschitzOnWith K γ (Icc a b))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ * g t =
      ∫⁻ y, ∑' t : ↥(Icc a b ∩ γ ⁻¹' {y}), g t ∂μHE[1] := by
  obtain ⟨f, hf, hfeq⟩ := hγ.extend_finite_dimension
  have harea := hf.lintegral_normDet_fderiv_mul_eq_lintegral_tsum
    (nullMeasurableSet_Icc : NullMeasurableSet (Icc a b) volume) hg
  rw [Module.finrank_self] at harea
  have hsets (y : V) : Icc a b ∩ f ⁻¹' {y} = Icc a b ∩ γ ⁻¹' {y} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun ht ↦ by rw [hfeq ht]
  have hfibers (y : V) :
      (∑' t : ↥(Icc a b ∩ f ⁻¹' {y}), g t) =
        ∑' t : ↥(Icc a b ∩ γ ⁻¹' {y}), g t := by
    rw [hsets y]
  calc
    (∫⁻ t in Icc a b, ‖deriv γ t‖ₑ * g t) =
        ∫⁻ t in Icc a b, ENNReal.ofReal (fderiv ℝ f t).normDet * g t := by
      apply setLIntegral_congr_fun_ae measurableSet_Icc
      filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
      have ht' : t ∈ Ioo a b :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
      have heq : f =ᶠ[nhds t] γ := by
        filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with x hx
        exact (hfeq hx).symm
      rw [heq.fderiv_eq, LinearMap.normDet_eq_norm_apply_one]
      rw [ofReal_norm, ContinuousLinearMap.coe_coe, fderiv_apply_one_eq_deriv]
    _ = ∫⁻ y, ∑' t : ↥(Icc a b ∩ f ⁻¹' {y}), g t ∂μHE[1] := harea
    _ = _ := lintegral_congr hfibers

/-- A Lipschitz curve pushes the speed-weighted interval measure forward to one-dimensional
Hausdorff measure weighted by the number of visits to each point. -/
theorem map_withDensity_enorm_deriv_eq_withDensity_encard (hγ : LipschitzOnWith K γ (Icc a b)) :
    ((volume.restrict (Icc a b)).withDensity fun t ↦ ‖deriv γ t‖ₑ).map γ =
      μHE[1].withDensity fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) := by
  obtain ⟨g, hg, he⟩ := hγ.extend_finite_dimension
  have heq : γ =ᵐ[volume.restrict (Icc a b)] g := ae_restrict_of_forall_mem measurableSet_Icc he
  rw [Measure.map_congr (heq.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)]
  refine Measure.ext fun S hS ↦ ?_
  let w := S.indicator (1 : V → ℝ≥0∞)
  have hw : Measurable w := measurable_one.indicator hS
  have hcomp : Measurable (fun t ↦ w (g t)) := hw.comp hg.continuous.measurable
  rw [← lintegral_indicator_one hS, lintegral_map hw hg.continuous.measurable,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_deriv γ).eNorm hcomp]
  refine (hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum hcomp).trans ?_
  apply lintegral_congr
  intro y
  have hty (t : ↥(Icc a b ∩ γ ⁻¹' {y})) : g t = y :=
    (he t.property.1).symm.trans t.property.2
  simp only [hty, ENNReal.tsum_set_const]
  by_cases hy : y ∈ S <;> simp [w, hy]

/-- For a Lipschitz curve on `[a, b]` injective on `(a, b)` (such as an injective arc or a simple
closed curve), pushing forward the speed-weighted measure `(‖deriv γ ·‖ₑ) dt` on `[a, b]` along `γ`
yields `μHE[1]` restricted to `γ '' Icc a b`. -/
theorem map_withDensity_enorm_deriv_eq_euclideanHausdorffMeasure_restrict
    (hγ : LipschitzOnWith K γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    ((volume.restrict (Icc a b)).withDensity fun t => ‖deriv γ t‖ₑ).map γ =
      μHE[1].restrict (γ '' Icc a b) := by
  rw [hγ.map_withDensity_enorm_deriv_eq_withDensity_encard,
    withDensity_congr_ae hinj.ae_encard_fiber_eq_indicator,
    withDensity_indicator_one (isCompact_Icc.image_of_continuousOn hγ.continuousOn).measurableSet]

end LipschitzOnWith

namespace HasConstantSpeedOnWith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {l : ℝ≥0} {γ : ℝ → V} {a b : ℝ}

/-- For a curve of constant speed `l`, the pushforward of Lebesgue measure scaled by `l`
is one-dimensional Hausdorff measure weighted by the number of visits to each point. -/
theorem smul_map_restrict_Icc_eq_withDensity_encard (hγ : HasConstantSpeedOnWith γ (Icc a b) l) :
    (l : ℝ≥0∞) • (volume.restrict (Icc a b)).map γ =
      μHE[1].withDensity fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  have hγu : HasConstantSpeedOnWith γ (uIcc a b) l := by rwa [uIcc_of_le hab]
  rw [← hγ.lipschitzOnWith.map_withDensity_enorm_deriv_eq_withDensity_encard,
    ← Measure.map_smul _ (hγ.lipschitzOnWith.continuousOn.aemeasurable measurableSet_Icc)]
  congr 1
  have hae : (fun t => ‖deriv γ t‖ₑ) =ᵐ[volume.restrict (Icc a b)] fun _ => (l : ℝ≥0∞) := by
    have hnorm := hγu.ae_norm_deriv_eq
    rw [uIcc_of_le hab] at hnorm
    filter_upwards [hnorm] with t ht
    rw [← ofReal_norm, ht.2, ENNReal.ofReal_coe_nnreal]
  rw [withDensity_congr_ae hae, withDensity_const]

/-- For a curve of constant speed `l` on `[a, b]` injective on `(a, b)`, `l` times the pushforward
of Lebesgue measure on `[a, b]` equals `μHE[1]` restricted to `γ '' Icc a b`. -/
theorem smul_map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict
    (hγ : HasConstantSpeedOnWith γ (Icc a b) l) (hinj : InjOn γ (Ioo a b)) :
    (l : ℝ≥0∞) • (volume.restrict (Icc a b)).map γ = μHE[1].restrict (γ '' Icc a b) := by
  rw [hγ.smul_map_restrict_Icc_eq_withDensity_encard,
    withDensity_congr_ae hinj.ae_encard_fiber_eq_indicator,
    withDensity_indicator_one
      (isCompact_Icc.image_of_continuousOn hγ.lipschitzOnWith.continuousOn).measurableSet]

end HasConstantSpeedOnWith

namespace HasUnitSpeedOn

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
  {γ : ℝ → V} {a b : ℝ}

/-- A unit-speed curve pushes Lebesgue measure forward to one-dimensional Hausdorff
measure weighted by the number of visits to each point. -/
theorem map_restrict_Icc_eq_withDensity_encard (hγ : HasUnitSpeedOn γ (Icc a b)) :
    (volume.restrict (Icc a b)).map γ =
      μHE[1].withDensity fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) := by
  simpa using hγ.smul_map_restrict_Icc_eq_withDensity_encard

/-- Integrating an arbitrary nonnegative density along a unit-speed curve counts every
traversal, with an infinite fibre counted by infinity. -/
theorem setLIntegral_eq_lintegral_encard_mul (hγ : HasUnitSpeedOn γ (Icc a b)) (f : V → ℝ≥0∞) :
    (∫⁻ t in Icc a b, f (γ t)) =
      ∫⁻ y, ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) * f y ∂μHE[1] := by
  let n := fun y ↦ ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞)
  have hc := hγ.lipschitzOnWith.continuousOn
  have hn : Measurable n := by
    have hm := (continuousOn_iff_continuous_domRestrict.mp hc).measurable_toENNReal_encard_fiber
    simpa only [n, domRestrict_eq, preimage_comp, ← Subtype.image_preimage_val,
      Subtype.val_injective.injOn.encard_image] using hm
  have hfin : ∫⁻ y, n y ∂μHE[1] ≠ ∞ := by
    rw [← isFiniteMeasure_withDensity_iff, ← hγ.map_restrict_Icc_eq_withDensity_encard]
    infer_instance
  have hm := hc.aemeasurable (μ := volume) measurableSet_Icc
  refine (hm.lintegral_comp_of_standardBorel rfl f).trans ?_
  rw [hγ.map_restrict_Icc_eq_withDensity_encard]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hn (ae_lt_top hn hfin) f

/-- For a unit-speed curve on `[a, b]` injective on `(a, b)`, the pushforward of Lebesgue measure
on `[a, b]` along `γ` is `μHE[1]` restricted to `γ '' Icc a b`. -/
theorem map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict
    (hγ : HasUnitSpeedOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    (volume.restrict (Icc a b)).map γ = μHE[1].restrict (γ '' Icc a b) := by
  simpa using hγ.smul_map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict hinj

/-- Pushing forward Lebesgue measure on `Ioo a b` along `(Ioo a b).domRestrict γ` recovers
`μHE[1].restrict (γ '' Icc a b)` for a unit-speed curve injective on `(a, b)`. -/
theorem map_domRestrict_Ioo_eq_euclideanHausdorffMeasure_restrict
    (hγ : HasUnitSpeedOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    Measure.map ((Ioo a b).domRestrict γ) (volume.comap ((↑) : Ioo a b → ℝ)) =
      μHE[1].restrict (γ '' Icc a b) := by
  have haem : AEMeasurable γ (volume.restrict (Ioo a b)) :=
    (hγ.lipschitzOnWith.continuousOn.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  rw [Measure.map_domRestrict_comap_subtypeVal volume measurableSet_Ioo haem,
    Measure.restrict_congr_set Ioo_ae_eq_Icc,
    hγ.map_restrict_Icc_eq_euclideanHausdorffMeasure_restrict hinj]

/-- **Lebesgue line-integral transport along a unit-speed curve.** For a unit-speed curve on
`[a, b]` injective on `(a, b)` and any function `f : V → ℝ≥0∞` (not assumed measurable), the lower
Lebesgue `μHE[1]`-integral of `f` over `γ '' Icc a b` equals `∫⁻ t in Icc a b, f (γ t)`. -/
theorem setLIntegral_euclideanHausdorffMeasure_image_eq
    (hγ : HasUnitSpeedOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) (f : V → ℝ≥0∞) :
    ∫⁻ y in γ '' Icc a b, f y ∂μHE[1] = ∫⁻ t in Icc a b, f (γ t) := by
  have he := ContinuousOn.measurableEmbedding measurableSet_Ioo
    (hγ.lipschitzOnWith.continuousOn.mono Ioo_subset_Icc_self) hinj
  have hc := MeasurableEmbedding.subtypeVal (measurableSet_Ioo (a := a) (b := b))
  rw [← hγ.map_domRestrict_Ioo_eq_euclideanHausdorffMeasure_restrict hinj, he.lintegral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := f)]
  rw [← hc.lintegral_map, map_comap_subtypeVal measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- **Bochner line-integrability along a unit-speed curve.** For a unit-speed curve on `[a, b]`
injective on `(a, b)` and any `f : V → F`, `f` is `μHE[1]`-integrable on `γ '' Icc a b` if and only
if `t ↦ f (γ t)` is Lebesgue integrable on `Icc a b`. -/
theorem integrableOn_image_euclideanHausdorffMeasure_iff
    (hγ : HasUnitSpeedOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) (f : V → F) :
    IntegrableOn f (γ '' Icc a b) μHE[1] ↔ IntegrableOn (fun t => f (γ t)) (Icc a b) := by
  have he := ContinuousOn.measurableEmbedding measurableSet_Ioo
    (hγ.lipschitzOnWith.continuousOn.mono Ioo_subset_Icc_self) hinj
  have hc := MeasurableEmbedding.subtypeVal (measurableSet_Ioo (a := a) (b := b))
  rw [IntegrableOn, ← hγ.map_domRestrict_Ioo_eq_euclideanHausdorffMeasure_restrict hinj,
    he.integrable_map_iff]
  simp only [domRestrict_eq, ← Function.comp_assoc]
  rw [← hc.integrable_map_iff, map_comap_subtypeVal measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rfl

/-- **Bochner line-integral transport along a unit-speed curve.** For a unit-speed curve on `[a, b]`
injective on `(a, b)` and any `f : V → F`, the `μHE[1]`-integral of `f` over `γ '' Icc a b` equals
`∫ t in Icc a b, f (γ t)`. -/
theorem setIntegral_euclideanHausdorffMeasure_image_eq [NormedSpace ℝ F]
    (hγ : HasUnitSpeedOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) (f : V → F) :
    ∫ y in γ '' Icc a b, f y ∂μHE[1] = ∫ t in Icc a b, f (γ t) := by
  have he := ContinuousOn.measurableEmbedding measurableSet_Ioo
    (hγ.lipschitzOnWith.continuousOn.mono Ioo_subset_Icc_self) hinj
  have hc := MeasurableEmbedding.subtypeVal (measurableSet_Ioo (a := a) (b := b))
  rw [← hγ.map_domRestrict_Ioo_eq_euclideanHausdorffMeasure_restrict hinj, he.integral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := f)]
  rw [← hc.integral_map, map_comap_subtypeVal measurableSet_Ioo,
    integral_Icc_eq_integral_Ioo]

end HasUnitSpeedOn
