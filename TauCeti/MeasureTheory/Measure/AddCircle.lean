/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize
public import TauCeti.Topology.Instances.AddCircle.Flow
public import TauCeti.Topology.Instances.AddCircle.GapAfter

import TauCeti.Algebra.Group.ZMultiples
import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
import TauCeti.MeasureTheory.Function.ToIntervalMod
import TauCeti.MeasureTheory.Integral.Lebesgue.Map

/-!
# Densities on the additive circle

For a map of circles induced by a measurable lift, `AddCircle.map_volume_eq_of_lift` computes
the pushforward of circle volume by applying the lift on any fundamental interval and projecting
to the target circle.

Reading an additive-circle point in the chart `[a, a + T)` is measurable
(`AddCircle.measurable_coe_equivIco`) and sends circle volume to restricted Lebesgue measure
(on `[a, a + T)` or the open interval `(a, a + T)`, `AddCircle.measurePreserving_coe_equivIco_Ioo`,
with inverse `AddCircle.measurePreserving_mk_Ioo`). For a
law with density relative to normalized Haar measure, the real chart density is the lifted density
divided by the period `T`. Composing the covering map with the chart `[b, b + T)` shows that
reduction modulo `T` into `[b, b + T)` sends Lebesgue measure on any interval `(a, a + T]` to
Lebesgue measure on `[b, b + T)` (`TauCeti.measurePreserving_toIcoMod_restrict_Ioc`); for `T = 1`
and `b = 0` this is the fractional part (`TauCeti.measurePreserving_fract_restrict_Ioc`). In
particular rotation of the circle `ℝ / ℤ`, read in the chart `[0, 1)`, preserves Lebesgue measure on
`[0, 1)` (`TauCeti.measurePreserving_fract_add_restrict_Ico`).

The covering map also preserves the volume of each set, measurable or not, that lies in one period
(`AddCircle.volume_image_coe`), so an arc of the circle has the length of the interval it lifts to.
In particular the open arc after a point `x` given by the interval `(0, AddCircle.gapAfter S x)` has
volume `AddCircle.gapAfter S x` (`AddCircle.volume_real_image_Ioo_gapAfter`).

These identities allow cdfs and quantiles of circular laws to be computed in a fixed
angle chart, with an explicit choice at the seam. Covering `ℝ` by translates of one chart also
shows that a set of the circle is null exactly when its preimage in `ℝ` is null
(`AddCircle.volume_preimage_coe_eq_zero_iff`).

In the other direction, reducing a real law with density `f` modulo `T` gives the circle law
whose density relative to circle volume is the periodization
`QuotientAddGroup.automorphize f`, which at a real point `x` is `∑ k : ℤ, f (x + k • T)`.
This is how wrapped laws on the circle obtain their densities.

Reading the circle in the symmetric chart `(-T/2, T/2]`, on which the distance to `0` is `|x|`,
also bounds the integral of a radial function `h ↦ g ‖h‖` by twice the integral of `g` over the
half line (`AddCircle.lintegral_comp_norm_le`). In the same way a function integrable for the
normalized Haar measure lifts to a function integrable on every closed period `[a, a + T]` of the
real line (`AddCircle.integrableOn_comp_coe_Icc`), as do its translates `t ↦ f (x + t)` and
`t ↦ f (x - t)` (`MeasureTheory.Integrable.integrableOn_comp_add_coe_Icc`,
`MeasureTheory.Integrable.integrableOn_comp_sub_coe_Icc`), and almost-everywhere properties lift
likewise (`AddCircle.ae_comp_coe_Icc`).

Mathlib's translation action of `ℝ` on `AddCircle T`, `t +ᵥ x = t + x` (`AddCircle.vadd_eq_add`),
is jointly measurable and preserves every additively left-invariant measure, such as circle
volume and the normalized Haar measure (`AddCircle.instVAddInvariantMeasureReal`). Likewise every
time-`t` map of the translation flow `x ↦ x + [t]` preserves every additively right-invariant
measure (`AddCircle.measurePreserving_translationFlow`). Over one period, the integral of a function
along an orbit of this flow is its integral over the circle
(`AddCircle.intervalIntegral_translationFlow_period`), so over `[0, t]` it differs from `t` times
the average by a bounded amount (`AddCircle.norm_intervalIntegral_translationFlow_sub_le`).

Multiplication by a nonzero integer on the circle preserves the lower integral of every function,
measurable or not (`AddCircle.lintegral_comp_zsmul`).

For the normalized Haar measure, the closed ball of radius `r ≥ 0` has mass `min T (2 * r) / T`
(`AddCircle.measureReal_haarAddCircle_closedBall`), and the Fourier mode `fourier n` has integral
`1` for `n = 0` and `0` otherwise (`AddCircle.integral_fourier_haarAddCircle`).

## References

`AddCircle.integrableOn_comp_coe_Icc` is adapted from the closed Tau Ceti PR #62527 by bjbraams
(<https://github.com/TauCetiProject/TauCeti/pull/62527>).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AddCircle

/-- Mathlib's translation action of `ℝ` on `AddCircle T` adds the image of `t` in the circle. -/
@[simp]
protected theorem vadd_eq_add {T : ℝ} (t : ℝ) (x : AddCircle T) :
    t +ᵥ x = (t : AddCircle T) + x :=
  QuotientAddGroup.induction_on x fun y ↦ by
    rw [AddAction.Quotient.vadd_coe, vadd_eq_add, QuotientAddGroup.mk_add]

/-- The translation action of `ℝ` on `AddCircle T` preserves every additively left-invariant
measure. -/
instance instVAddInvariantMeasureReal {T : ℝ} {μ : Measure (AddCircle T)}
    [μ.IsAddLeftInvariant] : VAddInvariantMeasure ℝ (AddCircle T) μ :=
  ⟨fun t s _ ↦ by
    simpa only [AddCircle.vadd_eq_add] using measure_preimage_add μ (t : AddCircle T) s⟩

/-- Every time-`t` map of the translation flow of `AddCircle T` preserves every additively
right-invariant measure, such as circle volume and the normalized Haar measure. -/
theorem measurePreserving_translationFlow {T : ℝ} (μ : Measure (AddCircle T))
    [μ.IsAddRightInvariant] (t : ℝ) : MeasurePreserving (translationFlow T t) μ μ := by
  rw [translationFlow_eq_add_right]
  exact measurePreserving_add_right μ _

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Compute the pushforward of circle volume along a map with a measurable lift `F` by
pushing Lebesgue measure on `(a, a + T]` along `F` and projecting to the target circle.
The target period can be arbitrary. -/
theorem map_volume_eq_of_lift {q : ℝ} {φ : AddCircle T → AddCircle q} {F : ℝ → ℝ}
    (hF : Measurable F) (hφ : ∀ x : ℝ, φ x = F x) (a : ℝ) :
    (volume : Measure (AddCircle T)).map φ =
      ((volume.restrict (Ioc a (a + T))).map F).map ((↑) : ℝ → AddCircle q) := by
  have he : φ ∘ ((↑) : ℝ → AddCircle T) = ((↑) : ℝ → AddCircle q) ∘ F := funext hφ
  have hm : Measurable φ :=
    measurable_from_quotient.2 (he.symm ▸ AddCircle.measurable_mk'.comp hF)
  rw [← (AddCircle.measurePreserving_mk T a).map_eq, Measure.map_map hm AddCircle.measurable_mk',
    Measure.map_map AddCircle.measurable_mk' hF, he]

/-- The covering map `ℝ → AddCircle T` preserves the volume of every set, measurable or not, lying
in an interval `(a, a + T]` of one period. In particular the arc of the circle covered by an
interval shorter than the period has the length of that interval. -/
theorem volume_image_coe {a : ℝ} {s : Set ℝ} (hsub : s ⊆ Ioc a (a + T)) :
    volume (((↑) : ℝ → AddCircle T) '' s) = volume s := by
  -- `measurableEquivIoc T a` has underlying equivalence `equivIoc T a`
  have hemb : MeasurableEmbedding (equivIoc T a) := (measurableEquivIoc T a).measurableEmbedding
  have hval : Subtype.val '' (Subtype.val ⁻¹' s : Set (Ioc a (a + T))) = s := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  -- the inverse of `equivIoc` is the quotient map
  have himage : ((↑) : ℝ → AddCircle T) '' s = equivIoc T a ⁻¹' (Subtype.val ⁻¹' s) := by
    rw [← Equiv.image_symm_eq_preimage]
    nth_rw 1 [← hval]
    exact image_image _ _ _
  rw [himage, (measurePreserving_equivIoc (T := T) (a := a)).measure_preimage_emb hemb,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply, hval]

/-- The open arc after a point `x` of the circle, the image of `(0, gapAfter S x)` under
`t ↦ x + t`, has volume `gapAfter S x`. For empty `S` both sides are `0`. -/
theorem volume_real_image_Ioo_gapAfter (S : Set (AddCircle T)) (x : AddCircle T) :
    volume.real ((fun t : ℝ ↦ x + (t : AddCircle T)) '' Ioo 0 (gapAfter S x)) = gapAfter S x := by
  have hsub : Ioo 0 (gapAfter S x) ⊆ Ioc 0 (0 + T) := fun t ht ↦
    ⟨ht.1, by simpa using ht.2.le.trans (gapAfter_le_period S x)⟩
  rw [← image_image (x + ·) ((↑) : ℝ → AddCircle T), image_add_left, measureReal_def,
    measure_preimage_add, volume_image_coe hsub, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (gapAfter_nonneg S x)]

/-- Multiplication by a nonzero integer on the circle `ℝ / Tℤ` preserves the lower integral of
every function, measurable or not. -/
theorem lintegral_comp_zsmul (g : AddCircle T → ℝ≥0∞) {n : ℤ} (hn : n ≠ 0) :
    ∫⁻ y : AddCircle T, g (n • y) = ∫⁻ y : AddCircle T, g y :=
  (Measure.measurePreserving_zsmul volume hn).lintegral_comp_of_standardBorel g

/-- The normalized Haar measure of a closed ball of radius `r ≥ 0` in `AddCircle T`. -/
theorem measureReal_haarAddCircle_closedBall (x : AddCircle T) {r : ℝ} (hr : 0 ≤ r) :
    (haarAddCircle (T := T)).real (Metric.closedBall x r) = min T (2 * r) / T := by
  have hT₀ : 0 < T := hT.out
  have h : (volume : Measure (AddCircle T)).real (Metric.closedBall x r) = min T (2 * r) := by
    rw [measureReal_def, volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  rw [volume_eq_smul_haarAddCircle, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hT₀.le] at h
  rw [← h, mul_div_cancel_left₀ _ hT₀.ne']

section OrbitIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over one period, the integral of a function along an orbit of the translation flow is its
integral over the circle. -/
theorem intervalIntegral_translationFlow_period (f : AddCircle T → E) (x : AddCircle T) :
    ∫ s in (0 : ℝ)..T, f (translationFlow T s x) = ∫ y, f y := by
  have h := AddCircle.intervalIntegral_preimage T 0 fun b ↦ f (x + b)
  rw [zero_add, integral_add_left_eq_self] at h
  simpa only [translationFlow_apply] using h

/-- The integral of a continuous function `f` along an orbit piece of length `t` of the translation
flow differs from `t` times the average of `f` by at most `2 * T * ‖f‖`. -/
theorem norm_intervalIntegral_translationFlow_sub_le [CompleteSpace E] (f : C(AddCircle T, E))
    (x : AddCircle T) (t : ℝ) :
    ‖(∫ s in (0 : ℝ)..t, f (translationFlow T s x)) - t • T⁻¹ • ∫ y, f y‖ ≤ 2 * T * ‖f‖ := by
  have hint (a b : ℝ) : IntervalIntegrable (fun s ↦ f (translationFlow T s x)) volume a b :=
    (f.continuous.comp' ((translationFlow T).continuous continuous_id'
      continuous_const)).intervalIntegrable a b
  have h := TauCeti.PeriodicAveraging.norm_primitive_le hT.out
    (fun s ↦ by simp only [translationFlow_add_period]) (hint 0 T)
    (fun s ↦ f.norm_coe_le_norm _) t
  rwa [TauCeti.PeriodicAveraging.primitive_def,
    intervalIntegral.integral_sub (hint 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, TauCeti.PeriodicAveraging.mean_eq_smul_integral,
    intervalIntegral_translationFlow_period] at h

end OrbitIntegral

/-- The integral of the Fourier mode `fourier n` for the normalized Haar measure is `1` for
`n = 0` and `0` otherwise. -/
theorem integral_fourier_haarAddCircle (n : ℤ) :
    ∫ x, fourier n x ∂(haarAddCircle (T := T)) = if n = 0 then 1 else 0 := by
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm] using
    congrFun (fourierCoeff_fourier (T := T) n) 0

/-- The representative in `[a, a + T)` of a point of the circle depends measurably on the point. -/
@[fun_prop]
theorem measurable_coe_equivIco (a : ℝ) :
    Measurable fun θ : AddCircle T ↦ (equivIco T a θ : ℝ) :=
  measurable_subtypeVal.comp (measurableEquivIco T a).measurable

/-- Reading a circle point in `[a, a + T)` sends circle volume to Lebesgue measure
restricted to that interval. -/
theorem map_coe_equivIco_volume (a : ℝ) :
    (volume : Measure (AddCircle T)).map (fun θ ↦ (equivIco T a θ : ℝ)) =
      volume.restrict (Ico a (a + T)) := by
  have hproj : (volume.restrict (Ico a (a + T))).map ((↑) : ℝ → AddCircle T) = volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (AddCircle.measurePreserving_mk T a).map_eq
  rw [← hproj, Measure.map_map (measurable_coe_equivIco a) AddCircle.measurable_mk']
  convert (Measure.map_id (μ := volume.restrict (Ico a (a + T)))) using 1
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact equivIco_coe_of_mem hx

/-- The covering map `ℝ → AddCircle T` carries Lebesgue measure on the open fundamental interval
`(a, a + T)` to circle volume. -/
theorem measurePreserving_mk_Ioo (a : ℝ) :
    MeasurePreserving ((↑) : ℝ → AddCircle T) (volume.restrict (Ioo a (a + T))) volume := by
  refine ⟨AddCircle.measurable_mk', ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk T a).map_eq

/-- Reading a circle point in `[a, a + T)` carries circle volume to Lebesgue measure restricted
to the open interval `(a, a + T)`. -/
theorem measurePreserving_coe_equivIco_Ioo (a : ℝ) :
    MeasurePreserving (fun θ : AddCircle T ↦ (equivIco T a θ : ℝ))
      volume (volume.restrict (Ioo a (a + T))) :=
  ⟨measurable_coe_equivIco a,
    (map_coe_equivIco_volume a).trans (Measure.restrict_congr_set Ioo_ae_eq_Ico.symm)⟩

/-- **Reduction modulo `T` is measure preserving** from any half-open interval `(a, a + T]` of
length `T`, with Lebesgue measure, onto `[b, b + T)`: it factors through the covering map
`ℝ → AddCircle T`, which sends `(a, a + T]` to circle volume, followed by the chart
`[b, b + T)`. -/
theorem _root_.TauCeti.measurePreserving_toIcoMod_restrict_Ioc (a b : ℝ) :
    MeasurePreserving (toIcoMod hT.out b) (volume.restrict (Ioc a (a + T)))
      (volume.restrict (Ico b (b + T))) := by
  have hmod : toIcoMod hT.out b =
      (fun θ : AddCircle T ↦ (equivIco T b θ : ℝ)) ∘ ((↑) : ℝ → AddCircle T) :=
    rfl
  refine ⟨TauCeti.measurable_toIcoMod hT.out b, ?_⟩
  rw [hmod, ← Measure.map_map (measurable_coe_equivIco b) AddCircle.measurable_mk',
    (AddCircle.measurePreserving_mk T a).map_eq, map_coe_equivIco_volume]

/-- **The fractional part is measure preserving** from any half-open interval `(a, a + 1]` of
length one, with Lebesgue measure, onto `[0, 1)`: the case `T = 1`, `b = 0` of
`TauCeti.measurePreserving_toIcoMod_restrict_Ioc`. -/
theorem _root_.TauCeti.measurePreserving_fract_restrict_Ioc (a : ℝ) :
    MeasurePreserving Int.fract (volume.restrict (Ioc a (a + 1))) (volume.restrict (Ico 0 1)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := TauCeti.measurePreserving_toIcoMod_restrict_Ioc (T := 1) a 0
  rwa [zero_add, funext (toIcoMod_zero_one (α := ℝ))] at h

/-- **Rotation of `[0, 1)` is measure preserving**: rotation of the circle `ℝ / ℤ`, read in the
chart `[0, 1)`, by any real `s`, `t ↦ fract (t + s)`, preserves Lebesgue measure on `[0, 1)`. -/
theorem _root_.TauCeti.measurePreserving_fract_add_restrict_Ico (s : ℝ) :
    MeasurePreserving (fun t ↦ Int.fract (t + s)) (volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h := (measurePreserving_add_right volume s).restrict_preimage
    (measurableSet_Ioc (a := s) (b := s + 1))
  rw [preimage_add_const_Ioc, sub_self, add_sub_cancel_left,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact (TauCeti.measurePreserving_fract_restrict_Ioc s).comp h

/-- A set of the additive circle is null exactly when its preimage in `ℝ` is null. -/
theorem volume_preimage_coe_eq_zero_iff {s : Set (AddCircle T)} :
    volume (((↑) : ℝ → AddCircle T) ⁻¹' s) = 0 ↔ volume s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `s` is the image of its lift to one period, which has the same volume
    rw [← inter_univ s, ← coe_image_Ioc_eq T 0, ← image_preimage_inter,
      volume_image_coe inter_subset_right]
    exact measure_mono_null inter_subset_left h
  · -- cover by a measurable null set, then use that the intervals `(k • T, k • T + T]` cover `ℝ`
    have hs : MeasurableSet (toMeasurable volume s) := measurableSet_toMeasurable _ _
    have ht : volume (toMeasurable volume s) = 0 := by rwa [measure_toMeasurable]
    refine measure_mono_null (Set.preimage_mono (subset_toMeasurable volume s)) ?_
    refine measure_mono_null (t := ⋃ k : ℤ, ((↑) : ℝ → AddCircle T) ⁻¹' toMeasurable volume s ∩
        Ioc (k • T) (k • T + T)) (fun x hx ↦ ?_) (measure_iUnion_null fun k ↦ ?_)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_Ioc_zsmul hT.out).symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨k, hx, by rwa [← add_one_zsmul]⟩
    · rw [← Measure.restrict_apply' measurableSet_Ioc,
        (AddCircle.measurePreserving_mk T (k • T)).measure_preimage hs.nullMeasurableSet, ht]

/-- The real density in `[a, a + T)` of a Haar-weighted circle law is its lifted Haar
density divided by `T`. -/
theorem map_coe_equivIco_withDensity_haarAddCircle (a : ℝ) {f : AddCircle T → ℝ≥0∞} :
    (haarAddCircle.withDensity f).map (fun θ ↦ (equivIco T a θ : ℝ)) =
      (volume.restrict (Ico a (a + T))).withDensity
        (fun x : ℝ ↦ (ENNReal.ofReal T)⁻¹ * f x) := by
  have hemb : MeasurableEmbedding fun θ : AddCircle T ↦ (equivIco T a θ : ℝ) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (measurableEquivIco T a).measurableEmbedding
  have hvol : (haarAddCircle : Measure (AddCircle T)) =
      (ENNReal.ofReal T)⁻¹ • volume := by
    rw [volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT.out).ne'
        ENNReal.ofReal_ne_top, one_smul]
  have hf : f = (fun x : ℝ ↦ f x) ∘ fun θ : AddCircle T ↦ (equivIco T a θ : ℝ) :=
    funext fun θ ↦ by simp [coe_equivIco]
  have key := hemb.map_withDensity_comp (μ := (volume : Measure (AddCircle T))) fun x : ℝ ↦ f x
  rw [← hf, map_coe_equivIco_volume] at key
  rw [hvol, withDensity_smul_measure, Measure.map_smul, key,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (by simpa using hT.out))]
  · rfl
  · exact hemb.measurable.aemeasurable

section Periodization

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M]

/-- The periodization of a function on `ℝ`, evaluated at a real point, is the sum of the
function over the translates of that point by multiples of the period. -/
theorem automorphize_coe (f : ℝ → M) (x : ℝ) :
    QuotientAddGroup.automorphize f (x : AddCircle T) = ∑' k : ℤ, f (x + k • T) := by
  rw [QuotientAddGroup.automorphize_mk, ← (TauCeti.intEquivOpZMultiples
    (not_isOfFinAddOrder_of_isAddTorsionFree hT.out.ne')).tsum_eq]
  simp

/-- Reducing a real law with density `f` modulo `T` gives the circle law whose density
relative to circle volume is the periodization of `f`.

The proof is the unfolding argument of `QuotientAddGroup.integral_eq_integral_automorphize`,
carried out for lower integrals of `ℝ≥0∞`-valued functions so that no integrability hypothesis
is needed. -/
theorem map_coe_withDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map ((↑) : ℝ → AddCircle T) =
      volume.withDensity (QuotientAddGroup.automorphize f) := by
  ext A hA
  have hA' : MeasurableSet (((↑) : ℝ → AddCircle T) ⁻¹' A) := AddCircle.measurable_mk' hA
  have hmeas (γ : (AddSubgroup.zmultiples T).op) :
      AEMeasurable (fun x ↦ (((↑) : ℝ → AddCircle T) ⁻¹' A).indicator f (γ +ᵥ x))
        (volume.restrict (Ioc 0 (0 + T))) :=
    ((hf.indicator hA').comp (measurable_const_vadd γ)).aemeasurable
  rw [Measure.map_apply AddCircle.measurable_mk' hA, withDensity_apply _ hA',
    withDensity_apply _ hA, ← lintegral_indicator hA', ← lintegral_indicator hA,
    ← AddCircle.lintegral_preimage (T := T) 0]
  refine ((isAddFundamentalDomain_Ioc' hT.out 0).lintegral_eq_tsum'' _).trans ?_
  rw [← lintegral_tsum hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  have hx (γ : (AddSubgroup.zmultiples T).op) : ((γ +ᵥ x : ℝ) : AddCircle T) = x :=
    QuotientAddGroup.mk_add_of_mem x γ.property
  by_cases h : (x : AddCircle T) ∈ A
  · simp [indicator, hx, h, QuotientAddGroup.automorphize_mk]
  · simp [indicator, hx, h]

end Periodization

/-- A radial function on the circle integrates to at most twice its integral over the half line:
`∫⁻ h, g ‖h‖ ≤ 2 ∫⁻ t in (0, ∞), g t`. -/
theorem lintegral_comp_norm_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ h : AddCircle T, g ‖h‖ ≤ 2 * ∫⁻ t in Ioi 0, g t := by
  have hT0 := hT.out
  rw [← AddCircle.lintegral_preimage T (-(T / 2))]
  calc ∫⁻ x in Ioc (-(T / 2)) (-(T / 2) + T), g ‖((x : ℝ) : AddCircle T)‖
      = ∫⁻ x in Ioc (-(T / 2)) (-(T / 2) + T), g |x| := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [(norm_coe_eq_abs_iff (p := T) hT0.ne').2]
        rw [abs_of_pos hT0, abs_le]
        constructor <;> linarith [hx.1, hx.2]
    _ ≤ ∫⁻ x, g |x| := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ((Ici 0).indicator g x + (Ici 0).indicator g (-x)) := by
        refine lintegral_mono fun x ↦ ?_
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx, indicator_of_mem (mem_Ici.2 hx)]
          exact le_self_add
        · rw [abs_of_neg hx, indicator_of_mem (mem_Ici.2 (neg_nonneg.2 hx.le))]
          exact le_add_self
    _ = 2 * ∫⁻ t in Ioi 0, g t := by
        rw [lintegral_add_left (hg.indicator measurableSet_Ici),
          lintegral_neg_eq_self fun x ↦ (Ici 0).indicator g x,
          lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici, two_mul]

/-- A function integrable for the normalized Haar measure of `AddCircle T` lifts to a function
integrable on every closed period `[a, a + T]` of the real line: the covering map is measure
preserving from `(a, a + T]` to the circle, and the endpoint `a` is a null set. -/
theorem integrableOn_comp_coe_Icc {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f t) (Icc a (a + T)) := by
  have hv : Integrable f := by
    rw [volume_eq_smul_haarAddCircle]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact ((AddCircle.measurePreserving_mk T a).integrable_comp hv.aestronglyMeasurable).2 hv

/-- A function integrable for the normalized Haar measure of `AddCircle T` lifts after left
translation `t ↦ f (x + t)` to a function integrable on every closed period `[a, b]`
(`b = a + T`) of the real line. -/
theorem _root_.MeasureTheory.Integrable.integrableOn_comp_add_coe_Icc {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) {a b : ℝ} (hab : b = a + T) :
    IntegrableOn (fun t : ℝ ↦ f (x + t)) (Icc a b) :=
  hab ▸ AddCircle.integrableOn_comp_coe_Icc (hf.comp_add_left x) a

/-- A function integrable for the normalized Haar measure of `AddCircle T` lifts after
reflection-translation `t ↦ f (x - t)` to a function integrable on every closed period `[a, b]`
(`b = a + T`) of the real line. -/
theorem _root_.MeasureTheory.Integrable.integrableOn_comp_sub_coe_Icc {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) {a b : ℝ} (hab : b = a + T) :
    IntegrableOn (fun t : ℝ ↦ f (x - t)) (Icc a b) :=
  hab ▸ AddCircle.integrableOn_comp_coe_Icc (hf.comp_sub_left x) a

/-- A property that holds almost everywhere on `AddCircle T` for the normalized Haar measure holds
at the image of almost every point of each closed period `[a, a + T]` of the real line. -/
theorem ae_comp_coe_Icc {p : AddCircle T → Prop} (hp : ∀ᵐ x ∂haarAddCircle, p x) (a : ℝ) :
    ∀ᵐ t : ℝ ∂volume.restrict (Icc a (a + T)), p t := by
  have hv : ∀ᵐ x : AddCircle T, p x := by
    rw [volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure hp _
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (AddCircle.measurePreserving_mk T a).quasiMeasurePreserving.ae hv

end AddCircle
