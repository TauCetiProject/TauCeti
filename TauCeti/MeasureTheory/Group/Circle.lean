/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Topology.Covering.Countable

/-!
# Measures on the circle

This file defines the measure on `Circle` obtained from a nonnegative density on the unit circle
with respect to normalized arc length. For a circle-integrable density it is finite, and for a
measurable nonnegative density its integral is identified with Mathlib's `Real.circleAverage`.
The file also defines the unnormalized arclength measure `circleArcLength`, the image of `volume`
on `AddCircle (2π)` under `AddCircle.homeomorphCircle'`, of total mass `2π`, and its normalisation
`normalizedCircleArcLength` of total mass one.

## Main definitions and results

* `TauCeti.circleDensityMeasure`: normalized arc length weighted by a density.
* `TauCeti.nullSingletonClass_circleDensityMeasure`: every such measure vanishes on singletons.
* `TauCeti.isFiniteMeasure_circleDensityMeasure`: a circle-integrable density gives a finite
  measure.
* `TauCeti.integral_map_circleExp_of_restrict_Ioc`: integration against the pushforward along
  `Circle.exp` of a measure concentrated on `(a, a + 2π]`, for an arbitrary integrand.
* `TauCeti.integral_circleDensityMeasure`: for a nonnegative measurable density, integration
  against the weighted measure is a circle average.
* `TauCeti.circleArcLength`: the arclength measure `dθ` on `Circle`, of total mass `2π`.
* `TauCeti.normalizedCircleArcLength`: normalised arc length `dθ / 2π`, a probability measure that
  vanishes on singletons.
* `TauCeti.circleDensityMeasure_eq_withDensity`: for a measurable density `φ` the measure
  `circleDensityMeasure φ` is `normalizedCircleArcLength` with density `φ`.
* `TauCeti.integral_normalizedCircleArcLength` and
  `TauCeti.integrable_normalizedCircleArcLength_iff`: integration against normalised arc length is
  `Real.circleAverage` over the unit circle, and integrability is `CircleIntegrable`.
* `TauCeti.measurePreserving_circleExp_restrict_Ioc`: the angular parametrization sends
  Lebesgue measure on any full period to arclength, using `AddCircle.measurePreserving_mk`.
* `TauCeti.circleArcLength_univ`: the arclength measure has total mass `2π`, so it is finite.
* `TauCeti.isMulLeftInvariant_circleArcLength`: the arclength measure is invariant under
  rotations.
* `TauCeti.haarProb_circle_eq_normalizedCircleArcLength`: normalised arc length is the
  normalized Haar measure of the circle group.
* `TauCeti.lintegral_Ioo_sin_mul_circleExp_mul`: integrating `H(exp(iδ) u) sin δ` over
  `δ ∈ (0, π)` is integrating `H` against arclength with the weight `(u × e)⁺`.
* `TauCeti.measurePreserving_circleExp_restrict_Ico`,
  `TauCeti.measurePreserving_circleExp_restrict_Ioo`,
  `TauCeti.measurePreserving_circleExp_half_restrict_Ico`: the angular parametrization on other
  period intervals, and the half-angle parametrization `γ ↦ exp (i γ / 2)`, which gives twice
  arclength on an interval of length `4π`.
* `TauCeti.measurePreserving_circleExp_add_half_sub_half`: the half-sum and half-difference
  phases `(exp (i (α + γ) / 2), exp (i (α - γ) / 2))` send Lebesgue measure on
  `[0, 2π) × [-2π, 2π)` to twice the product of the arclength measures.
* `TauCeti.circleAverage_sub_zpow`: the circle average of `(z - c) ^ n` is `1` for `n = 0` and
  `0` otherwise, the orthogonality relation of the characters of the circle.
* `Circle.measurableEmbedding_coe`: the inclusion of the circle in `ℂ` is a measurable embedding.
* `MeasureTheory.Measure.integrable_coe_pow`: the moments `z ↦ zⁿ` are integrable for every
  finite measure on `Circle`.

The half-angle phase computations are adapted from B. Braams,
`lean-SFVK`, `SFVKMathlib/Analysis/Complex/EulerPhases.lean`
<https://github.com/bjbraams/lean-SFVK>.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Real Set Filter
open scoped ENNReal ComplexConjugate

namespace TauCeti

/-- The measure on `Circle` with density `max φ 0` with respect to normalized arc length.

Negative values of `φ` are truncated to `0` by `ENNReal.ofReal`; for a nonnegative `φ` the density
is `φ` itself. -/
def circleDensityMeasure (φ : ℂ → ℝ) : Measure Circle :=
  ((volume.restrict (Ioc 0 (2 * π))).withDensity
    fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * φ (circleMap 0 1 θ))).map Circle.exp

/-- A measure given by a circle density assigns zero mass to every singleton. -/
instance nullSingletonClass_circleDensityMeasure (φ : ℂ → ℝ) :
    NullSingletonClass (circleDensityMeasure φ) := by
  rw [circleDensityMeasure]
  exact Measure.nullSingletonClass_map_of_countable_preimage
    Circle.exp.continuous.measurable.aemeasurable fun ζ ↦
      (Circle.isCoveringMap_exp.countable_fiber ζ).to_set

/-- A measure on `Circle` given by a circle-integrable density with respect to normalized arc
length is finite. -/
theorem isFiniteMeasure_circleDensityMeasure {φ : ℂ → ℝ} (hφ : CircleIntegrable φ 0 1) :
    IsFiniteMeasure (circleDensityMeasure φ) := by
  have := isFiniteMeasure_withDensity_ofReal (hφ.1.const_mul (2 * π)⁻¹).hasFiniteIntegral
  unfold circleDensityMeasure
  infer_instance

/-- Integrating against the pushforward along `Circle.exp` of a measure on `ℝ` concentrated on an
interval `(a, a + 2π]` is integrating the composition with `Circle.exp`. No regularity is required
of the integrand `g`, since `Circle.exp` is a measurable embedding on that interval. -/
theorem integral_map_circleExp_of_restrict_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {a : ℝ} (hμ : μ.restrict (Ioc a (a + 2 * π)) = μ)
    (g : Circle → E) :
    ∫ z, g z ∂μ.map Circle.exp = ∫ θ, g (Circle.exp θ) ∂μ := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hexp : Circle.exp ∘ ((↑) : Ioc a (a + 2 * π) → ℝ) =
      AddCircle.homeomorphCircle' ∘ (AddCircle.measurableEquivIoc (2 * π) a).symm := by
    funext θ
    rw [Function.comp_apply, Function.comp_apply,
      (MeasurableEquiv.symm_apply_eq _).2 (AddCircle.equivIoc_coe_eq θ.property).symm,
      AddCircle.homeomorphCircle'_apply_mk]
  have he : MeasurableEmbedding (Circle.exp ∘ ((↑) : Ioc a (a + 2 * π) → ℝ)) := hexp ▸
    AddCircle.homeomorphCircle'.toMeasurableEquiv.measurableEmbedding.comp
      (AddCircle.measurableEquivIoc (2 * π) a).symm.measurableEmbedding
  have hμ' : (μ.comap Subtype.val).map ((↑) : Ioc a (a + 2 * π) → ℝ) = μ := by
    rw [map_comap_subtypeVal measurableSet_Ioc, hμ]
  calc ∫ z, g z ∂μ.map Circle.exp
      = ∫ z, g z ∂(μ.comap Subtype.val).map (Circle.exp ∘ ((↑) : Ioc a (a + 2 * π) → ℝ)) := by
        rw [← Measure.map_map Circle.exp.continuous.measurable measurable_subtypeVal, hμ']
    _ = ∫ θ, g (Circle.exp θ) ∂(μ.comap Subtype.val).map ((↑) : Ioc a (a + 2 * π) → ℝ) := by
        rw [he.integral_map, (MeasurableEmbedding.subtypeVal measurableSet_Ioc).integral_map]
        simp only [Function.comp_apply]
    _ = ∫ θ, g (Circle.exp θ) ∂μ := by rw [hμ']

/-- Integration against a measure on `Circle` with a nonnegative almost everywhere strongly
measurable density is the corresponding normalized circle average. No regularity is required of
the integrand `g`. -/
theorem integral_circleDensityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℂ → ℝ}
    (hφ : AEStronglyMeasurable (fun θ ↦ φ (circleMap 0 1 θ)) (volume.restrict (Ioc 0 (2 * π))))
    (hφ₀ : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ φ z) (g : ℂ → E) :
    ∫ z : Circle, g z ∂circleDensityMeasure φ = circleAverage (fun ζ ↦ φ ζ • g ζ) 0 1 := by
  have hd : AEMeasurable (fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * φ (circleMap 0 1 θ)))
      (volume.restrict (Ioc 0 (2 * π))) :=
    (hφ.const_mul _).aemeasurable.ennreal_ofReal
  have hν : ((volume.restrict (Ioc 0 (2 * π))).withDensity
      fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * φ (circleMap 0 1 θ))).restrict (Ioc 0 (0 + 2 * π)) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity
        fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * φ (circleMap 0 1 θ)) := by
    rw [zero_add, restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict_of_subset subset_rfl]
  rw [circleDensityMeasure, integral_map_circleExp_of_restrict_Ioc hν (fun z ↦ g z),
    integral_withDensity_eq_integral_toReal_smul₀ hd
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), circleAverage_def,
    intervalIntegral.integral_of_le (by positivity), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have h₀ : 0 ≤ (2 * π)⁻¹ * φ (circleMap 0 1 θ) :=
    mul_nonneg (by positivity) (hφ₀ _ (circleMap_mem_sphere 0 zero_le_one θ))
  simp only [ENNReal.toReal_ofReal h₀, smul_smul]
  simp [Circle.coe_exp, circleMap]

/-- `2π` is positive, so that `AddCircle (2π)` carries its Haar measure. -/
local instance instFactZeroLtTwoPi : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- **The arclength measure on `Circle`.** The image of the Haar measure `volume` of
`AddCircle (2π)`, of total mass `2π`, under the homeomorphism `θ ↦ exp(iθ)`. -/
def circleArcLength : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' volume

theorem circleArcLength_def :
    circleArcLength =
      Measure.map AddCircle.homeomorphCircle' (volume : Measure (AddCircle (2 * π))) :=
  (rfl)

/-- The angular parametrization sends Lebesgue measure on any half-open interval
`(a, a + 2 * π]` to arclength on the circle. -/
theorem measurePreserving_circleExp_restrict_Ioc (a : ℝ) :
    MeasurePreserving Circle.exp (volume.restrict (Ioc a (a + 2 * π))) circleArcLength := by
  have hexp : AddCircle.homeomorphCircle' ∘ ((↑) : ℝ → AddCircle (2 * π)) = Circle.exp :=
    funext AddCircle.homeomorphCircle'_apply_mk
  have hquot := AddCircle.measurePreserving_mk (2 * π) a
  rw [← hexp, circleArcLength_def]
  exact (AddCircle.homeomorphCircle'.continuous.measurable.measurePreserving
    (volume : Measure (AddCircle (2 * π)))).comp hquot

/-- The arclength measure on `Circle` has total mass `2π`. -/
@[simp]
theorem circleArcLength_univ : circleArcLength univ = ENNReal.ofReal (2 * π) := by
  rw [circleArcLength, Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable
    MeasurableSet.univ, preimage_univ, AddCircle.measure_univ]

instance isFiniteMeasure_circleArcLength : IsFiniteMeasure circleArcLength :=
  ⟨circleArcLength_univ ▸ ENNReal.ofReal_lt_top⟩

/-- **Normalised arc length** `dθ / 2π` on `Circle`: the arclength measure
`TauCeti.circleArcLength` scaled to total mass one. -/
def normalizedCircleArcLength : Measure Circle :=
  ENNReal.ofReal (2 * π)⁻¹ • circleArcLength

/-- The defining formula of `TauCeti.normalizedCircleArcLength`. -/
theorem normalizedCircleArcLength_def :
    normalizedCircleArcLength = ENNReal.ofReal (2 * π)⁻¹ • circleArcLength :=
  (rfl)

/-- Normalised arc length is a probability measure. -/
instance isProbabilityMeasure_normalizedCircleArcLength :
    IsProbabilityMeasure normalizedCircleArcLength :=
  ⟨by rw [normalizedCircleArcLength_def, smul_apply, circleArcLength_univ, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ two_pi_pos.ne', ENNReal.ofReal_one]⟩

/-- For a density `φ` that is measurable on the circle, `TauCeti.circleDensityMeasure φ` is
normalised arc length weighted by `φ`. -/
theorem circleDensityMeasure_eq_withDensity {φ : ℂ → ℝ}
    (hφ : AEMeasurable (fun z : Circle ↦ φ z) circleArcLength) :
    circleDensityMeasure φ =
      normalizedCircleArcLength.withDensity fun z ↦ ENNReal.ofReal (φ z) := by
  have hexp : Measurable Circle.exp := Circle.exp.continuous.measurable
  have hmap := (measurePreserving_circleExp_restrict_Ioc 0).map_eq
  rw [zero_add] at hmap
  have hdens : (fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * φ (circleMap 0 1 θ))) =
      ENNReal.ofReal (2 * π)⁻¹ • fun θ ↦ ENNReal.ofReal (φ (Circle.exp θ)) := by
    ext θ
    have hθ : circleMap 0 1 θ = Circle.exp θ := by simp [circleMap]
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), hθ]
  rw [circleDensityMeasure, hdens, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul _ hexp.aemeasurable, normalizedCircleArcLength_def, withDensity_smul_measure]
  congr 1
  ext s hs
  have hφs : AEMeasurable (fun z : Circle ↦ ENNReal.ofReal (φ z))
      (((volume.restrict (Ioc 0 (2 * π))).restrict (Circle.exp ⁻¹' s)).map Circle.exp) := by
    rw [← Measure.restrict_map hexp hs, hmap]
    exact hφ.ennreal_ofReal.restrict
  rw [Measure.map_apply hexp hs, withDensity_apply _ (hexp hs), withDensity_apply _ hs, ← hmap,
    Measure.restrict_map hexp hs, lintegral_map' hφs hexp.aemeasurable]

/-- The circle measure of density `1` is normalised arc length. -/
@[simp]
theorem circleDensityMeasure_one : circleDensityMeasure 1 = normalizedCircleArcLength := by
  simp [circleDensityMeasure_eq_withDensity (φ := 1) aemeasurable_const]

/-- Integration against normalised arc length is the circle average over the unit circle. No
regularity is required of the integrand `g`. -/
theorem integral_normalizedCircleArcLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) : ∫ z : Circle, g z ∂normalizedCircleArcLength = circleAverage g 0 1 := by
  rw [← circleDensityMeasure_one, integral_circleDensityMeasure (φ := 1)
    aestronglyMeasurable_const fun _ _ ↦ zero_le_one]
  simp only [Pi.one_apply, one_smul]

/-- A function on `ℂ` is integrable against normalised arc length exactly when it is circle
integrable on the unit circle. -/
theorem integrable_normalizedCircleArcLength_iff {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} :
    Integrable (fun z : Circle ↦ g z) normalizedCircleArcLength ↔ CircleIntegrable g 0 1 := by
  have hcomp : (fun z : Circle ↦ g z) ∘ AddCircle.homeomorphCircle' ∘
      (AddCircle.measurableEquivIoc (2 * π) 0).symm =
        (fun θ ↦ g (circleMap 0 1 θ)) ∘ ((↑) : Ioc 0 (0 + 2 * π) → ℝ) := by
    funext θ
    rw [Function.comp_apply, Function.comp_apply,
      (MeasurableEquiv.symm_apply_eq _).2 (AddCircle.equivIoc_coe_eq θ.property).symm,
      AddCircle.homeomorphCircle'_apply_mk]
    simp [Circle.coe_exp, circleMap]
  have hpres := MeasurePreserving.symm (AddCircle.measurableEquivIoc (2 * π) 0)
    (AddCircle.measurePreserving_equivIoc (2 * π))
  rw [normalizedCircleArcLength_def, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    circleArcLength_def, AddCircle.homeomorphCircle'.measurableEmbedding.integrable_map_iff,
    ← hpres.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), Function.comp_assoc, hcomp,
    ← integrableOn_iff_comap_subtypeVal measurableSet_Ioc, zero_add, circleIntegrable_def,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]

/-- Normalised arc length assigns zero mass to every singleton. -/
instance nullSingletonClass_normalizedCircleArcLength :
    NullSingletonClass normalizedCircleArcLength := by
  rw [← circleDensityMeasure_one]
  infer_instance

/-- **Rotations preserve arclength.** The arclength measure `TauCeti.circleArcLength` is invariant
under every rotation `e ↦ u * e` of `Circle`. -/
instance isMulLeftInvariant_circleArcLength : circleArcLength.IsMulLeftInvariant := by
  refine ⟨fun u => ?_⟩
  obtain ⟨β, rfl⟩ : ∃ β : ℝ, Circle.exp β = u := ⟨_, Circle.exp_arg u⟩
  have hh : Measurable AddCircle.homeomorphCircle' :=
    AddCircle.homeomorphCircle'.continuous.measurable
  have hadd := measurePreserving_add_left (volume : Measure (AddCircle (2 * π))) (β : AddCircle _)
  have hcomp : (Circle.exp β * ·) ∘ AddCircle.homeomorphCircle' =
      AddCircle.homeomorphCircle' ∘ ((β : AddCircle (2 * π)) + ·) := by
    funext θ
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      simp only [Function.comp_apply, ← AddCircle.coe_add, AddCircle.homeomorphCircle'_apply_mk,
        Circle.exp_add]
  have hmul : Measurable (Circle.exp β * ·) := by fun_prop
  rw [circleArcLength_def, Measure.map_map hmul hh, hcomp, ← Measure.map_map hh hadd.measurable,
    hadd.map_eq]

/-- **Rotations preserve normalised arc length.** -/
instance isMulLeftInvariant_normalizedCircleArcLength :
    normalizedCircleArcLength.IsMulLeftInvariant := by
  rw [normalizedCircleArcLength_def]
  infer_instance

/-- **Normalised arc length is the Haar measure of the circle.** The normalized Haar measure of
the compact group `Circle` is `TauCeti.normalizedCircleArcLength`, `dθ / 2π`. -/
theorem haarProb_circle_eq_normalizedCircleArcLength :
    haarProb Circle = normalizedCircleArcLength :=
  (eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure Circle _).symm

/-- **Arclength of a half circle with the weight `sin`.** Integrating `H(exp(iδ) u) sin δ` over
`δ ∈ (0, π)` is integrating `H` against arclength with the weight `(u × e)⁺`, where
`u × e = Im (conj u * e) = sin δ` for `e = exp(iδ) u`; the weight vanishes on the half circle to
the right of `u`. -/
theorem lintegral_Ioo_sin_mul_circleExp_mul (u : Circle) {H : Circle → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ δ in Ioo 0 π, ENNReal.ofReal (Real.sin δ) * H (Circle.exp δ * u) =
      ∫⁻ e, ENNReal.ofReal (conj (u : ℂ) * e).im * H e ∂circleArcLength := by
  have hrot := measurePreserving_mul_left circleArcLength u
  have hG : Measurable fun e : Circle => ENNReal.ofReal (e : ℂ).im * H (u * e) := by fun_prop
  have hu (e : Circle) : conj (u : ℂ) * (u * e : Circle) = e := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel_left]
  -- Rotate by `u`, then parametrize the circle by `δ ∈ (0, 2π]`.
  rw [← hrot.lintegral_comp_emb (Homeomorph.mulLeft u).measurableEmbedding]
  simp_rw [hu]
  rw [← (measurePreserving_circleExp_restrict_Ioc 0).lintegral_comp hG, zero_add]
  -- On `(0, 2π]` the integrand vanishes off `(0, π)`, where `sin δ ≤ 0`.
  have hsub : Ioo 0 π ∩ Ioc 0 (2 * π) = Ioo 0 π :=
    inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith [pi_pos])))
  rw [← hsub, ← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioc fun δ hδ => ?_
  rw [Circle.coe_exp, exp_ofReal_mul_I_im, mul_comm u]
  by_cases hδπ : δ ∈ Ioo 0 π
  · rw [indicator_of_mem hδπ]
  · rw [indicator_of_notMem hδπ, ENNReal.ofReal_of_nonpos, zero_mul]
    have hπδ : π ≤ δ := not_lt.1 fun h => hδπ ⟨hδ.1, h⟩
    rw [← Real.sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hδ.2]) (by linarith)

/-- **Orthogonality of the characters of the circle.** The normalized circle average of an
integer power `(z - c) ^ n` over a circle centred at `c` is `1` for `n = 0` and `0` otherwise. -/
@[simp] theorem circleAverage_sub_zpow {c : ℂ} {R : ℝ} (n : ℤ) :
    circleAverage (fun z ↦ (z - c) ^ n) c R = if n = 0 then 1 else 0 := by
  by_cases hR : R = 0
  · subst R
    simp only [circleAverage_zero, sub_self, zero_zpow_eq]
  split_ifs with hn
  · simp [hn, circleAverage_const]
  rw [← circleAverage_abs_radius, circleAverage_eq_circleIntegral (abs_ne_zero.mpr hR),
    circleIntegral.integral_congr (abs_nonneg R) (g := fun z ↦ (z - c) ^ (n - 1)) fun z hz ↦ ?_,
    circleIntegral.integral_sub_zpow_of_ne (by omega), smul_zero]
  have hz : z - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hz (abs_ne_zero.mpr hR))
  simp [zpow_sub_one₀ hz, mul_comm]

/-- The angular parametrization sends Lebesgue measure on any half-open interval
`[a, a + 2 * π)` to arclength on the circle. -/
theorem measurePreserving_circleExp_restrict_Ico (a : ℝ) :
    MeasurePreserving Circle.exp (volume.restrict (Ico a (a + 2 * π))) circleArcLength := by
  rw [restrict_Ico_eq_restrict_Ioc]
  exact measurePreserving_circleExp_restrict_Ioc a

/-- The angular parametrization sends Lebesgue measure on any open interval
`(a, a + 2 * π)` to arclength on the circle. -/
theorem measurePreserving_circleExp_restrict_Ioo (a : ℝ) :
    MeasurePreserving Circle.exp (volume.restrict (Ioo a (a + 2 * π))) circleArcLength := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact measurePreserving_circleExp_restrict_Ioc a

/-- The two polar angles on `(-π, π)`, with the second phase inverted, carry Lebesgue measure to
the product of the arclength measures. -/
theorem measurePreserving_circleExp_prod_inv_restrict_Ioo :
    MeasurePreserving (fun θ : ℝ × ℝ ↦ (Circle.exp θ.1, (Circle.exp θ.2)⁻¹))
      (volume.restrict (Ioo (-π) π ×ˢ Ioo (-π) π)) (circleArcLength.prod circleArcLength) := by
  have hπ : -π + 2 * π = π := by ring
  have h₁ : MeasurePreserving Circle.exp (volume.restrict (Ioo (-π) π)) circleArcLength := by
    simpa only [hπ] using measurePreserving_circleExp_restrict_Ioo (-π)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h₁.prod ((Measure.measurePreserving_inv circleArcLength).comp h₁)

/-- The half-angle parametrization `γ ↦ exp (i γ / 2)` sends Lebesgue measure on
`[2a, 2a + 4π)` to twice arclength. The factor `2` is that of the substitution `γ = 2 θ`,
`dγ = 2 dθ`; on this interval the parametrization winds once around the circle. -/
theorem measurePreserving_circleExp_half_restrict_Ico (a : ℝ) :
    MeasurePreserving (fun γ : ℝ ↦ Circle.exp (γ / 2))
      (volume.restrict (Ico (2 * a) (2 * a + 4 * π))) ((2 : ℝ≥0∞) • circleArcLength) := by
  have hvol : MeasurePreserving (fun γ : ℝ ↦ γ * 2⁻¹) volume ((2 : ℝ≥0∞) • volume) :=
    ⟨measurable_mul_const _, by rw [Real.map_volume_mul_right (by norm_num)]; norm_num⟩
  have hpre : (fun γ : ℝ ↦ γ * 2⁻¹) ⁻¹' Ico a (a + 2 * π) = Ico (2 * a) (2 * a + 4 * π) := by
    rw [preimage_mul_const_Ico₀ _ _ (by norm_num)]
    congr 1 <;> ring
  have h := hvol.restrict_preimage (measurableSet_Ico (a := a) (b := a + 2 * π))
  rw [hpre, Measure.restrict_smul] at h
  simpa only [Function.comp_def, div_eq_mul_inv] using
    ((measurePreserving_circleExp_restrict_Ico a).smul_measure (2 : ℝ≥0∞)).comp h

/-- **Half-sum and half-difference phases.** The map
`(α, γ) ↦ (exp (i (α + γ) / 2), exp (i (α - γ) / 2))` sends Lebesgue measure on
`[0, 2π) × [-2π, 2π)` to twice the product of the arclength measures. -/
theorem measurePreserving_circleExp_add_half_sub_half :
    MeasurePreserving
      (fun p : ℝ × ℝ ↦ (Circle.exp ((p.1 + p.2) / 2), Circle.exp ((p.1 - p.2) / 2)))
      (volume.restrict (Ico 0 (2 * π) ×ˢ Ico (-(2 * π)) (2 * π)))
      ((2 : ℝ≥0∞) • circleArcLength.prod circleArcLength) := by
  have hα : MeasurePreserving Circle.exp (volume.restrict (Ico 0 (2 * π))) circleArcLength := by
    simpa only [zero_add] using measurePreserving_circleExp_restrict_Ico 0
  have hγ : MeasurePreserving (fun γ : ℝ ↦ Circle.exp (γ / 2))
      (volume.restrict (Ico (-(2 * π)) (2 * π))) ((2 : ℝ≥0∞) • circleArcLength) := by
    have h := measurePreserving_circleExp_half_restrict_Ico (-π)
    have hleft : 2 * -π = -(2 * π) := by ring
    have hright : -(2 * π) + 4 * π = 2 * π := by ring
    rwa [hleft, hright] at h
  -- For a fixed first angle, the half-sum phase is a rotation of the half-angle phase.
  have hskew : MeasurePreserving (fun p : ℝ × ℝ ↦ (Circle.exp p.1, Circle.exp ((p.1 + p.2) / 2)))
      ((volume.restrict (Ico 0 (2 * π))).prod (volume.restrict (Ico (-(2 * π)) (2 * π))))
      (circleArcLength.prod ((2 : ℝ≥0∞) • circleArcLength)) := by
    refine hα.skew_product (g := fun α γ ↦ Circle.exp ((α + γ) / 2)) (by fun_prop)
      (ae_of_all _ fun α ↦ ?_)
    simpa only [add_div, Circle.exp_add] using (hγ.mul_left _ (Circle.exp (α / 2))).map_eq
  have hpres :=
    (measurePreserving_prod_div_swap circleArcLength ((2 : ℝ≥0∞) • circleArcLength)).comp hskew
  rw [Measure.prod_smul_left] at hpres
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  convert hpres using 1
  funext p
  simp only [Function.comp_apply, Prod.mk.injEq, true_and, ← Circle.exp_sub]
  congr 1
  ring

end TauCeti

/-- The inclusion of the unit circle in `ℂ` is a measurable embedding: it is the inclusion of the
measurable set `sphere 0 1`. -/
theorem Circle.measurableEmbedding_coe : MeasurableEmbedding fun z : Circle ↦ (z : ℂ) :=
  MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet

namespace MeasureTheory.Measure

/-- The moment `z ↦ zⁿ` of a finite measure on the circle is integrable. -/
theorem integrable_coe_pow (σ : Measure Circle) [IsFiniteMeasure σ] (n : ℕ) :
    Integrable (fun z : Circle ↦ (z : ℂ) ^ n) σ :=
  (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun z ↦ by simp)

end MeasureTheory.Measure
