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
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Measures on the circle

This file defines the measure on `Circle` obtained from a nonnegative density on the unit circle
with respect to normalized arc length. For a circle-integrable density it is finite, and for a
measurable nonnegative density its integral is identified with Mathlib's `Real.circleAverage`.
The file also defines the unnormalized arclength measure `circleArcLength`, the image of `volume`
on `AddCircle (2π)` under `AddCircle.homeomorphCircle'`, of total mass `2π`.

## Main definitions and results

* `TauCeti.circleDensityMeasure`: normalized arc length weighted by a density.
* `TauCeti.isFiniteMeasure_circleDensityMeasure`: a circle-integrable density gives a finite
  measure.
* `TauCeti.integral_map_circleExp_of_restrict_Ioc`: integration against the pushforward along
  `Circle.exp` of a measure concentrated on `(a, a + 2π]`, for an arbitrary integrand.
* `TauCeti.integral_circleDensityMeasure`: for a nonnegative measurable density, integration
  against the weighted measure is a circle average.
* `TauCeti.circleArcLength`: the arclength measure `dθ` on `Circle`, of total mass `2π`.
* `TauCeti.measurePreserving_circleExp_restrict_Ioc`: the angular parametrization sends
  Lebesgue measure on any full period to arclength, using `AddCircle.measurePreserving_mk`.
* `TauCeti.circleArcLength_univ`: the arclength measure has total mass `2π`, so it is finite.
* `TauCeti.isMulLeftInvariant_circleArcLength`, `TauCeti.isInvInvariant_circleArcLength`: the
  arclength measure is invariant under rotations and under inversion.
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
* `MeasureTheory.Measure.integrable_coe_pow`: the moments `z ↦ zⁿ` are integrable for every
  finite measure on `Circle`.

The inversion invariance and the half-angle phase computations are adapted from B. Braams,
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

/-- Arclength on `Circle` is invariant under inversion. -/
instance isInvInvariant_circleArcLength : circleArcLength.IsInvInvariant := by
  refine ⟨?_⟩
  have hexp := measurePreserving_circleExp_restrict_Ioc (-π)
  have hπ : -π + 2 * π = π := by ring
  rw [hπ, ← restrict_Ioo_eq_restrict_Ioc] at hexp
  have hpre : Neg.neg ⁻¹' Ioo (-π) π = Ioo (-π) π := by
    ext θ
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hneg : (volume.restrict (Ioo (-π) π)).map Neg.neg = volume.restrict (Ioo (-π) π) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map measurable_neg measurableSet_Ioo, Measure.map_neg_eq_self]
  have h : (·⁻¹) ∘ Circle.exp = Circle.exp ∘ Neg.neg := funext fun θ ↦ (Circle.exp_neg θ).symm
  conv_lhs => rw [Measure.inv_def, ← hexp.map_eq]
  rw [Measure.map_map measurable_inv hexp.measurable, h,
    ← Measure.map_map hexp.measurable measurable_neg, hneg, hexp.map_eq]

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
  have hhalf : Measurable fun γ : ℝ ↦ γ / 2 := measurable_id.div_const 2
  have hpre : (fun γ : ℝ ↦ γ / 2) ⁻¹' Ico a (a + 2 * π) = Ico (2 * a) (2 * a + 4 * π) := by
    ext γ
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hmap : (volume.restrict (Ico (2 * a) (2 * a + 4 * π))).map (fun γ : ℝ ↦ γ / 2) =
      (2 : ℝ≥0∞) • volume.restrict (Ico a (a + 2 * π)) := by
    have hvol : (volume : Measure ℝ).map (fun γ ↦ γ / 2) = (2 : ℝ≥0∞) • volume := by
      simp only [div_eq_mul_inv]
      rw [Real.map_volume_mul_right (by norm_num)]
      norm_num
    rw [← hpre, ← Measure.restrict_map hhalf measurableSet_Ico, hvol, Measure.restrict_smul]
  refine ⟨Circle.exp.continuous.measurable.comp hhalf, ?_⟩
  rw [← Function.comp_def, ← Measure.map_map Circle.exp.continuous.measurable hhalf, hmap,
    Measure.map_smul, (measurePreserving_circleExp_restrict_Ico a).map_eq]
  exact Circle.exp.continuous.measurable.aemeasurable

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
    have he : (fun γ : ℝ ↦ Circle.exp ((α + γ) / 2)) =
        (Circle.exp (α / 2) * ·) ∘ (fun γ : ℝ ↦ Circle.exp (γ / 2)) := by
      funext γ
      rw [add_div, Circle.exp_add, Function.comp_apply]
    rw [he, ← Measure.map_map (measurable_const_mul _) hγ.measurable, hγ.map_eq,
      map_mul_left_eq_self]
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

namespace MeasureTheory.Measure

/-- The moment `z ↦ zⁿ` of a finite measure on the circle is integrable. -/
theorem integrable_coe_pow (σ : Measure Circle) [IsFiniteMeasure σ] (n : ℕ) :
    Integrable (fun z : Circle ↦ (z : ℂ) ^ n) σ :=
  (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun z ↦ by simp)

end MeasureTheory.Measure
