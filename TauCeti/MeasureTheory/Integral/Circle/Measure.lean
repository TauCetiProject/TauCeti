/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Normalized arc-length measure on a circle

`MeasureTheory.circleMeasure c r` realizes `Real.circleAverage` as integration against a
probability measure on `ℂ`, so we can study its logarithmic potential and energy. It is the
image of `TauCeti.normalizedCircleArcLength` on the unit circle under `z ↦ c + r * z`.

## Main definitions

* `MeasureTheory.circleMeasure c r`: the normalized arc-length measure on the circle of center
  `c` and radius `|r|`; it is a probability measure for every `r`
  (`MeasureTheory.isProbabilityMeasure_circleMeasure`).

## Main statements

* `MeasureTheory.circleMeasure_eq_map_normalizedCircleArcLength` gives this image formula.
* `MeasureTheory.circleMeasure_compl_sphere` and `MeasureTheory.circleMeasure_singleton`: the
  measure is carried by the circle and, for `r ≠ 0`, has no atoms.
* `TauCeti.measurableEmbedding_domRestrict_circleMap`: for `r ≠ 0`, `circleMap c r` restricted to
  `Set.uIoc a b` is a measurable embedding when `|a - b| ≤ 2 * π`.
* `MeasureTheory.aestronglyMeasurable_circleMeasure_iff` and
  `MeasureTheory.integrable_circleMeasure_iff`: measurability and integrability against
  `circleMeasure c r` are those of the composition with `circleMap c r` on `(0, 2π]`.
* `MeasureTheory.integral_circleMeasure`: integrals against `circleMeasure c r` are circle
  averages.
-/

public section

noncomputable section

open Metric Real

namespace TauCeti

/-- On `Set.uIoc a b` of length at most `2π`, the circle map of nonzero radius
is a measurable embedding. -/
theorem measurableEmbedding_domRestrict_circleMap (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    {a b : ℝ} (hab : |a - b| ≤ 2 * π) :
    MeasurableEmbedding ((Set.uIoc a b).domRestrict (circleMap c r)) :=
  (continuous_circleMap c r).continuousOn.measurableEmbedding measurableSet_uIoc
    (injOn_circleMap_of_abs_sub_le hr hab)

end TauCeti

namespace MeasureTheory

/-- The normalized arc-length measure on the circle of center `c` and radius `|r|`: the image
of `(2π)⁻¹` times Lebesgue measure on `(0, 2π]` under `circleMap c r`. -/
def circleMeasure (c : ℂ) (r : ℝ) : Measure ℂ :=
  ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r)

/-- Defining formula for `MeasureTheory.circleMeasure`. -/
theorem circleMeasure_def (c : ℂ) (r : ℝ) :
    circleMeasure c r =
      ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r) := by
  rw [circleMeasure]

/-- Translating and scaling normalized arc length on the unit circle gives `circleMeasure`. -/
theorem circleMeasure_eq_map_normalizedCircleArcLength (c : ℂ) (r : ℝ) :
    circleMeasure c r =
      TauCeti.normalizedCircleArcLength.map (fun z : Circle ↦ c + r * (z : ℂ)) := by
  have h := TauCeti.measurePreserving_circleExp_restrict_Ioc 0
  have hm : Measurable (fun z : Circle ↦ c + r * (z : ℂ)) := by fun_prop
  have hcirc : (fun z : Circle ↦ c + r * (z : ℂ)) ∘ Circle.exp = circleMap c r := by
    funext θ
    simp [circleMap]
  rw [circleMeasure_def, TauCeti.normalizedCircleArcLength_def,
    Measure.map_smul _ hm.aemeasurable, ← h.map_eq, Measure.map_map hm h.measurable,
    zero_add, hcirc]

/-- `circleMeasure c r` is a probability measure for every `r`. -/
instance isProbabilityMeasure_circleMeasure (c : ℂ) (r : ℝ) :
    IsProbabilityMeasure (circleMeasure c r) := by
  rw [circleMeasure_eq_map_normalizedCircleArcLength]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- `circleMeasure c r` is carried by the circle `sphere c |r|`. -/
@[simp] theorem circleMeasure_compl_sphere (c : ℂ) (r : ℝ) :
    circleMeasure c r (sphere c |r|)ᶜ = 0 := by
  have hpre : circleMap c r ⁻¹' sphere c |r| = Set.univ :=
    Set.eq_univ_of_forall (circleMap_mem_sphere' c r)
  rw [circleMeasure_def, smul_apply,
    Measure.map_apply (measurable_circleMap c r) isClosed_sphere.measurableSet.compl]
  simp [hpre]

/-- For `r ≠ 0`, `circleMeasure c r` has no atoms. -/
@[simp] theorem circleMeasure_singleton (c : ℂ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    circleMeasure c r {z} = 0 := by
  rw [circleMeasure_def, smul_apply,
    Measure.map_apply (measurable_circleMap c r) (measurableSet_singleton z),
    ((Set.countable_singleton z).preimage_circleMap c hr).measure_zero _, smul_zero]

variable {c : ℂ} {r : ℝ}

/-- A function is a.e. strongly measurable for `circleMeasure c r` if and only if its composition
with `circleMap c r` is a.e. strongly measurable for Lebesgue measure on `(0, 2π]`. -/
theorem aestronglyMeasurable_circleMeasure_iff {E : Type*} [TopologicalSpace E] {f : ℂ → E} :
    AEStronglyMeasurable f (circleMeasure c r) ↔
      AEStronglyMeasurable (fun θ ↦ f (circleMap c r θ)) (volume.restrict (Set.Ioc 0 (2 * π))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 : circleMap c 0 = fun _ ↦ c := circleMap_zero_radius c
    simp only [circleMeasure_def, h0, Measure.map_const]
    exact iff_of_true ((aestronglyMeasurable_dirac.smul_measure _).smul_measure _)
      aestronglyMeasurable_const
  have hs : MeasurableSet (Set.Ioc 0 (2 * π)) := measurableSet_Ioc
  have he := TauCeti.measurableEmbedding_domRestrict_circleMap c hr (a := 0) (b := 2 * π)
    (by simp [abs_of_pos two_pi_pos])
  rw [Set.uIoc_of_le two_pi_pos.le] at he
  -- Pass to the subtype `(0, 2π]`, on which `circleMap c r` is a measurable embedding.
  have hiff : AEStronglyMeasurable f ((volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r)) ↔
      AEStronglyMeasurable (fun θ ↦ f (circleMap c r θ)) (volume.restrict (Set.Ioc 0 (2 * π))) := by
    rw [← Measure.map_domRestrict_comap_subtypeVal volume hs
      (measurable_circleMap c r).aemeasurable,
      he.aestronglyMeasurable_map_iff, aestronglyMeasurable_restrict_iff_comap_subtypeVal hs]
    simp only [Set.domRestrict_eq, Function.comp_def]
  rw [circleMeasure_def, ← hiff]
  exact ⟨fun h ↦ h.mono_ac (Measure.absolutelyContinuous_smul (by positivity)),
    fun h ↦ h.smul_measure _⟩

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}

/-- A function is integrable for `circleMeasure c r` if and only if it is circle integrable. -/
theorem integrable_circleMeasure_iff :
    Integrable f (circleMeasure c r) ↔ CircleIntegrable f c r := by
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le,
    IntegrableOn]
  by_cases hf : AEStronglyMeasurable f (circleMeasure c r)
  · rw [circleMeasure_def] at hf ⊢
    rw [integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
    exact integrable_map_measure (hf.mono_ac (Measure.absolutelyContinuous_smul (by positivity)))
      (continuous_circleMap c r).aemeasurable
  · exact iff_of_false (fun h ↦ hf h.aestronglyMeasurable) fun h ↦
      hf (aestronglyMeasurable_circleMeasure_iff.mpr h.aestronglyMeasurable)

/-- Integrals against `circleMeasure c r` are circle averages. -/
theorem integral_circleMeasure [NormedSpace ℝ E] :
    ∫ z, f z ∂circleMeasure c r = circleAverage f c r := by
  by_cases hf : AEStronglyMeasurable f (circleMeasure c r)
  · rw [circleMeasure_def] at hf ⊢
    rw [integral_smul_measure, integral_map (continuous_circleMap c r).aemeasurable
      (hf.mono_ac (Measure.absolutelyContinuous_smul (by positivity))), circleAverage_def,
      intervalIntegral.integral_of_le two_pi_pos.le, ENNReal.toReal_ofReal (by positivity)]
  · rw [integral_undef fun h ↦ hf h.1, circleAverage.integral_undef fun h ↦ hf
      (integrable_circleMeasure_iff.mpr h).1]

/-- The circle measure at radius `0` equals `Measure.dirac c`. -/
@[simp] theorem circleMeasure_zero_radius (c : ℂ) :
    circleMeasure c 0 = Measure.dirac c := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  simp [integral_circleMeasure]

/-- The circle measure at radius `(-r)` equals `circleMeasure c r`. -/
@[simp] theorem circleMeasure_neg_radius (c : ℂ) (r : ℝ) :
    circleMeasure c (-r) = circleMeasure c r := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  simp [integral_circleMeasure]

/-- The circle measure at radius `|r|` equals `circleMeasure c r`. -/
@[simp] theorem circleMeasure_abs_radius (c : ℂ) (r : ℝ) :
    circleMeasure c |r| = circleMeasure c r := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  simp [integral_circleMeasure]

end MeasureTheory
