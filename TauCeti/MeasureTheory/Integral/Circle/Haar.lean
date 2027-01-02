/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Circle.AddCircle

/-!
# Haar integrals on the additive circle as circle averages

For any positive period, normalized Haar measure on `AddCircle T` corresponds to normalized
arc length under `AddCircle.toCircle`. Parametrizing a circle with this map therefore turns its
circle average into a Haar integral (`integral_haarAddCircle_comp_toCircle`, and
`integral_haarAddCircle_comp_toCircle_zero_one` for the unit circle). The pushforward of Haar
measure under `u`, read on such a circle, is the distribution of `u` under normalized arc length:
integrals against it are circle averages of compositions with `u`
(`AEMeasurable.integral_map_haarAddCircle_comp_toCircle`), and for continuous `u` it integrates
every function that is continuous on the image of the circle
(`ContinuousOn.integrable_map_haarAddCircle_comp_toCircle`). For period `2 * π`,
`Complex.arg` also gives the reverse transport: a Haar integral of `g` equals the circle average
of `g ∘ Complex.arg` over the unit circle. These comparisons let results such as the Poisson
integral formula be read as statements about integrals over the additive circle. In particular the
mean value property and the Cauchy integral formula become statements about Haar integrals over any
positive-period additive circle
(`integral_haarAddCircle_comp_toCircle_eq_apply`,
`integral_haarAddCircle_comp_toCircle_smul_div_eq_apply`). For any positive period, integrable
functions on the additive circle become circle-integrable functions on the unit circle of `ℂ`
(`MeasureTheory.Integrable.circleIntegrable_comp_mul_arg`).
-/

public section

open Complex MeasureTheory Real

namespace AddCircle

/-- Normalized Haar integration on any positive-period additive circle agrees with the
circle average after parametrizing a circle by `AddCircle.toCircle`. -/
theorem integral_haarAddCircle_comp_toCircle {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∫ t : AddCircle T, f (R * (toCircle t : ℂ) + c) ∂haarAddCircle) =
      circleAverage f c R := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have hπ : 2 * π ≠ 0 := two_pi_pos.ne'
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0, zero_add]
  simp only [toCircle_apply_mk, Circle.coe_exp]
  have hparam (t : ℝ) :
      (R : ℂ) * Complex.exp (((2 * π / T * t : ℝ) : ℂ) * I) + c =
        circleMap c R (2 * π / T * t) := by
    simp [circleMap, mul_comm, add_comm]
  simp_rw [hparam]
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ f (circleMap c R t))
    (div_ne_zero hπ hT)]
  simp only [mul_zero, div_mul_cancel₀ _ hT, smul_smul, circleAverage_def]
  congr 1
  field_simp

/-- Normalized Haar integration of `f ∘ AddCircle.toCircle` on any positive-period additive circle
is the circle average of `f` over the unit circle. -/
theorem integral_haarAddCircle_comp_toCircle_zero_one {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    (∫ t : AddCircle T, f (toCircle t) ∂haarAddCircle) = circleAverage f 0 1 := by
  simpa using integral_haarAddCircle_comp_toCircle (T := T) f 0 1

/-- **Change of variables for circle averages.** The integral of `φ` against the distribution of `u`
under normalized arc length on a circle is the circle average of `φ ∘ u`. -/
theorem _root_.AEMeasurable.integral_map_haarAddCircle_comp_toCircle {T : ℝ} [Fact (0 < T)]
    {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → X} {c : ℂ} {R : ℝ}
    (hu : AEMeasurable (fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c)) haarAddCircle)
    {φ : X → E} (hφ : AEStronglyMeasurable φ
      (haarAddCircle.map fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c))) :
    ∫ x, φ x ∂(haarAddCircle.map fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c)) =
      circleAverage (fun z ↦ φ (u z)) c R :=
  (integral_map hu hφ).trans (integral_haarAddCircle_comp_toCircle (fun z ↦ φ (u z)) c R)

/-- If `u` is continuous on a circle and `φ` is continuous on the image of the circle under `u`,
then `φ` is integrable against the distribution of `u` under normalized arc length. -/
theorem _root_.ContinuousOn.integrable_map_haarAddCircle_comp_toCircle {T : ℝ} [Fact (0 < T)]
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {E : Type*}
    [NormedAddCommGroup E] {u : ℂ → X} {c : ℂ} {R : ℝ}
    (hu : ContinuousOn u (Metric.sphere c |R|)) {φ : X → E}
    (hφ : ContinuousOn φ (u '' Metric.sphere c |R|)) :
    Integrable φ (haarAddCircle.map fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c)) := by
  have hmem (t : AddCircle T) : (R : ℂ) * toCircle t + c ∈ Metric.sphere c |R| := by simp
  have hv : Continuous fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c) :=
    hu.comp_continuous (by fun_prop) hmem
  have hK : IsCompact (u '' Metric.sphere c |R|) :=
    (isCompact_sphere c |R|).image_of_continuousOn hu
  have hφm := hφ.aestronglyMeasurable_of_isCompact hK hK.measurableSet
    (μ := haarAddCircle.map fun t : AddCircle T ↦ u (R * (toCircle t : ℂ) + c))
  rw [Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hv.aemeasurable hK.measurableSet).2
    (.of_forall fun t ↦ Set.mem_image_of_mem u (hmem t)))] at hφm
  exact (integrable_map_measure hφm hv.aemeasurable).2
    (hφ.comp_continuous hv fun t ↦ Set.mem_image_of_mem u (hmem t)).integrable_of_compactSpace

/-- **Mean value property on the additive circle.** If `f` is complex differentiable on the open
disc of center `c` and radius `|R|` and continuous on its closure, then its normalized Haar
integral over the circle `t ↦ R * toCircle t + c` is its value at the center. -/
theorem integral_haarAddCircle_comp_toCircle_eq_apply {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : DiffContOnCl ℂ f (Metric.ball c |R|)) :
    (∫ t : AddCircle T, f (R * (toCircle t : ℂ) + c) ∂haarAddCircle) = f c := by
  rw [integral_haarAddCircle_comp_toCircle]
  exact hf.circleAverage

/-- **Cauchy integral formula on the additive circle.** If `f` is complex differentiable on the
open disc of center `c` and radius `|R|` and continuous on its closure, then for every `w` in the
disc, the normalized Haar integral over the circle `z = R * toCircle t + c` of
`((z - c) / (z - w)) • f z` is `f w`; here `z - c = R * toCircle t`. -/
theorem integral_haarAddCircle_comp_toCircle_smul_div_eq_apply {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c w : ℂ} {R : ℝ} (hf : DiffContOnCl ℂ f (Metric.ball c |R|))
    (hw : w ∈ Metric.ball c |R|) :
    (∫ t : AddCircle T, ((R * (toCircle t : ℂ)) / (R * (toCircle t : ℂ) + c - w)) •
      f (R * (toCircle t : ℂ) + c) ∂haarAddCircle) = f w := by
  simpa only [add_sub_cancel_right] using
    (integral_haarAddCircle_comp_toCircle (T := T) (fun z ↦ ((z - c) / (z - w)) • f z) c R).trans
      (hf.circleAverage_smul_div hw)

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- On the unit circle, `AddCircle.toCircle` inverts `Complex.arg`. -/
theorem toCircle_arg_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    (toCircle (Complex.arg z : AddCircle (2 * π)) : ℂ) = z := by
  let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
  have hu := Circle.exp_arg u
  simpa [u, toCircle_apply_mk, circleMap] using congrArg Subtype.val hu

/-- A Haar integral over `AddCircle (2 * π)` is the circle average over the unit circle of the
integrand composed with `Complex.arg`. -/
theorem integral_haarAddCircle_eq_circleAverage_arg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (2 * π) → E) :
    ∫ θ, g θ ∂haarAddCircle = circleAverage (fun z ↦ g (Complex.arg z)) 0 1 := by
  rw [integral_haarAddCircle, circleAverage,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  rw [zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  apply congrArg g
  apply injective_toCircle (mul_ne_zero two_ne_zero pi_ne_zero)
  simpa [toCircle_apply_mk, circleMap] using (Circle.exp_arg (Circle.exp θ)).symm

/-- An integrable function on a circle of positive period `T`, read on the unit circle of `ℂ`
through `z ↦ T / (2 * π) * arg z`, is circle integrable. -/
theorem _root_.MeasureTheory.Integrable.circleIntegrable_comp_mul_arg
    {T : ℝ} [hT : Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E} (hf : Integrable f haarAddCircle) :
    CircleIntegrable (fun z ↦ f (T / (2 * π) * Complex.arg z : ℝ)) 0 1 := by
  have hvol : Integrable f volume := by
    rw [volume_eq_smul_haarAddCircle]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hper : IntervalIntegrable (fun t : ℝ ↦ f t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.out.le, IntegrableOn]
    simpa only [Function.comp_def, zero_add] using
      (AddCircle.measurePreserving_mk T 0).integrable_comp_of_integrable hvol
  have h := hper.comp_mul_left (c := T / (2 * π))
  rw [zero_div, div_div_cancel₀ hT.out.ne'] at h
  rw [circleIntegrable_def]
  refine h.congr fun θ _ ↦ congrArg f ?_
  have hθ : circleMap 0 1 θ = toCircle ((T / (2 * π) * θ : ℝ) : AddCircle T) := by
    rw [toCircle_apply_mk, ← mul_assoc, div_mul_div_cancel₀' two_pi_pos.ne',
      div_self hT.out.ne', one_mul, Circle.coe_exp]
    simp [circleMap]
  rw [hθ, coe_mul_arg_toCircle hT.out.ne']

end AddCircle
