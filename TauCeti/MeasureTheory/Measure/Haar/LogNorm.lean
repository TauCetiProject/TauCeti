/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pushforward of Haar measure on `(ι → 𝕜)ˣ` under coordinatewise `log ‖·‖`

For a proper normed division ring `𝕜` over `ℝ` (such as `ℝ` or `ℂ`) and an index type `ι`, the
coordinatewise log-norm map `a ↦ fun x ↦ Real.log ‖a.val x‖` from `(ι → 𝕜)ˣ` to `ι → ℝ` pushes
any left-invariant measure `μ` on `(ι → 𝕜)ˣ` forward to a left-translation-invariant measure on
`ι → ℝ` (`MeasureTheory.Measure.isAddLeftInvariant_map_log_norm`), and preserves finiteness on
compact sets when `ι` is countable (`MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_log_norm`).

When `ι` is finite, uniqueness of additive Haar measure identifies this pushforward with a
nonnegative scalar multiple of Lebesgue measure
(`MeasureTheory.Measure.exists_map_log_norm_eq_smul_volume`). Consequently, pulling back any
Lebesgue-integrable function `f : (ι → ℝ) → E` along coordinatewise `log ‖·‖` yields a
`μ`-integrable function (`MeasureTheory.Measure.integrable_comp_log_norm`), and in particular
`a ↦ ∏ x, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹` is `μ`-integrable
(`MeasureTheory.Measure.integrable_prod_inv_one_add_log_norm_sq`).

## Main results

* `MeasureTheory.Measure.isAddLeftInvariant_map_log_norm`: the log-norm pushforward of a
  left-invariant measure on `(ι → 𝕜)ˣ` is left-translation-invariant on `ι → ℝ`.
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_log_norm`: the log-norm pushforward of a
  measure finite on compacts is finite on compacts in `ι → ℝ`.
* `MeasureTheory.Measure.exists_map_log_norm_eq_smul_volume`: for finite `ι`, the log-norm
  pushforward equals a nonnegative scalar multiple of Lebesgue measure on `ι → ℝ`.
* `MeasureTheory.Measure.integrable_comp_log_norm`: pullback of a Lebesgue-integrable function
  on `ι → ℝ` along coordinatewise `log ‖·‖` is integrable on `(ι → 𝕜)ˣ`.
* `MeasureTheory.Measure.integrable_prod_inv_one_add_log_norm_sq`: the archimedean majorant
  `a ↦ ∏ x, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹` is integrable on `(ι → 𝕜)ˣ`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean`
(`New.integrable_prod_inv_one_add_log_sq`), generalized here from `(ι → ℂ)ˣ` with `Measure.haar`
and the specific majorant `∏ x, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹` to any proper normed division
ring `𝕜` over `ℝ`, any left-invariant measure `μ` finite on compacts, and arbitrary
Lebesgue-integrable functions `f : (ι → ℝ) → E`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory.Measure

section General

variable {ι 𝕜 : Type*} [NormedDivisionRing 𝕜]
  [MeasurableSpace (ι → 𝕜)ˣ] [OpensMeasurableSpace (ι → 𝕜)ˣ]

private lemma measurable_log_norm :
    Measurable fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖ :=
  measurable_pi_iff.2 fun x ↦
    (((continuous_apply x).comp Units.continuous_val).norm).measurable.log

variable [NormedAlgebra ℝ 𝕜]

/-- Pushing a left-invariant measure on `(ι → 𝕜)ˣ` forward along coordinatewise `log ‖·‖`
yields a left-translation-invariant measure on `ι → ℝ`. -/
theorem isAddLeftInvariant_map_log_norm (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] :
    (μ.map fun a x ↦ Real.log ‖a.val x‖).IsAddLeftInvariant := by
  refine ⟨fun t ↦ ?_⟩
  have h_unit : IsUnit fun x : ι ↦ Real.exp (t x) • (1 : 𝕜) :=
    Pi.isUnit_iff.2 fun x ↦
      isUnit_iff_ne_zero.2 (smul_ne_zero (Real.exp_ne_zero _) one_ne_zero)
  have h_conj : Function.Semiconj (fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖)
      (h_unit.unit * ·) (t + ·) := by
    intro a
    ext x
    have ha : ‖a.val x‖ ≠ 0 := norm_ne_zero_iff.2 (Pi.isUnit_iff.1 a.isUnit x).ne_zero
    simp only [Pi.add_apply, Units.val_mul, Pi.mul_apply, IsUnit.unit_spec, smul_mul_assoc,
      one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.log_mul (Real.exp_ne_zero _) ha, Real.log_exp]
  have h_mul : MeasurePreserving (h_unit.unit * ·) μ μ := measurePreserving_mul_left μ _
  have h_add : Measurable fun s : ι → ℝ ↦ t + s :=
    measurable_pi_iff.2 fun x ↦ measurable_const.add (measurable_pi_apply x)
  exact ((measurable_log_norm.measurePreserving μ).of_semiconj h_mul h_conj h_add).map_eq

/-- Pushing a measure finite on compacts on `(ι → 𝕜)ˣ` forward along coordinatewise `log ‖·‖`
yields a measure finite on compacts on `ι → ℝ`, whenever `𝕜` is proper and `ι` is countable. -/
theorem isFiniteMeasureOnCompacts_map_log_norm [ProperSpace 𝕜] [Countable ι]
    (μ : Measure (ι → 𝕜)ˣ) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.map fun a x ↦ Real.log ‖a.val x‖) := by
  refine ⟨fun K hK ↦ ?_⟩
  let polar (p : (ι → ℝ) × (ι → Metric.sphere (0 : 𝕜) 1)) : (ι → 𝕜)ˣ :=
    { val := fun x ↦ Real.exp (p.1 x) • (p.2 x : 𝕜)
      inv := fun x ↦ Real.exp (-p.1 x) • (p.2 x : 𝕜)⁻¹
      val_inv := by
        ext x
        simp [smul_smul, ← Real.exp_add,
          mul_inv_cancel₀ (ne_zero_of_mem_sphere one_ne_zero (p.2 x))]
      inv_val := by
        ext x
        simp [smul_smul, ← Real.exp_add,
          inv_mul_cancel₀ (ne_zero_of_mem_sphere one_ne_zero (p.2 x))] }
  have h_polar : Continuous polar := by
    rw [Units.continuous_iff]
    refine ⟨continuous_pi fun x ↦ ?_, continuous_pi fun x ↦ ?_⟩
    · exact (Real.continuous_exp.comp ((continuous_apply x).comp continuous_fst)).smul
        (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))
    · exact (Real.continuous_exp.comp ((continuous_apply x).comp continuous_fst).neg).smul
        ((continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)).inv₀ fun p ↦
          ne_zero_of_mem_sphere one_ne_zero (p.2 x))
  have h_sub : (fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖) ⁻¹' K ⊆
      polar '' (K ×ˢ Set.univ) := by
    intro a ha
    have hθ (x : ι) : ‖a.val x‖⁻¹ • a.val x ∈ Metric.sphere (0 : 𝕜) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (Pi.isUnit_iff.1 a.isUnit x).ne_zero)]
    refine ⟨(fun x ↦ Real.log ‖a.val x‖, fun x ↦ ⟨‖a.val x‖⁻¹ • a.val x, hθ x⟩), ⟨ha, trivial⟩, ?_⟩
    ext x
    have ha_pos : 0 < ‖a.val x‖ := norm_pos_iff.2 (Pi.isUnit_iff.1 a.isUnit x).ne_zero
    simp only [polar, Real.exp_log ha_pos, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
  rw [Measure.map_apply measurable_log_norm hK.isClosed.measurableSet]
  have : CompactSpace (Metric.sphere (0 : 𝕜) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact (measure_mono h_sub).trans_lt ((hK.prod isCompact_univ).image h_polar).measure_lt_top

end General

section Fintype

variable {ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] [ProperSpace 𝕜]
  [MeasurableSpace (ι → 𝕜)ˣ] [OpensMeasurableSpace (ι → 𝕜)ˣ]

/-- For a finite index type `ι` and a proper normed division ring `𝕜` over `ℝ`, the coordinatewise
log-norm pushforward of a left-invariant measure `μ` finite on compacts on `(ι → 𝕜)ˣ` is a scalar
multiple of Lebesgue measure on `ι → ℝ`. -/
theorem exists_map_log_norm_eq_smul_volume (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃ c : ℝ≥0, μ.map (fun a x ↦ Real.log ‖a.val x‖) = c • volume := by
  have : (μ.map fun a x ↦ Real.log ‖a.val x‖).IsAddLeftInvariant :=
    μ.isAddLeftInvariant_map_log_norm
  have : IsFiniteMeasureOnCompacts (μ.map fun a x ↦ Real.log ‖a.val x‖) :=
    μ.isFiniteMeasureOnCompacts_map_log_norm
  exact ⟨_, (μ.map fun a x ↦ Real.log ‖a.val x‖).isAddLeftInvariant_eq_smul volume⟩

/-- Pulling back a Lebesgue-integrable function `f : (ι → ℝ) → E` along coordinatewise `log ‖·‖`
yields an integrable function on `(ι → 𝕜)ˣ` for any left-invariant measure `μ` finite on
compacts. -/
theorem integrable_comp_log_norm (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E} (hf : Integrable f volume) :
    Integrable (fun a : (ι → 𝕜)ˣ ↦ f (fun x ↦ Real.log ‖a.val x‖)) μ := by
  obtain ⟨c, hc⟩ := μ.exists_map_log_norm_eq_smul_volume
  have h_int : Integrable f (μ.map fun a x ↦ Real.log ‖a.val x‖) := by
    rw [hc]
    exact hf.smul_measure_nnreal
  exact h_int.comp_measurable measurable_log_norm

/-- The archimedean majorant `a ↦ ∏ x, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹` on `(ι → 𝕜)ˣ` is
integrable for any left-invariant measure `μ` finite on compacts (in particular, Haar measure). -/
theorem integrable_prod_inv_one_add_log_norm_sq (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun a : (ι → 𝕜)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹) μ :=
  μ.integrable_comp_log_norm (Integrable.fintype_prod fun _ ↦ integrable_inv_one_add_sq)

end Fintype

end MeasureTheory.Measure
