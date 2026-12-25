/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign

/-!
# Local integrability for a measure weighted by a real function

Let `w` be a real function, almost everywhere strongly measurable for a measure `μ`. A function `f`
is integrable, or locally integrable, for the measure `|w| μ` exactly if `w f` is for `μ`. The
integral of `w f` for `μ` is that of `sign w • f` for `|w| μ`. No measurability of `f` is assumed.
For a locally integrable function `f`, the measure `‖f‖ μ` is locally finite.

## Main results

* `MeasureTheory.integrable_withDensity_enorm_iff_integrable_smul`: the statement for integrability.
* `MeasureTheory.integral_sign_smul_withDensity_enorm`: the change of variables
  `∫ sign w • f d(|w| μ) = ∫ w • f dμ`.
* `MeasureTheory.locallyIntegrable_withDensity_enorm_iff_locallyIntegrable_smul`: the statement for
  local integrability.
* `MeasureTheory.LocallyIntegrable.isLocallyFiniteMeasure_withDensity_enorm`: the measure `‖f‖ μ` of
  a locally integrable function `f` is locally finite.
-/

public section

open Set Topology

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {w : X → ℝ} {f : X → E}

/-- A function `f` is integrable for `|w| μ` exactly if `w f` is integrable for `μ`. -/
theorem integrable_withDensity_enorm_iff_integrable_smul (hw : AEStronglyMeasurable w μ) :
    Integrable f (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔ Integrable (fun x ↦ w x • f x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hw.eNorm (.of_forall fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm, Real.norm_eq_abs]
  have hs : AEStronglyMeasurable (fun x ↦ Real.sign (w x)) μ :=
    (TauCeti.measurable_real_sign.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable
  have hs₁ : ∀ᵐ x ∂μ, ‖Real.sign (w x)‖ ≤ 1 := .of_forall fun x ↦ Real.abs_sign_le_one (w x)
  -- Each of `|w| f` and `w f` is the product of the other one with the sign of `w`.
  constructor <;> intro h <;> refine (h.bdd_smul 1 hs hs₁).congr (.of_forall fun x ↦ ?_)
  · simp only [Pi.smul_apply', smul_smul, mul_comm (Real.sign _), Real.abs_mul_sign]
  · simp only [Pi.smul_apply', smul_smul, mul_comm (Real.sign _), Real.self_mul_sign]

/-- The integral of `sign w • f` for the measure `|w| μ` is the integral of `w • f` for `μ`. -/
theorem integral_sign_smul_withDensity_enorm (hw : AEStronglyMeasurable w μ) (f : X → E) :
    ∫ x, Real.sign (w x) • f x ∂(μ.withDensity fun x ↦ ‖w x‖ₑ) = ∫ x, w x • f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.eNorm (.of_forall fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm, Real.norm_eq_abs, smul_smul, Real.abs_mul_sign]

/-- A function `f` is locally integrable for `|w| μ` exactly if `w f` is locally integrable for
`μ`. -/
theorem locallyIntegrable_withDensity_enorm_iff_locallyIntegrable_smul [TopologicalSpace X]
    [OpensMeasurableSpace X] (hw : AEStronglyMeasurable w μ) :
    LocallyIntegrable f (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔
      LocallyIntegrable (fun x ↦ w x • f x) μ := by
  have key {U : Set X} (hU : IsOpen U) : IntegrableOn f U (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔
      IntegrableOn (fun x ↦ w x • f x) U μ := by
    rw [IntegrableOn, restrict_withDensity hU.measurableSet,
      integrable_withDensity_enorm_iff_integrable_smul hw.restrict, IntegrableOn]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩ <;>
  · rintro ⟨s, hs, hfs⟩
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
    refine ⟨U, hU.mem_nhds hxU, ?_⟩
    first
    | exact (key hU).1 (hfs.mono_set hUs)
    | exact (key hU).2 (hfs.mono_set hUs)

omit [NormedSpace ℝ E] in
/-- If `f` is locally integrable for `μ`, then the measure `‖f‖ μ` is locally finite. The measure
`μ` itself need not be. -/
theorem LocallyIntegrable.isLocallyFiniteMeasure_withDensity_enorm [TopologicalSpace X]
    [OpensMeasurableSpace X] (hf : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ‖f x‖ₑ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs, hfs⟩ := hf x
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  rw [withDensity_apply _ hU.measurableSet]
  exact (hfs.mono_set hUs).2

end MeasureTheory
