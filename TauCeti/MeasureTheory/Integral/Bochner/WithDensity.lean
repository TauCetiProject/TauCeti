/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrals against a measure with density

This file treats integration against a measure with an extended nonnegative density, weighting by
`ENNReal.toReal`; the part where the density is infinite contributes zero. It then treats a measure
`μ.withDensity (fun x => ENNReal.ofReal (ρ x))` presented by a real-valued density `ρ` that is
nonnegative almost everywhere. Mathlib's integrability and integral lemmas for `withDensity` are
stated for an `ℝ≥0∞`- or `ℝ≥0`-valued density, so applying them to such a measure needs the step
`ENNReal.toReal (ENNReal.ofReal (ρ x)) = ρ x` each time. The lemmas here take that step once. For a
real function `w` of any sign, it also treats the measure `|w| μ`, with density `‖w x‖ₑ`.

## Main results

* `MeasureTheory.Integrable.integral_withDensity_eq_integral_toReal_smul`: for a function
  integrable against `μ.withDensity w` with `w` almost everywhere measurable, its integral is the
  integral against `μ` weighted by `(w x).toReal`; the part where `w` is infinite contributes zero;
* `TauCeti.MeasureTheory.integrable_withDensity_eNorm_iff_integrable_smul`: a function `g` is
  integrable for the measure `|w| μ` iff `w • g` is integrable for `μ`;
* `TauCeti.MeasureTheory.integral_sign_smul_withDensity_eNorm`: the change of variables
  `∫ sign w • g d(|w| μ) = ∫ w • g dμ`;
* `TauCeti.MeasureTheory.integral_withDensity_add`: an integral against `μ.withDensity w + σ` is
  the `(w x).toReal`-weighted integral against `μ` plus the integral against `σ`;
* `TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff`: a function is integrable against the
  measure iff its scalar product with `ρ` is integrable against `μ`;
* `TauCeti.MeasureTheory.integrable_of_eq_withDensity`: if the measure is finite, `ρ` is integrable
  against `μ`;
* `TauCeti.MeasureTheory.integrable_max_zero_of_isFiniteMeasure_withDensity_ofReal`: if the measure
  is finite, for `ρ` of any sign, the positive part of `ρ` is integrable against `μ`;
* `MeasureTheory.Integrable.div_withDensity_ofReal` gives integrability of a density ratio
  under the denominator's law.
* `TauCeti.MeasureTheory.integral_withDensity_ofReal`: integration against the measure is
  integration of the `ρ`-weighted integrand against `μ`;
* `TauCeti.MeasureTheory.aemeasurable_ofReal_inv_integral_mul`: a real function divided by its
  integral is an almost everywhere measurable density, for every function;
* `TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal`: if `ρ` has integral `1`, the
  measure is a probability measure;
* `TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul`: the same for a
  density of any sign, weighted by its positive part;
* `TauCeti.MeasureTheory.measureReal_withDensity_ofReal`: the real mass of a null-measurable set is
  the integral of `ρ` over it.
-/

public section

open MeasureTheory

open scoped ENNReal

/-- An integrable function against `μ.withDensity w` can be integrated by weighting with
`w.toReal`, even when `w` is infinite on a set of positive `μ`-measure. -/
theorem MeasureTheory.Integrable.integral_withDensity_eq_integral_toReal_smul
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {w : α → ℝ≥0∞} {g : α → F}
    (hg : Integrable g (μ.withDensity w)) (hw : AEMeasurable w μ) :
    ∫ x, g x ∂(μ.withDensity w) = ∫ x, (w x).toReal • g x ∂μ := by
  wlog hm : Measurable w generalizing w
  · have heq : w =ᵐ[μ] hw.mk w := hw.ae_eq_mk
    rw [withDensity_congr_ae heq] at hg ⊢
    refine (this hg hw.measurable_mk.aemeasurable hw.measurable_mk).trans ?_
    exact integral_congr_ae (heq.mono fun x hx ↦ congrArg (fun t : ℝ≥0∞ ↦ t.toReal • g x) hx.symm)
  let s : Set α := {x | w x < ∞}
  have hs : MeasurableSet s := measurableSet_lt hm measurable_const
  have eq_top_of_not_mem (x : α) (hx : x ∉ s) : w x = ∞ := top_unique (not_lt.mp hx)
  have hzero : (∫ x in sᶜ, g x ∂(μ.withDensity w)) = 0 := by
    rw [restrict_withDensity hs.compl,
      withDensity_congr_ae ((ae_restrict_mem hs.compl).mono eq_top_of_not_mem), withDensity_const]
    simp only [integral_smul_measure, ENNReal.toReal_top, zero_smul]
  rw [← integral_add_compl hs hg, hzero, add_zero]
  calc
    _ = ∫ x in s, (w x).toReal • g x ∂μ :=
      setIntegral_withDensity_eq_setIntegral_toReal_smul hm (ae_restrict_mem hs) g hs
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [eq_top_of_not_mem x hx, ENNReal.toReal_top, zero_smul]

namespace TauCeti

namespace MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} {g : α → F} {ρ : α → ℝ} {s : Set α}

/-- A function `g` is integrable for `|w| μ` exactly if `w g` is integrable for `μ`. -/
theorem integrable_withDensity_eNorm_iff_integrable_smul {w : α → ℝ}
    (hw : AEStronglyMeasurable w μ) :
    Integrable g (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔ Integrable (fun x ↦ w x • g x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hw.eNorm (.of_forall fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm, Real.norm_eq_abs]
  exact (_root_.MeasureTheory.integrable_smul_iff_abs_smul hw).symm

/-- The integral of `sign w • g` for the measure `|w| μ` is the integral of `w • g` for `μ`. -/
theorem integral_sign_smul_withDensity_eNorm {w : α → ℝ}
    (hw : AEStronglyMeasurable w μ) (g : α → F) :
    ∫ x, Real.sign (w x) • g x ∂(μ.withDensity fun x ↦ ‖w x‖ₑ) = ∫ x, w x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.eNorm (.of_forall fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm, Real.norm_eq_abs, smul_smul, Real.abs_mul_sign]

/-- An integral against `μ.withDensity w + σ` splits into the `(w x).toReal`-weighted integral
against `μ` and the integral against `σ`. -/
theorem integral_withDensity_add {σ : Measure α} {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_lt : ∀ᵐ x ∂μ, w x < ∞) (hg : Integrable g (μ.withDensity w + σ)) :
    ∫ x, g x ∂(μ.withDensity w + σ) = ∫ x, (w x).toReal • g x ∂μ + ∫ x, g x ∂σ := by
  rw [integral_add_measure (hg.mono_measure (Measure.le_add_right le_rfl))
    (hg.mono_measure (Measure.le_add_left le_rfl)),
    integral_withDensity_eq_integral_toReal_smul₀ hw hw_lt]

/-- For a measure presented by a real-valued density `ρ`, a function is integrable iff its scalar
product with `ρ` is integrable against the reference measure. The density need only be nonnegative
a.e.; the `ℝ≥0∞`-valued density used in the presentation is its `ENNReal.ofReal` lift. -/
theorem integrable_withDensity_ofReal_iff (hρ : AEMeasurable ρ μ) (hnn : 0 ≤ᵐ[μ] ρ) :
    Integrable g (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) ↔
      Integrable (fun x => ρ x • g x) μ := by
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal hlt]
  refine integrable_congr ?_
  filter_upwards [hnn] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- A nonnegative real density presenting a finite measure is integrable against the
reference measure. -/
theorem integrable_of_eq_withDensity {ν : Measure α} [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (ρ x)) (hρ : AEMeasurable ρ μ)
    (hnn : 0 ≤ᵐ[μ] ρ) : Integrable ρ μ := by
  have h1 : Integrable (fun _ => (1 : ℝ)) ν := integrable_const 1
  rw [hν, integrable_withDensity_ofReal_iff hρ hnn] at h1
  simpa using h1

/-- If the measure with density `ENNReal.ofReal ∘ ρ` is finite, for a real-valued function `ρ` of
any sign, then the positive part of `ρ` is integrable against the reference measure. For
nonnegative `ρ` see `TauCeti.MeasureTheory.integrable_of_eq_withDensity`. -/
theorem integrable_max_zero_of_isFiniteMeasure_withDensity_ofReal (hρ : AEMeasurable ρ μ)
    [IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x))] :
    Integrable (fun x ↦ max (ρ x) 0) μ := by
  simpa only [ENNReal.toReal_ofReal'] using integrable_toReal_of_lintegral_ne_top
    hρ.ennreal_ofReal (isFiniteMeasure_withDensity_iff.1 inferInstance)

/-- For an integrable numerator, the ratio `q / p` is integrable under the measure with
density `ENNReal.ofReal ∘ p`, which ignores the set where `p` is nonpositive. -/
theorem _root_.MeasureTheory.Integrable.div_withDensity_ofReal {q p : α → ℝ} (hq : Integrable q μ)
    (hp : AEMeasurable p μ) :
    Integrable (fun x ↦ q x / p x) (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  rw [integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hq.mono (hp.ennreal_ofReal.ennreal_toReal.smul
    (hq.aemeasurable.div hp)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < p x
  · rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul, mul_div_cancel₀ _ hx.ne']
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]

/-- For a measure presented by a real-valued density `ρ`, integration is integration of the
`ρ`-weighted integrand against the reference measure. This is the integral counterpart of
`TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff`, and it needs no integrability
hypothesis: when the integrand is not integrable both sides are `0`.

It specializes Mathlib's `integral_withDensity_eq_integral_toReal_smul₀` to densities of the form
`ENNReal.ofReal ∘ ρ`, where the `toReal` of the density reduces to `ρ` itself. -/
theorem integral_withDensity_ofReal (hρ : AEMeasurable ρ μ) (hnn : 0 ≤ᵐ[μ] ρ) (g : α → F) :
    ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, ρ x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- The density `ENNReal.ofReal ((∫ y, f y ∂μ)⁻¹ * f x)` is almost everywhere measurable for every
real function `f`: if `f` is not integrable, then its integral is zero by convention, and so is the
density. -/
theorem aemeasurable_ofReal_inv_integral_mul (f : α → ℝ) (μ : Measure α) :
    AEMeasurable (fun x ↦ ENNReal.ofReal ((∫ y, f y ∂μ)⁻¹ * f x)) μ := by
  by_cases hf : Integrable f μ
  · exact (hf.aemeasurable.const_mul _).ennreal_ofReal
  · simp [integral_undef hf]

/-- A density that is nonnegative almost everywhere and has integral `1` is the density of a
probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal (hnn : 0 ≤ᵐ[μ] ρ) (hρ : ∫ x, ρ x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (ρ x)) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one hρ) hnn, hρ, ENNReal.ofReal_one]⟩

/-- Integration against the measure with density `ENNReal.ofReal ∘ ρ`, for a real-valued function
`ρ` of any sign, is integration of the `max ρ 0`-weighted integrand against the reference measure.
Unlike `TauCeti.MeasureTheory.integral_withDensity_ofReal`, it needs no nonnegativity. -/
theorem integral_withDensity_ofReal_eq_integral_max_smul (hρ : AEMeasurable ρ μ) (g : α → F) :
    ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, max (ρ x) 0 • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

/-- Integrating a density that is nonnegative and measurable on `s` computes the real mass of `s`
under the measure presented by that density. The set `s` need only be null-measurable for the
reference measure. The nonnegativity and measurability hypotheses are only local to `s`, and no
integrability is needed: when the integral is infinite both sides are `0`. -/
theorem measureReal_withDensity_ofReal (hnn : 0 ≤ᵐ[μ.restrict s] ρ)
    (hs : NullMeasurableSet s μ) (hρ : AEMeasurable ρ (μ.restrict s)) :
    (μ.withDensity (fun x => ENNReal.ofReal (ρ x))).real s = ∫ x in s, ρ x ∂μ := by
  rw [measureReal_def, withDensity_apply₀ _ hs,
    integral_eq_lintegral_of_nonneg_ae hnn hρ.aestronglyMeasurable]

end MeasureTheory

end TauCeti
