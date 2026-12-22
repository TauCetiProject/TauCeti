/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Upper half-space measure and square-function measure

On a measurable space `(X, μ)`, the upper half-space `X × (0, ∞)` is realized inside `X × ℝ` with
the product measure `dμ(y) dt / t` (`TauCeti.upperHalfSpaceMeasure μ = μ.prod multHaar`). For
`F : X × ℝ → E`, `TauCeti.squareFunctionMeasure μ F` is `‖F p‖ₑ² dμ(y) dt / t`, used in BMO,
Carleson-measure, and tent-space theory.

## Main definitions

* `TauCeti.upperHalfSpaceMeasure`: the product measure `μ.prod multHaar` on `X × ℝ`.
* `TauCeti.squareFunctionMeasure`: the weighted measure `‖F p‖ₑ² dμ(y) dt / t` on `X × ℝ`.

## Main results

* `TauCeti.upperHalfSpaceMeasure_prod_apply`, `TauCeti.upperHalfSpaceMeasure_prod_Ioo`: measure
  of `s ×ˢ t` and `s ×ˢ Ioo a b`.
* `TauCeti.ae_snd_pos_upperHalfSpaceMeasure`: `upperHalfSpaceMeasure μ`-a.e. point has `0 < p.2`.
* `TauCeti.lintegral_upperHalfSpaceMeasure`, `TauCeti.upperHalfSpaceMeasure_eq_withDensity`,
  `TauCeti.lintegral_upperHalfSpaceMeasure_eq_setLIntegral`: Tonelli and `μ.prod volume` density
  formulas for `upperHalfSpaceMeasure μ`.
* `TauCeti.squareFunctionMeasure_absolutelyContinuous`, `TauCeti.squareFunctionMeasure_snd_nonpos`,
  `TauCeti.ae_snd_pos_squareFunctionMeasure`, `TauCeti.lintegral_squareFunctionMeasure`: absolute
  continuity, positive-height support, and lower integration for `squareFunctionMeasure μ F`.

## References

* R. R. Coifman, Y. Meyer and E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

section UpperHalfSpaceMeasure
variable {X : Type*} [MeasurableSpace X]

/-- The upper half-space measure `dμ(y) dt / t` on `X × (0, ∞)`, realized on `X × ℝ` as
`μ.prod multHaar`. -/
noncomputable def upperHalfSpaceMeasure (μ : Measure X) : Measure (X × ℝ) := μ.prod multHaar

/-- Unfolding lemma for `TauCeti.upperHalfSpaceMeasure`. -/
theorem upperHalfSpaceMeasure_def (μ : Measure X) :
    upperHalfSpaceMeasure μ = μ.prod multHaar := (rfl)

instance {μ : Measure X} [SFinite μ] : SFinite (upperHalfSpaceMeasure μ) := by
  rw [upperHalfSpaceMeasure_def]; infer_instance

instance {μ : Measure X} [SigmaFinite μ] : SigmaFinite (upperHalfSpaceMeasure μ) := by
  rw [upperHalfSpaceMeasure_def]; infer_instance

/-- The upper half-space measure of the zero measure is zero. -/
@[simp] theorem upperHalfSpaceMeasure_zero : upperHalfSpaceMeasure (0 : Measure X) = 0 := by
  simp [upperHalfSpaceMeasure_def]

/-- Monotonicity of `TauCeti.upperHalfSpaceMeasure` in the base measure. -/
@[gcongr] theorem upperHalfSpaceMeasure_mono {μ ν : Measure X} (h : μ ≤ ν) :
    upperHalfSpaceMeasure μ ≤ upperHalfSpaceMeasure ν := Measure.prod_mono h le_rfl

/-- Evaluation of `TauCeti.upperHalfSpaceMeasure` on a product set `s ×ˢ t`. -/
@[simp] theorem upperHalfSpaceMeasure_prod_apply (μ : Measure X) (s : Set X) (t : Set ℝ) :
    upperHalfSpaceMeasure μ (s ×ˢ t) = μ s * multHaar t := Measure.prod_prod s t

/-- `TauCeti.upperHalfSpaceMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
theorem upperHalfSpaceMeasure_snd_nonpos (μ : Measure X) :
    upperHalfSpaceMeasure μ {p : X × ℝ | p.2 ≤ 0} = 0 := by
  have hEq : {p : X × ℝ | p.2 ≤ 0} = (univ : Set X) ×ˢ Iic (0 : ℝ) := by ext p; simp
  rw [hEq, upperHalfSpaceMeasure_prod_apply, multHaar_Iic_zero, mul_zero]

/-- `upperHalfSpaceMeasure μ`-almost every point of `X × ℝ` has positive height. -/
theorem ae_snd_pos_upperHalfSpaceMeasure (μ : Measure X) :
    ∀ᵐ p ∂upperHalfSpaceMeasure μ, 0 < p.2 := by
  rw [ae_iff]; simpa [not_lt] using upperHalfSpaceMeasure_snd_nonpos μ

/-- Measure of a horizontal strip `s ×ˢ Ioo a b` under `TauCeti.upperHalfSpaceMeasure` for
`0 < a ≤ b`. -/
theorem upperHalfSpaceMeasure_prod_Ioo (μ : Measure X) (s : Set X) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    upperHalfSpaceMeasure μ (s ×ˢ Ioo a b) = μ s * ENNReal.ofReal (Real.log b - Real.log a) := by
  rw [upperHalfSpaceMeasure_prod_apply, multHaar_Ioo ha hab]

/-- Tonelli formula for `TauCeti.upperHalfSpaceMeasure` on an a.e. measurable function. -/
theorem lintegral_upperHalfSpaceMeasure {μ : Measure X}
    {f : X × ℝ → ℝ≥0∞} (hf : AEMeasurable f (upperHalfSpaceMeasure μ)) :
    ∫⁻ p, f p ∂upperHalfSpaceMeasure μ =
      ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * f (y, t)) ∂μ := by
  rw [upperHalfSpaceMeasure_def, lintegral_prod _ hf]
  simp_rw [lintegral_multHaar_eq_setLIntegral]

/-- `TauCeti.upperHalfSpaceMeasure` expressed as a density with respect to `μ.prod volume`. -/
theorem upperHalfSpaceMeasure_eq_withDensity (μ : Measure X) :
    upperHalfSpaceMeasure μ = (μ.prod volume).withDensity
      ({p : X × ℝ | 0 < p.2}.indicator fun p => (ENNReal.ofReal p.2)⁻¹) := by
  have hmeas : Measurable ((Ioi (0 : ℝ)).indicator fun t : ℝ => (ENNReal.ofReal t)⁻¹) :=
    ENNReal.measurable_ofReal.inv.indicator measurableSet_Ioi
  rw [upperHalfSpaceMeasure_def, multHaar_eq_withDensity_indicator, prod_withDensity_right hmeas]
  refine congrArg _ (funext fun p => ?_)
  by_cases hp : 0 < p.2 <;> simp [hp]

/-- Single-integral formula for `TauCeti.upperHalfSpaceMeasure` against `μ.prod volume`. -/
theorem lintegral_upperHalfSpaceMeasure_eq_setLIntegral (μ : Measure X)
    (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ p, f p ∂upperHalfSpaceMeasure μ =
      ∫⁻ p in {p : X × ℝ | 0 < p.2}, f p / ENNReal.ofReal p.2 ∂μ.prod volume := by
  have hs : MeasurableSet {p : X × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hmeas : Measurable ({p : X × ℝ | 0 < p.2}.indicator fun p => (ENNReal.ofReal p.2)⁻¹) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).inv.indicator hs
  have hfin : ∀ᵐ p ∂μ.prod volume,
      ({p : X × ℝ | 0 < p.2}.indicator fun p => (ENNReal.ofReal p.2)⁻¹) p < ⊤ :=
    ae_of_all _ fun p => by
      by_cases hp : 0 < p.2 <;> simp [hp, ENNReal.inv_lt_top, ENNReal.ofReal_pos.mpr]
  rw [upperHalfSpaceMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas hfin, ← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  by_cases hp : 0 < p.2 <;> simp [hp, div_eq_mul_inv, mul_comm]

end UpperHalfSpaceMeasure

section SquareFunctionMeasure
variable {X E : Type*} [MeasurableSpace X] [ENorm E]

/-- The square-function measure `‖F p‖ₑ² dμ(y) dt / t` on `X × ℝ`. -/
noncomputable def squareFunctionMeasure (μ : Measure X) (F : X × ℝ → E) : Measure (X × ℝ) :=
  (upperHalfSpaceMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2)

/-- Unfolding lemma for `TauCeti.squareFunctionMeasure`. -/
theorem squareFunctionMeasure_def (μ : Measure X) (F : X × ℝ → E) :
    squareFunctionMeasure μ F = (upperHalfSpaceMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2) := (rfl)

instance {μ : Measure X} [SFinite μ] {F : X × ℝ → E} : SFinite (squareFunctionMeasure μ F) := by
  rw [squareFunctionMeasure_def]; infer_instance

/-- Evaluation of `TauCeti.squareFunctionMeasure` on a null-measurable set. -/
theorem squareFunctionMeasure_apply (μ : Measure X) (F : X × ℝ → E) {s : Set (X × ℝ)}
    (hs : NullMeasurableSet s (upperHalfSpaceMeasure μ)) :
    squareFunctionMeasure μ F s = ∫⁻ p in s, ‖F p‖ₑ ^ 2 ∂upperHalfSpaceMeasure μ :=
  withDensity_apply₀ _ hs

/-- The square-function measure with respect to the zero base measure is zero. -/
@[simp] theorem squareFunctionMeasure_zero_left (F : X × ℝ → E) :
    squareFunctionMeasure (0 : Measure X) F = 0 := by simp [squareFunctionMeasure_def]

/-- The square-function measure of the zero function is zero. -/
@[simp] theorem squareFunctionMeasure_zero {E' : Type*} [TopologicalSpace E']
    [ESeminormedAddMonoid E'] (μ : Measure X) : squareFunctionMeasure μ (0 : X × ℝ → E') = 0 := by
  simp [squareFunctionMeasure_def]

/-- Monotonicity of `TauCeti.squareFunctionMeasure` under a.e. extended-norm bounds. -/
theorem squareFunctionMeasure_mono (μ : Measure X) {F G : X × ℝ → E}
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[upperHalfSpaceMeasure μ] fun p => ‖G p‖ₑ) :
    squareFunctionMeasure μ F ≤ squareFunctionMeasure μ G :=
  withDensity_mono (h.mono fun _ hp => pow_le_pow_left hp 2)

/-- Congruence of `TauCeti.squareFunctionMeasure` under a.e. equality of extended norms. -/
theorem squareFunctionMeasure_congr_ae (μ : Measure X) {F G : X × ℝ → E}
    (h : (fun p => ‖F p‖ₑ) =ᵐ[upperHalfSpaceMeasure μ] fun p => ‖G p‖ₑ) :
    squareFunctionMeasure μ F = squareFunctionMeasure μ G :=
  withDensity_congr_ae (h.mono fun _ hp => by simp [hp])

/-- `TauCeti.squareFunctionMeasure` is absolutely continuous with respect to
`TauCeti.upperHalfSpaceMeasure`. -/
theorem squareFunctionMeasure_absolutelyContinuous (μ : Measure X) (F : X × ℝ → E) :
    squareFunctionMeasure μ F ≪ upperHalfSpaceMeasure μ :=
  withDensity_absolutelyContinuous _ _

/-- `TauCeti.squareFunctionMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
theorem squareFunctionMeasure_snd_nonpos (μ : Measure X) (F : X × ℝ → E) :
    squareFunctionMeasure μ F {p : X × ℝ | p.2 ≤ 0} = 0 :=
  squareFunctionMeasure_absolutelyContinuous μ F (upperHalfSpaceMeasure_snd_nonpos μ)

/-- `squareFunctionMeasure μ F`-almost every point of `X × ℝ` has positive height. -/
theorem ae_snd_pos_squareFunctionMeasure (μ : Measure X) (F : X × ℝ → E) :
    ∀ᵐ p ∂squareFunctionMeasure μ F, 0 < p.2 :=
  (squareFunctionMeasure_absolutelyContinuous μ F).ae_le (ae_snd_pos_upperHalfSpaceMeasure μ)

/-- Lower integral against `TauCeti.squareFunctionMeasure` for a.e. measurable `‖F ·‖ₑ` and `g`. -/
theorem lintegral_squareFunctionMeasure {μ : Measure X} {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (upperHalfSpaceMeasure μ))
    {g : X × ℝ → ℝ≥0∞} (hg : AEMeasurable g (upperHalfSpaceMeasure μ)) :
    ∫⁻ p, g p ∂squareFunctionMeasure μ F =
      ∫⁻ p, ‖F p‖ₑ ^ 2 * g p ∂upperHalfSpaceMeasure μ :=
  lintegral_withDensity_eq_lintegral_mul₀ (hF.pow_const 2) hg

end SquareFunctionMeasure
end TauCeti
