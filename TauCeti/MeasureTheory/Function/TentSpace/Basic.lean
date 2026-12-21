/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tent spaces: the upper half-space measure

On a measurable space `(X, μ)`, the upper half-space `X × (0, ∞)` is realized inside `X × ℝ` with
`d(tentMeasure μ)(y, t) = dμ(y) dt / t` (`TauCeti.Carleson.tentMeasure`). For `F : X × ℝ → E`,
`TauCeti.Carleson.tentL2Measure μ F` is `‖F p‖ₑ² d(tentMeasure μ)(p)` for tent spaces.

## Main results

* `TauCeti.Carleson.tentMeasure_prod_apply`, `TauCeti.Carleson.tentMeasure_prod_Ioo`: measure of
  `s ×ˢ t` and `s ×ˢ Ioo a b`.
* `TauCeti.Carleson.ae_snd_pos_tentMeasure`: `tentMeasure μ`-a.e. point has `0 < p.2`.
* `TauCeti.Carleson.lintegral_tentMeasure`: Tonelli formula for `tentMeasure μ`.

## References

* R. R. Coifman, Y. Meyer and E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

namespace TauCeti.Carleson

open MeasureTheory Set
open scoped ENNReal

section TentMeasure
variable {X : Type*} [MeasurableSpace X]

/-- The upper half-space measure `dμ(y) dt / t` on `X × (0, ∞)`, realized on `X × ℝ`. -/
noncomputable def tentMeasure (μ : Measure X) : Measure (X × ℝ) :=
  μ.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => (ENNReal.ofReal t)⁻¹))

/-- Unfolding lemma for `TauCeti.Carleson.tentMeasure`. -/
theorem tentMeasure_def (μ : Measure X) : tentMeasure μ =
    μ.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => (ENNReal.ofReal t)⁻¹)) := (rfl)

instance {μ : Measure X} [SFinite μ] : SFinite (tentMeasure μ) := by
  rw [tentMeasure_def]; infer_instance

/-- The upper half-space measure of the zero measure is zero. -/
@[simp] theorem tentMeasure_zero : tentMeasure (0 : Measure X) = 0 := by simp [tentMeasure_def]

/-- Monotonicity of `TauCeti.Carleson.tentMeasure` in the base measure. -/
@[gcongr] theorem tentMeasure_mono {μ ν : Measure X} (h : μ ≤ ν) : tentMeasure μ ≤ tentMeasure ν :=
  Measure.prod_mono h le_rfl

/-- Evaluation of `TauCeti.Carleson.tentMeasure` on a product set `s ×ˢ t`. -/
theorem tentMeasure_prod_apply (μ : Measure X) (s : Set X) (t : Set ℝ) :
    tentMeasure μ (s ×ˢ t) = μ s * ∫⁻ r in t ∩ Ioi 0, (ENNReal.ofReal r)⁻¹ := by
  rw [tentMeasure_def, Measure.prod_prod, withDensity_apply',
    Measure.restrict_restrict' measurableSet_Ioi]

/-- `TauCeti.Carleson.tentMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
theorem tentMeasure_snd_nonpos (μ : Measure X) : tentMeasure μ {p : X × ℝ | p.2 ≤ 0} = 0 := by
  have hEq : {p : X × ℝ | p.2 ≤ 0} = (univ : Set X) ×ˢ Iic (0 : ℝ) := by ext p; simp
  have hinter : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
    ext t; exact ⟨fun ⟨h1, h2⟩ => h2.not_ge h1, False.elim⟩
  rw [hEq, tentMeasure_prod_apply, hinter, Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- `tentMeasure μ`-almost every point of `X × ℝ` has positive height. -/
theorem ae_snd_pos_tentMeasure (μ : Measure X) : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
  rw [ae_iff]; simpa [not_lt] using tentMeasure_snd_nonpos μ

/-- Measure of a horizontal strip `s ×ˢ Ioo a b` under `TauCeti.Carleson.tentMeasure`. -/
theorem tentMeasure_prod_Ioo (μ : Measure X) (s : Set X) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    tentMeasure μ (s ×ˢ Ioo a b) = μ s * ENNReal.ofReal (Real.log (b / a)) := by
  rcases le_or_gt a b with hab | hba
  · rw [tentMeasure_prod_apply, inter_eq_left.mpr fun t (ht : t ∈ Ioo a b) => ha.trans ht.1]
    congr 1
    have hcongr : ∀ᵐ t ∂volume.restrict (Ioo a b), (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (ENNReal.ofReal_inv_of_pos (ha.trans ht.1)).symm
    have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo a b) volume :=
      (continuousOn_inv₀.mono fun t (ht : t ∈ Icc a b) =>
        (ha.trans_le ht.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => inv_nonneg.mpr (ha.trans ht.1).le),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (ha.trans_le hab)]
  · rw [Ioo_eq_empty_of_le hba.le, prod_empty, measure_empty,
      ENNReal.ofReal_eq_zero.mpr
        (Real.log_nonpos (div_nonneg hb ha.le) ((div_le_one ha).mpr hba.le)), mul_zero]

/-- Tonelli formula for an a.e.-measurable function under `TauCeti.Carleson.tentMeasure`. -/
theorem lintegral_tentMeasure (μ : Measure X) {f : X × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (tentMeasure μ)) : ∫⁻ p, f p ∂tentMeasure μ =
      ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t)⁻¹ * f (y, t)) ∂μ := by
  rw [tentMeasure_def, lintegral_prod _ hf]
  have hfin : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (ENNReal.ofReal t)⁻¹ < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); simp [ht]
  exact lintegral_congr fun y => lintegral_withDensity_eq_lintegral_mul_non_measurable _
    ENNReal.measurable_ofReal.inv hfin (fun t => f (y, t))

end TentMeasure

section TentL2Measure
variable {X E : Type*} [MeasurableSpace X] [ENorm E]

/-- The square-function measure `‖F p‖ₑ² d(tentMeasure μ)(p)` on `X × ℝ`. -/
noncomputable def tentL2Measure (μ : Measure X) (F : X × ℝ → E) : Measure (X × ℝ) :=
  (tentMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2)

/-- Unfolding lemma for `TauCeti.Carleson.tentL2Measure`. -/
theorem tentL2Measure_def (μ : Measure X) (F : X × ℝ → E) :
    tentL2Measure μ F = (tentMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2) := (rfl)

instance {μ : Measure X} [SFinite μ] {F : X × ℝ → E} : SFinite (tentL2Measure μ F) := by
  rw [tentL2Measure_def]; infer_instance

/-- Evaluation of `TauCeti.Carleson.tentL2Measure` on a null-measurable set. -/
theorem tentL2Measure_apply (μ : Measure X) (F : X × ℝ → E) {s : Set (X × ℝ)}
    (hs : NullMeasurableSet s (tentMeasure μ)) :
    tentL2Measure μ F s = ∫⁻ p in s, ‖F p‖ₑ ^ 2 ∂tentMeasure μ := withDensity_apply₀ _ hs

/-- The square-function measure with respect to the zero base measure is zero. -/
@[simp] theorem tentL2Measure_zero_left (F : X × ℝ → E) :
    tentL2Measure (0 : Measure X) F = 0 := by simp [tentL2Measure_def]

/-- The square-function measure of the zero function is zero. -/
@[simp] theorem tentL2Measure_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) : tentL2Measure μ (0 : X × ℝ → E') = 0 := by simp [tentL2Measure_def]

/-- Monotonicity of `TauCeti.Carleson.tentL2Measure` under a.e. extended-norm bounds. -/
theorem tentL2Measure_mono (μ : Measure X) {F G : X × ℝ → E}
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[tentMeasure μ] fun p => ‖G p‖ₑ) :
    tentL2Measure μ F ≤ tentL2Measure μ G :=
  withDensity_mono (h.mono fun _ hp => pow_le_pow_left hp 2)

/-- Congruence of `TauCeti.Carleson.tentL2Measure` under a.e. equality of extended norms. -/
theorem tentL2Measure_congr_ae (μ : Measure X) {F G : X × ℝ → E}
    (h : (fun p => ‖F p‖ₑ) =ᵐ[tentMeasure μ] fun p => ‖G p‖ₑ) :
    tentL2Measure μ F = tentL2Measure μ G := withDensity_congr_ae (h.mono fun _ hp => by simp [hp])

end TentL2Measure
end TauCeti.Carleson
