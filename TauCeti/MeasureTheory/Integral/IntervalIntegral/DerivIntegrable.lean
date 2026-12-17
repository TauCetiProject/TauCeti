/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Integrability and integral bounds for derivatives of `C¹` and monotone functions

The derivative of a function that is `C¹` on `[[a, b]]` is interval-integrable on `a..b`. The
within-interval derivative is continuous on the compact interval, and it agrees with `deriv`
on the interior, hence almost everywhere. The same argument makes every continuous function
of the derivative integrable on `[a, b]`. A uniformly bounded complex derivative is also
integrable on `[a, b]`, with its norm integral bounded by the positive interval length times
the uniform bound.

For a function monotone on `[a, b]`, the integral of the norm of its derivative over `[a, b]` is
at most its increment (`MonotoneOn.lintegral_enorm_deriv_le`; G. Leoni, *A First Course in
Sobolev Spaces*, 2nd ed., AMS Graduate Studies in Mathematics 181 (2017), Corollary 2.31,
p. 42).

## Provenance

Adapted from `ClosedPwC1Curve.deriv_intervalIntegrable_piece` in the AINTLIB
`LeanModularForms` development's `PaperPwC1Immersion.lean`, restated for an arbitrary function.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

/-- A continuous function of the derivative of a `C¹` curve on `[a, b]` is integrable on
`[a, b]`. The ordinary and within-interval derivatives agree away from the endpoints. -/
theorem ContDiffOn.integrableOn_Icc_comp_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hn : 1 ≤ n) {g : E → F} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g (deriv f t)) (Icc a b) := by
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
  by_cases hab : a < b
  · have hc := hg.comp_continuousOn (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) hn)
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Function.comp_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · simp [Ioo_eq_empty hab]

/-- The derivative of a function that is `C¹` on `[[a, b]]` is interval-integrable on `a..b`. -/
theorem ContDiffOn.intervalIntegrable_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (uIcc a b)) (hn : 1 ≤ n) :
    IntervalIntegrable (deriv f) volume a b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.integrableOn_Icc_comp_deriv hn continuous_id)
  · rw [uIcc_of_ge hba] at hf
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hf.integrableOn_Icc_comp_deriv hn continuous_id)).symm

/-- The integral of the derivative of a function monotone on `[a, b]` is at most its increment:
`∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ f b - f a`. For `b < a` the integral is `0`. -/
theorem MonotoneOn.lintegral_enorm_deriv_le {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Icc a b)) :
    ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ ENNReal.ofReal (f b - f a) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  have hf' : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  -- The derivative is nonnegative inside `(a, b)`, hence almost everywhere on `[a, b]`.
  have hnonneg : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv f x := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hf.derivWithin_nonneg
  have hint : IntegrableOn (deriv f) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hf'.intervalIntegrable_deriv
  have hle : ∫ x in a..b, deriv f x ≤ f b - f a := by
    have h := hf'.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (hf (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))] at h
    exact h.2
  calc ∫⁻ x in Icc a b, ‖deriv f x‖ₑ = ∫⁻ x in Icc a b, ENNReal.ofReal (deriv f x) :=
        lintegral_congr_ae (hnonneg.mono fun x hx ↦ Real.eNorm_eq_ofReal hx)
    _ = ENNReal.ofReal (∫ x in a..b, deriv f x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, intervalIntegral.integral_of_le hab,
          integral_Icc_eq_integral_Ioc]
    _ ≤ ENNReal.ofReal (f b - f a) := ENNReal.ofReal_le_ofReal hle

namespace TauCeti

variable {a b : ℝ} {φ : ℝ → ℂ}

/-- A uniformly bounded derivative is integrable on a bounded closed interval. -/
theorem integrableOn_deriv_of_norm_le {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K) :
    IntegrableOn (deriv φ) (Icc a b) :=
  Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
    (ae_restrict_of_forall_mem measurableSet_Icc hK)

/-- The integral of the derivative norm is at most the interval length times a uniform
bound on the derivative. The positive part of the length also covers empty intervals. -/
theorem setIntegral_norm_deriv_le {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K) :
    (∫ t in Icc a b, ‖deriv φ t‖) ≤ Real.toNNReal (b - a) * K := by
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun t ↦ ‖deriv φ t‖)
    (measure_Icc_lt_top (μ := volume)) (fun t ht ↦ by simpa using hK t ht)
  have hn : 0 ≤ ∫ t in Icc a b, ‖deriv φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn, Real.volume_real_Icc,
    Real.coe_toNNReal', mul_comm] using hb

end TauCeti
