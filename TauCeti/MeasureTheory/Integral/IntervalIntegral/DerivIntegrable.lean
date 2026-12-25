/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Integrability and integral bounds for derivatives on intervals

The derivative of a function that is `C¹` on `[[a, b]]` is interval-integrable on `a..b`. The
within-interval derivative is continuous on the compact interval, and it agrees with `deriv`
on the interior. The two endpoints each have finite measure, so any continuous function of
the derivative is integrable on `[a, b]` for every locally finite measure.

For a function monotone on `[a, b]`, the integral of the norm of its derivative over `[a, b]` is
at most its increment (`MonotoneOn.lintegral_enorm_deriv_le`; G. Leoni, *A First Course in
Sobolev Spaces*, 2nd ed., AMS Graduate Studies in Mathematics 181 (2017), Corollary 2.31,
p. 42). Consequently, for a family of functions monotone on `[a, b]` with arbitrarily small
increments, every common lower bound of their derivatives is almost everywhere nonpositive on
`(a, b)` (`TauCeti.ae_nonpos_of_forall_le_deriv`).

For a Banach-valued Lipschitz curve differentiable off a countable set,
`LipschitzOnWith.norm_sub_sub_setIntegral_deriv_le` bounds the error in recovering the
increment by integrating the derivative over a measurable subset of the interval.
The bound is the Lipschitz constant times the omitted length.

## Provenance

Adapted from `ClosedPwC1Curve.deriv_intervalIntegrable_piece` in the AINTLIB
`LeanModularForms` development's `PaperPwC1Immersion.lean`, restated for an arbitrary function.

## References

Sources for the reduced-action development:
[LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions) and the
[Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- A continuous function of the derivative of a `C¹` curve on `[a, b]` is integrable on
`[a, b]` for any locally finite measure. -/
theorem ContDiffOn.integrableOn_Icc_comp_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hn : 1 ≤ n) {g : E → F} (hg : Continuous g)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] :
    IntegrableOn (fun t ↦ g (deriv f t)) (Icc a b) μ := by
  by_cases hab : a ≤ b
  · have hInterior : IntegrableOn (fun t ↦ g (deriv f t)) (Ioo a b) μ := by
      by_cases hlt : a < b
      · have hc := hg.comp_continuousOn (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) hn)
        refine ((hc.integrableOn_Icc (μ := μ)).mono_set Ioo_subset_Icc_self).congr_fun
          ?_ measurableSet_Ioo
        intro t ht
        simp only [Function.comp_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      · simp [Ioo_eq_empty hlt]
    rw [← Ioo_union_both hab, ← singleton_union]
    exact hInterior.union (IntegrableOn.union
      (integrableOn_singleton (hx := isCompact_singleton.measure_lt_top))
      (integrableOn_singleton (hx := isCompact_singleton.measure_lt_top)))
  · simp [Icc_eq_empty hab]

/-- A continuous function of the derivative of a `C¹` curve on `[[a, b]]` is interval integrable
on `a..b` for every locally finite measure. -/
theorem ContDiffOn.intervalIntegrable_comp_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (uIcc a b)) (hn : 1 ≤ n) {g : E → F} (hg : Continuous g)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] :
    IntervalIntegrable (fun t ↦ g (deriv f t)) μ a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_Icc_comp_deriv hn hg).mono_set uIoc_subset_uIcc)

/-- The derivative of a function that is `C¹` on `[[a, b]]` is interval integrable on `a..b`
for every locally finite measure. -/
theorem ContDiffOn.intervalIntegrable_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (uIcc a b)) (hn : 1 ≤ n)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] :
    IntervalIntegrable (deriv f) μ a b :=
  hf.intervalIntegrable_comp_deriv hn continuous_id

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

open Filter
open scoped Topology

/-- If a family of functions monotone on `[a, b]` has members of arbitrarily small increment
`g j b - g j a`, then at almost every point of `(a, b)` every common lower bound of their
derivatives is nonpositive. -/
theorem ae_nonpos_of_forall_le_deriv {a b : ℝ} {J : Type*} {g : J → ℝ → ℝ}
    (hg : ∀ j, MonotoneOn (g j) (Icc a b)) (hinc : ∀ ε > 0, ∃ j, g j b - g j a < ε) :
    ∀ᵐ x, x ∈ Ioo a b → ∀ d, (∀ j, d ≤ deriv (g j) x) → d ≤ 0 := by
  choose j hj using fun n : ℕ ↦ hinc ((n : ℝ) + 1)⁻¹ (by positivity)
  have hint (n : ℕ) : ∫⁻ x in Icc a b, ENNReal.ofReal (deriv (g (j n)) x) ≤
      ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    exact (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (deriv (g (j n)) x)).trans
      ((hg (j n)).lintegral_enorm_deriv_le.trans (ENNReal.ofReal_le_ofReal (hj n).le))
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero : ∫⁻ x in Icc a b, ⨅ n, ENNReal.ofReal (deriv (g (j n)) x) = 0 :=
    nonpos_iff_eq_zero.1 <| ge_of_tendsto' hlim fun n ↦
      (lintegral_mono fun x ↦ iInf_le _ n).trans (hint n)
  rw [lintegral_eq_zero_iff (.iInf fun n ↦ (measurable_deriv _).ennreal_ofReal),
    EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hzero
  filter_upwards [hzero] with x hx hxab d hd
  rw [← ENNReal.ofReal_eq_zero, ← nonpos_iff_eq_zero]
  exact (le_iInf fun n ↦ ENNReal.ofReal_le_ofReal (hd (j n))).trans_eq
    (hx (Ioo_subset_Icc_self hxab))

end TauCeti

namespace LipschitzOnWith

open scoped NNReal

variable {a b : ℝ} {s : Set ℝ} {K : ℝ≥0}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E}

/-- For a Lipschitz curve differentiable off a countable set, integrating its derivative
over a measurable subset recovers the increment up to the Lipschitz cost of the omission. -/
theorem norm_sub_sub_setIntegral_deriv_le (hf : LipschitzOnWith K f (Icc a b))
    (hab : a ≤ b) {t : Set ℝ} (ht : t.Countable)
    (hd : ∀ x ∈ Ioo a b \ t, DifferentiableAt ℝ f x)
    (hs : MeasurableSet s) (hsub : s ⊆ Icc a b) :
    ‖f b - f a - ∫ x in s, deriv f x‖ ≤ K * volume.real (Icc a b \ s) := by
  have hbound : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv f x‖ ≤ K := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hf
  have hi := IntegrableOn.of_bound measure_Icc_lt_top
    (stronglyMeasurable_deriv f).aestronglyMeasurable K hbound
  have he := integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab ht hf.continuousOn
    (fun x hx ↦ (hd x hx).hasDerivAt) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc] at he
  rw [← he, ← setIntegral_sdiff hs hi hsub]
  exact norm_setIntegral_le_of_norm_le_const_ae
    (measure_lt_top_mono sdiff_subset measure_Icc_lt_top)
    (hbound.filter_mono (ae_mono (Measure.restrict_mono_set _ sdiff_subset)))

end LipschitzOnWith
