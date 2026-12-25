/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.NumberTheory.LSeries.Continuity

/-!
# Integrating a Dirichlet series against a kernel along a vertical line

Along a vertical line `s + i t`, a Dirichlet series is continuous and bounded by
`∑' n, ‖LSeries.term a s n‖` where it converges absolutely at `s`, and it vanishes identically
otherwise. So against any kernel `K` integrable for a measure `μ` on the height `t`, the product
`t ↦ LSeries a (s + i t) * K t` is `μ`-integrable, and when `LSeriesSummable a s` the integral may
be computed term by term (`MeasureTheory.integral_tsum`).

The measure is arbitrary: Lebesgue measure on the whole line gives the absolutely convergent
Perron and Riesz inversion formulas, and its restriction to a segment `Set.Ioc (-T) T` gives the
truncated Perron formula.

## Main results

* `TauCeti.LSeries.integrable_vertical_mul`: a Dirichlet series along a vertical line times an
  integrable kernel is integrable.
* `TauCeti.LSeries.integral_vertical_mul_eq_tsum_integral`: where the series converges absolutely,
  it integrates against an integrable kernel term by term.
-/

public section

namespace TauCeti.LSeries

open Complex MeasureTheory

/-- The termwise lower integrals of `‖term a (s + i t) n * K t‖` have finite total sum for a
`μ`-integrable kernel `K`, where the `L`-series converges absolutely at `s`. This is the `L¹`
hypothesis of `MeasureTheory.integral_tsum`. -/
private theorem lintegral_norm_term_vertical_mul_ne_top {a : ℕ → ℂ} {s : ℂ} {K : ℝ → ℂ}
    {μ : Measure ℝ} (hK : Integrable K μ) (h : LSeriesSummable a s) :
    ∑' n : ℕ, ∫⁻ t, ‖LSeries.term a (s + t * I) n * K t‖ₑ ∂μ ≠ ⊤ := by
  set I0 : ENNReal := ∫⁻ t, ‖K t‖ₑ ∂μ
  have hI0 : I0 < ⊤ := hK.hasFiniteIntegral
  have hstep : ∀ n : ℕ, ∫⁻ t, ‖LSeries.term a (s + t * I) n * K t‖ₑ ∂μ ≤
      ‖LSeries.term a s n‖ₑ * I0 := by
    intro n
    have hle : ∀ t : ℝ, ‖LSeries.term a (s + t * I) n * K t‖ₑ ≤
        ‖LSeries.term a s n‖ₑ * ‖K t‖ₑ := fun t ↦ by
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
      exact LSeries.norm_term_le_of_re_le_re a (by simp) n
    calc ∫⁻ t, ‖LSeries.term a (s + t * I) n * K t‖ₑ ∂μ
        ≤ ∫⁻ t, ‖LSeries.term a s n‖ₑ * ‖K t‖ₑ ∂μ := lintegral_mono hle
      _ = ‖LSeries.term a s n‖ₑ * I0 :=
          lintegral_const_mul'' _ hK.aestronglyMeasurable.eNorm
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hI0
  have hfin : ∑' n : ℕ, ‖LSeries.term a s n‖ₑ =
      ENNReal.ofReal (∑' n : ℕ, ‖LSeries.term a s n‖) := by
    simp_rw [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h.norm).symm
  rw [hfin]
  exact ENNReal.ofReal_lt_top

/-- Against a `μ`-integrable kernel `K`, a Dirichlet series along the vertical line `s + i t`
gives a `μ`-integrable function of the height `t`. No summability hypothesis is needed: when
`LSeriesSummable a s` fails, `LSeries a` vanishes along the whole line. -/
theorem integrable_vertical_mul (a : ℕ → ℂ) (s : ℂ) {K : ℝ → ℂ} {μ : Measure ℝ}
    (hK : Integrable K μ) :
    Integrable (fun t : ℝ ↦ LSeries a (s + t * I) * K t) μ := by
  by_cases h : LSeriesSummable a s
  · exact hK.bdd_mul (continuous_vertical a s).aestronglyMeasurable
      (.of_forall fun t ↦ h.norm_LSeries_le (by simp))
  · have hzero : (fun t : ℝ ↦ LSeries a (s + t * I) * K t) = 0 := by
      ext t
      have hz : LSeries a (s + t * I) = 0 :=
        LSeries.eq_zero_of_not_LSeriesSummable _ _ fun hs ↦
          h ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp hs)
      simp [hz]
    rw [hzero]
    exact integrable_zero ℝ ℂ μ

/-- **Termwise integration along a vertical line**: if `LSeriesSummable a s` and `K` is
`μ`-integrable, then integrating `LSeries a (s + i t) * K t` over the height `t` against `μ` is
the same as integrating term by term. -/
theorem integral_vertical_mul_eq_tsum_integral {a : ℕ → ℂ} {s : ℂ} {K : ℝ → ℂ}
    {μ : Measure ℝ} (hK : Integrable K μ) (h : LSeriesSummable a s) :
    ∫ t, LSeries a (s + t * I) * K t ∂μ =
      ∑' n : ℕ, ∫ t, LSeries.term a (s + t * I) n * K t ∂μ := by
  have htsum : ∀ t : ℝ, LSeries a (s + t * I) * K t =
      ∑' n : ℕ, LSeries.term a (s + t * I) n * K t :=
    fun t ↦ tsum_mul_right.symm
  simp_rw [htsum]
  exact MeasureTheory.integral_tsum (fun n ↦
    (continuous_term_vertical a s n).aestronglyMeasurable.mul hK.aestronglyMeasurable)
    (lintegral_norm_term_vertical_mul_ne_top hK h)

end TauCeti.LSeries
