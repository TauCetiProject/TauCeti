/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Gamma
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Negative moments from the Laplace transform

The negative moments of a measure `μ` on `[0, ∞)` are Mellin integrals of its Laplace transform:
for `q > 0`,

`∫ p ^ (-q) dμ(p) = Γ(q)⁻¹ ∫₀^∞ u ^ (q - 1) (∫ e^(-u p) dμ(p)) du`,

an identity in `[0, ∞]` in which an atom at `0` makes both sides infinite. If `μ` has
the Laplace transform `t ↦ exp (-c t ^ α)`, where `c > 0` and `α > 0`, the right-hand side is an
Euler integral, and every negative moment is finite and given by a quotient of Gamma values. Such a
`μ` exists only for `α ≤ 1`: for `0 < α < 1` it is a one-sided stable law of index `α`, and for
`α = 1` it is the point mass at `c`.

## Main results

* `TauCeti.lintegral_rpow_neg_eq_lintegral_laplaceTransformENN`: the negative moments as Mellin
  integrals of the Laplace transform.
* `TauCeti.RepresentsLaplace.lintegral_rpow_neg_of_exp_neg_mul_rpow`: a measure with the Laplace
  transform `t ↦ exp (-c t ^ α)`, `c > 0` and `α > 0`, has the negative moments
  `∫ p ^ (-q) = c ^ (-q / α) Γ(q / α + 1) / Γ(q + 1)`, `q ≥ 0`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014,
  (3.7.31)–(3.7.36), pp. 47–48.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- **Negative moments from the Laplace transform**: for `q > 0`,
`∫ p ^ (-q) dμ(p) = Γ(q)⁻¹ ∫₀^∞ u ^ (q - 1) 𝓛μ(u) du` in `[0, ∞]`. -/
theorem lintegral_rpow_neg_eq_lintegral_laplaceTransformENN (μ : Measure ℝ≥0) [SFinite μ] {q : ℝ}
    (hq : 0 < q) :
    ∫⁻ p, (p : ℝ≥0∞) ^ (-q) ∂μ = ENNReal.ofReal (Real.Gamma q)⁻¹ *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1)) * laplaceTransformENN μ u.toNNReal := by
  have hΓ := Real.Gamma_pos_of_pos hq
  have hswap : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1)) *
        laplaceTransformENN μ u.toNNReal =
      ∫⁻ p, ENNReal.ofReal (Real.Gamma q) * (p : ℝ≥0∞) ^ (-q) ∂μ := by
    simp_rw [← ENNReal.ofReal_coe_nnreal, ← lintegral_rpow_mul_exp_neg_mul_Ioi hq]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [laplaceTransformENN_apply, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun p ↦ ?_
    rw [Real.coe_toNNReal u hu.le, ENNReal.ofReal_mul (by positivity), neg_mul, mul_comm u]
  rw [hswap, lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hΓ.ne', ENNReal.ofReal_one, one_mul]

/-- **Negative moments of the one-sided stable laws**: a measure on `[0, ∞)` with Laplace transform
`t ↦ exp (-c t ^ α)`, `c, α > 0`, has the moments
`∫ p ^ (-q) = c ^ (-q / α) Γ(q / α + 1) / Γ(q + 1)` for all `q ≥ 0`. In particular they are finite
and the measure has no atom at `0`. -/
theorem RepresentsLaplace.lintegral_rpow_neg_of_exp_neg_mul_rpow {α c q : ℝ} {σ : Measure ℝ≥0}
    (hσ : RepresentsLaplace σ fun t ↦ Real.exp (-(c * t ^ α))) (hα : 0 < α) (hc : 0 < c)
    (hq : 0 ≤ q) :
    ∫⁻ p, (p : ℝ≥0∞) ^ (-q) ∂σ =
      ENNReal.ofReal (c ^ (-q / α) * (Real.Gamma (q / α + 1) / Real.Gamma (q + 1))) := by
  have := hσ.isFiniteMeasure
  rcases hq.eq_or_lt with rfl | hq
  · have h := hσ.laplaceTransformENN_eq 0
    simpa [Real.zero_rpow hα.ne'] using h
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(c * u ^ α)) =
      c ^ (-q / α) * (1 / α) * Real.Gamma (q / α) := by
    simp_rw [← neg_mul]
    rw [integral_rpow_mul_exp_neg_mul_rpow hα (by linarith) hc, sub_add_cancel]
  have hcongr : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1)) *
        laplaceTransformENN σ u.toNNReal =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(c * u ^ α))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [hσ.laplaceTransformENN_eq, Real.coe_toNNReal u hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_rpow_neg_eq_lintegral_laplaceTransformENN σ hq, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (hval.trans_ne (by positivity))) ?_, hval, ← ENNReal.ofReal_mul]
  · congr 1
    rw [Real.Gamma_add_one hq.ne', Real.Gamma_add_one (by positivity)]
    field_simp
  · exact (inv_pos.2 (Real.Gamma_pos_of_pos hq)).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)

end TauCeti
