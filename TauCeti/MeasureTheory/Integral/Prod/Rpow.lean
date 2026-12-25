/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Integral

/-!
# Integrability of real powers of a partial integral

Let `F` be a positive integrable function on a product of two finite measure spaces, and `p` a real
exponent. If `F ^ p` is integrable, then so is the `p`-th power of the partial integral
`x ↦ ∫ y, F (x, y) ∂ν`. For `p ≤ 0` or `1 ≤ p` this is Jensen's inequality
(`Real.rpow_average_le_average_rpow`) on each fibre.

## Main results

* `MeasureTheory.Integrable.integral_prod_left_rpow`: integrability of real powers of a partial
  integral of a positive function.
-/

public section

open MeasureTheory Set

/-- Let `F` be positive and integrable on a product of finite measures. If `F ^ p` is integrable,
for a real exponent `p` of any sign, then so is the `p`-th power `x ↦ (∫ y, F (x, y) ∂ν) ^ p` of the
partial integral. -/
theorem MeasureTheory.Integrable.integral_prod_left_rpow {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {F : α × β → ℝ} {p : ℝ} (hF : Integrable F (μ.prod ν))
    (hF0 : ∀ᵐ z ∂μ.prod ν, 0 < F z) (hFp : Integrable (fun z ↦ F z ^ p) (μ.prod ν)) :
    Integrable (fun x ↦ (∫ y, F (x, y) ∂ν) ^ p) μ := by
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  have hm : AEStronglyMeasurable (fun x ↦ (∫ y, F (x, y) ∂ν) ^ p) μ :=
    (hF.integral_prod_left.aemeasurable.pow_const p).aestronglyMeasurable
  have hF0' : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < F (x, y) := Measure.ae_ae_of_ae_prod hF0
  by_cases hp : p ≤ 0 ∨ 1 ≤ p
  · -- Jensen's inequality, with `ν` normalised
    refine (hFp.integral_prod_left.const_mul (ν.real univ ^ p * (ν.real univ)⁻¹)).mono' hm ?_
    filter_upwards [hF0', hFp.prod_right_ae] with x hx hxp
    have hJ := Real.rpow_average_le_average_rpow hp hx hxp
    have hν : 0 < ν.real univ := measureReal_univ_pos
    have hint : 0 ≤ ∫ y, F (x, y) ∂ν := integral_nonneg_of_ae (hx.mono fun _ h ↦ h.le)
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul,
      Real.mul_rpow (by positivity) hint, Real.inv_rpow hν.le] at hJ
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    exact (inv_mul_le_iff₀ (by positivity)).1 hJ
  · -- for `0 < p < 1` the power is at most `1` plus the base
    rw [not_or, not_le, not_le] at hp
    refine ((integrable_const 1).add hF.integral_prod_left).mono' hm ?_
    filter_upwards [hF0'] with x hx
    have hint : 0 ≤ ∫ y, F (x, y) ∂ν := integral_nonneg_of_ae (hx.mono fun _ h ↦ h.le)
    rw [Real.norm_of_nonneg (by positivity)]
    calc (∫ y, F (x, y) ∂ν) ^ p ≤ (1 + ∫ y, F (x, y) ∂ν) ^ p :=
          Real.rpow_le_rpow hint (by linarith) hp.1.le
      _ ≤ (1 + ∫ y, F (x, y) ∂ν) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hp.2.le
      _ = _ := Real.rpow_one _
