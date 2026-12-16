/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A lower bound for logarithmically weighted integrals

For a nonnegative density bounded by `M` and a weight bounded below by `log |x| - C`,
the weighted integral is at least `(log K - C)` times the mass minus `2 K M`.
Indeed, only `[-K,K]` can contribute to the loss, and the integral there of
`log K - log |x|` is exactly `2 K`. This gives a lower bound for logarithmic
moments of densities with known mass and pointwise bound.
-/

public section

open MeasureTheory Real Set
open intervalIntegral (intervalIntegrable_log')

namespace TauCeti

/-- A lower bound for a weighted integral in terms of the mass and an upper bound of
its density, when the weight dominates `log |x| - C` almost everywhere. -/
theorem log_sub_mul_integral_sub_le_integral_mul {w f : ℝ → ℝ} {C M K : ℝ} (hK : 0 < K)
    (hw : ∀ᵐ x, log |x| - C ≤ w x) (hb : ∀ᵐ x, f x ∈ Icc 0 M)
    (hf : Integrable f) (hwf : Integrable fun x ↦ w x * f x) :
    (log K - C) * (∫ x, f x) - 2 * K * M ≤ ∫ x, w x * f x := by
  let d := (Icc (-K) K).indicator (fun x ↦ log K - log x)
  have hKK : -K ≤ K := neg_le_self hK.le
  have hi : IntervalIntegrable (fun x ↦ log K - log x) volume (-K) K :=
    intervalIntegrable_const.sub intervalIntegrable_log'
  have hd : Integrable d := ((intervalIntegrable_iff_integrableOn_Icc_of_le hKK).mp
    hi).integrable_indicator measurableSet_Icc
  have hloss : ∫ x in Icc (-K) K, log K - log x = 2 * K := by
    rw [intervalIntegral.integral_Icc_eq_intervalIntegral hKK,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log']
    simp only [intervalIntegral.integral_const, integral_log, log_neg_eq_log, smul_eq_mul]
    ring
  have hmass : ∫ x, d x = 2 * K := (integral_indicator measurableSet_Icc).trans hloss
  rw [← hmass, ← integral_mul_const, ← integral_const_mul,
    ← integral_sub (hf.const_mul _) (hd.mul_const _)]
  refine integral_mono_ae ((hf.const_mul _).sub (hd.mul_const _)) hwf ?_
  filter_upwards [hw, hb, volume.ae_ne (0 : ℝ)] with x hx hfx hx0
  rw [log_abs] at hx
  unfold d
  by_cases hxK : x ∈ Icc (-K) K
  · have hl : log x ≤ log K := by
      rw [← log_abs]
      exact log_le_log (abs_pos.mpr hx0) (abs_le.mpr hxK)
    rw [indicator_of_mem hxK]
    linarith [mul_le_mul_of_nonneg_right hx hfx.1,
      mul_le_mul_of_nonneg_left hfx.2 (sub_nonneg.mpr hl)]
  · have hl : log K ≤ log x := by
      rw [← log_abs x]
      exact log_le_log hK (le_of_not_ge (mt abs_le.mp hxK))
    rw [indicator_of_notMem hxK, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) hfx.1

end TauCeti
