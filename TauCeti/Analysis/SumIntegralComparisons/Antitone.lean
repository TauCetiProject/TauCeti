/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Right Riemann sums of antitone functions in `ℝ≥0∞`

For `φ : ℝ → ℝ≥0∞` antitone on `(0, ∞)` and a step `h ≥ 0`, the right Riemann sum
`∑ⱼ h φ((j + 1) h)` is at most the lower integral `∫_{(0, ∞)} φ`: on each interval
`(j h, (j + 1) h]` the function is at least its value at the right endpoint, and these
intervals are disjoint. No measurability or finiteness assumption is needed, since the integral
is a lower Lebesgue integral in `ℝ≥0∞`. Mathlib's `AntitoneOn.sum_le_integral` is the
real-valued, unit-step counterpart for Bochner integrals.

This is how a bound proved on the layers `{j h < ‖f‖ ≤ (j + 1) h}` of a function is summed into
an integral of its distribution function.

## Main declarations

* `AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi`: the comparison of the right Riemann sum with
  the integral over `(0, ∞)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- **Right Riemann sums of an antitone function.** If `φ : ℝ → ℝ≥0∞` is antitone on `(0, ∞)`
and `h ≥ 0`, then `∑ⱼ h φ((j + 1) h) ≤ ∫_{(0, ∞)} φ`. -/
theorem AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi {φ : ℝ → ℝ≥0∞}
    (hφ : AntitoneOn φ (Ioi 0)) {h : ℝ} (hh : 0 ≤ h) :
    ∑' j : ℕ, ENNReal.ofReal h * φ ((j + 1) * h) ≤ ∫⁻ t in Ioi 0, φ t := by
  set I : ℕ → Set ℝ := fun j ↦ Ioc (j * h) ((j + 1) * h)
  have hmono : Monotone fun j : ℕ ↦ (j : ℝ) * h := fun _ _ hab ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hh
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    simpa [I, Function.onFun, Order.succ_eq_add_one] using hmono.pairwise_disjoint_on_Ioc_succ
  calc ∑' j : ℕ, ENNReal.ofReal h * φ ((j + 1) * h)
      = ∑' j, ∫⁻ _ in I j, φ ((j + 1) * h) := by
        congr 1 with j
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
        ring_nf
    _ ≤ ∑' j, ∫⁻ t in I j, φ t := by
        refine tsum_le_tsum fun j ↦ setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have ht0 : 0 < t := (mul_nonneg (Nat.cast_nonneg j) hh).trans_lt ht.1
        exact hφ ht0 (ht0.trans_le ht.2) ht.2
    _ = ∫⁻ t in ⋃ j, I j, φ t := (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj φ).symm
    _ ≤ ∫⁻ t in Ioi 0, φ t :=
        lintegral_mono_set <| iUnion_subset fun j _ ht ↦
          (mul_nonneg (Nat.cast_nonneg j) hh).trans_lt ht.1
