/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Mean
public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Formula

/-!
# The asymptotic density and mean increments of Riemann zeta zeros

The Riemann–von Mangoldt formula gives `N(T)/(T log T) → 1/(2π)`. The same
constant governs the average number of zeros per unit length over moving
windows. In particular the mean of `N(t + 1) - N(t)` over `0 ≤ t ≤ T` is
asymptotic to `log T / (2π)`. The error in the pointwise counting formula
alone is too large to give this asymptotic at each height.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*,
  2nd ed., Theorem 9.4.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti.LFunctions

/-- **Asymptotic density of the nontrivial zeros of the Riemann zeta function.**
The count includes multiplicities and the upper boundary, even at a zero ordinate. -/
theorem tendsto_riemannZetaData_zeroCountingFunction_div_mul_log :
    Tendsto (fun T : ℝ ↦ (riemannZetaData.zeroCountingFunction T : ℝ) / (T * Real.log T))
      atTop (𝓝 (1 / (2 * π))) := by
  obtain ⟨C, hC⟩ := riemannVonMangoldt
  let M := fun T : ℝ ↦ T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))
  have hmain : Tendsto (fun T ↦ M T / (T * Real.log T)) atTop (𝓝 (1 / (2 * π))) := by
    have h : Tendsto (fun T ↦ Real.log (2 * π * Real.exp 1) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have ha := (h.const_sub 1).div_const (2 * π)
    rw [sub_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have ht := Real.log_pos hT
    dsimp only [M]
    rw [Real.log_div (by linarith : T ≠ 0) (by positivity)]
    field_simp
  have herr : Tendsto (fun T ↦ ((riemannZetaData.zeroCountingFunction T : ℝ) - M T) /
      (T * Real.log T)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop
      (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    have hl := Real.log_pos (show 1 < T by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < T * Real.log T by positivity)]
    exact (div_le_div_of_nonneg_right (hC T hT) (by positivity : 0 ≤ T * Real.log T)).trans_eq
      (mul_div_mul_right _ _ hl.ne')
  simpa only [sub_div, sub_add_cancel, zero_add] using herr.add hmain

/-- **Mean number of Riemann zeta zeros per unit length in a sublinear window.**
The window width can vary with the averaging range and can tend to zero. -/
theorem tendsto_integral_riemannZetaData_zeroCountingFunction_sub_div {h : ℝ → ℝ}
    (hh : Tendsto (fun T ↦ h T / T) atTop (𝓝 0)) (hne : ∀ᶠ T in atTop, h T ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((riemannZetaData.zeroCountingFunction (t + h T) : ℝ) -
        riemannZetaData.zeroCountingFunction t)) / h T / (T * Real.log T))
      atTop (𝓝 (1 / (2 * π))) :=
  AnalyticLFunctionData.tendsto_integral_zeroCountingFunction_sub_div
    tendsto_riemannZetaData_zeroCountingFunction_div_mul_log hh hne

/-- **Mean count of Riemann zeta zeros in a unit interval.** The interval at
height `t` is `(t, t + 1]`. -/
theorem tendsto_integral_riemannZetaData_zeroCountingFunction_add_one_sub :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((riemannZetaData.zeroCountingFunction (t + 1) : ℝ) -
        riemannZetaData.zeroCountingFunction t)) / T / Real.log T)
      atTop (𝓝 (1 / (2 * π))) := by
  simpa only [div_one, div_mul_eq_div_div] using
    tendsto_integral_riemannZetaData_zeroCountingFunction_sub_div (h := fun _ ↦ 1)
      (tendsto_const_nhds.div_atTop tendsto_id) (Eventually.of_forall fun _ ↦ one_ne_zero)

/-- **Mean spacing scale.** At the reciprocal of the asymptotic zero density, the
mean number of zeros in `(t, t + 2π / log T]` for `0 ≤ t ≤ T` tends to one.
Multiplicity is included. -/
theorem tendsto_integral_riemannZetaData_zeroCountingFunction_mean_spacing :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T,
      ((riemannZetaData.zeroCountingFunction (t + 2 * π / Real.log T) : ℝ) -
        riemannZetaData.zeroCountingFunction t)) / T) atTop (𝓝 1) := by
  have h := tendsto_integral_riemannZetaData_zeroCountingFunction_sub_div
    (h := fun T ↦ 2 * π / Real.log T)
    ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).div_atTop tendsto_id)
    (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact div_ne_zero (by positivity) (Real.log_pos hT).ne')
  have h' := h.mul_const (2 * π)
  rw [div_mul_cancel₀ _ (by positivity : 2 * π ≠ 0)] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  suffices ∀ y : ℝ, y / (2 * π / Real.log T) / (T * Real.log T) * (2 * π) = y / T from
    this _
  intro y
  have ht := Real.log_pos hT
  field_simp

end TauCeti.LFunctions
