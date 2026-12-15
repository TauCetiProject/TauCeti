/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Low frequencies of a function with short support

Let `F ∈ L²(ℝ)` vanish off a set `s` of finite measure `|s|`. By Cauchy–Schwarz
`(∫ ‖F‖)² ≤ |s| ∫ ‖F‖²`, and `‖𝓕 F ξ‖ ≤ ∫ ‖F‖` for every `ξ`, so the frequencies `|ξ| ≤ T`
carry at most `2T |s| ∫ ‖F‖²` of the `L²` mass of `𝓕 F`
(`MeasureTheory.MemLp.setIntegral_Icc_norm_fourier_sq_le`). By Plancherel's theorem the
frequencies `|ξ| > T` therefore carry at least `(1 - 2T |s|) ∫ ‖F‖²`. Consequently a weight
`w ≥ 0` that is at least `c ≥ 0` at all frequencies `|ξ| > T` satisfies
`c (1 - 2T |s|) ∫ ‖F‖² ≤ ∫ w ‖𝓕 F‖²`
(`MeasureTheory.MemLp.mul_integral_norm_sq_le_integral_mul_norm_fourier_sq`).

With the weight `log⁺ (2π |ξ|)`, the bound `log K (1 - |s| K / π) ∫ ‖F‖²` that it gives for
`T = K / (2π)` is the frequency-side estimate in Bombieri's proof of Yoshida's local positivity
of Weil's quadratic functional; it implies Bombieri's (12.9), whose loss term
`4 (a + 2 / K) a K² log K` exceeds `a K log K / π` when `|s| ≤ a`.

The Fourier transform is Mathlib's `𝓕 F ξ = ∫ e^{-2πi x ξ} F x dx`.

## Main results

* `MeasureTheory.MemLp.integrable_norm_fourier_sq_of_support_subset`: `‖𝓕 F‖²` is integrable.
* `MeasureTheory.MemLp.integral_norm_sq_fourier_of_support_subset`: Plancherel's theorem
  `∫ ‖𝓕 F‖² = ∫ ‖F‖²`.
* `MeasureTheory.MemLp.setIntegral_Icc_norm_fourier_sq_le`:
  `∫_{-T}^{T} ‖𝓕 F‖² ≤ 2T |s| ∫ ‖F‖²`.
* `MeasureTheory.MemLp.mul_integral_norm_sq_le_integral_mul_norm_fourier_sq`: the weighted lower
  bound `c (1 - 2T |s|) ∫ ‖F‖² ≤ ∫ w ‖𝓕 F‖²`.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §12, (12.9).
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace MeasureTheory.MemLp

variable {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {s : Set ℝ}

/-- If `F ∈ L²(ℝ)` vanishes off a set `s` of finite measure, the `L²` mass of `𝓕 F` on the
frequencies `|ξ| ≤ T` is at most `2T |s| ∫ ‖F‖²`. -/
theorem setIntegral_Icc_norm_fourier_sq_le [NormedSpace ℂ E] (hF : MemLp F 2)
    (hFs : Function.support F ⊆ s) (hs : volume s ≠ ∞) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ξ in Icc (-T) T, ‖𝓕 F ξ‖ ^ 2 ≤ 2 * T * volume.real s * ∫ x, ‖F x‖ ^ 2 := by
  have hpt (ξ : ℝ) : ‖‖𝓕 F ξ‖ ^ 2‖ ≤ (∫ x, ‖F x‖) ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm F ξ) 2
  calc ∫ ξ in Icc (-T) T, ‖𝓕 F ξ‖ ^ 2
      ≤ (∫ x, ‖F x‖) ^ 2 * volume.real (Icc (-T) T) :=
        (le_abs_self _).trans
          (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun ξ _ ↦ hpt ξ)
    _ = 2 * T * (∫ x, ‖F x‖) ^ 2 := by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
    _ ≤ 2 * T * (volume.real s * ∫ x, ‖F x‖ ^ 2) := by
        gcongr
        exact hF.sq_integral_norm_le_measureReal_mul_integral_norm_sq hFs hs
    _ = 2 * T * volume.real s * ∫ x, ‖F x‖ ^ 2 := by ring

/-- If `F ∈ L²(ℝ)` vanishes off a set of finite measure, then `‖𝓕 F‖²` is integrable. -/
theorem integrable_norm_fourier_sq_of_support_subset [InnerProductSpace ℂ E] [CompleteSpace E]
    (hF : MemLp F 2) (hFs : Function.support F ⊆ s) (hs : volume s ≠ ∞) :
    Integrable fun ξ ↦ ‖𝓕 F ξ‖ ^ 2 := by
  refine (Integrable.memLp_fourier_two ?_ hF).integrable_norm_pow two_ne_zero
  exact hF.integrable_of_ae_notMem_eq_zero one_le_two hs
    (.of_forall fun _ hx ↦ Function.notMem_support.mp fun h ↦ hx (hFs h))

/-- **Plancherel's theorem for short support.** If `F ∈ L²(ℝ)` vanishes off a set of finite
measure, then `∫ ‖𝓕 F‖² = ∫ ‖F‖²`. -/
theorem integral_norm_sq_fourier_of_support_subset [InnerProductSpace ℂ E] [CompleteSpace E]
    (hF : MemLp F 2) (hFs : Function.support F ⊆ s) (hs : volume s ≠ ∞) :
    ∫ ξ, ‖𝓕 F ξ‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  refine Integrable.integral_norm_sq_fourier ?_ hF
  exact hF.integrable_of_ae_notMem_eq_zero one_le_two hs
    (.of_forall fun _ hx ↦ Function.notMem_support.mp fun h ↦ hx (hFs h))

/-- **An uncertainty principle for short support.** Let `F ∈ L²(ℝ)` vanish off a set `s` of
finite measure `|s|`, and let `w ≥ 0` be a weight that is at least `c ≥ 0` at every frequency
`|ξ| > T ≥ 0`, with `w ‖𝓕 F‖²` integrable. Then `c (1 - 2T |s|) ∫ ‖F‖² ≤ ∫ w ‖𝓕 F‖²`. -/
theorem mul_integral_norm_sq_le_integral_mul_norm_fourier_sq [InnerProductSpace ℂ E]
    [CompleteSpace E] (hF : MemLp F 2) (hFs : Function.support F ⊆ s) (hs : volume s ≠ ∞)
    {w : ℝ → ℝ} {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hw : ∀ ξ, 0 ≤ w ξ)
    (hwc : ∀ ξ, T < |ξ| → c ≤ w ξ) (hwF : Integrable fun ξ ↦ w ξ * ‖𝓕 F ξ‖ ^ 2) :
    c * (1 - 2 * T * volume.real s) * ∫ x, ‖F x‖ ^ 2 ≤ ∫ ξ, w ξ * ‖𝓕 F ξ‖ ^ 2 := by
  have hG := hF.integrable_norm_fourier_sq_of_support_subset hFs hs
  -- Pointwise, `w ≥ c` off `[-T, T]` and `w ≥ 0` on it.
  have hpt (ξ : ℝ) : c * ‖𝓕 F ξ‖ ^ 2 - c * (Icc (-T) T).indicator (fun ξ ↦ ‖𝓕 F ξ‖ ^ 2) ξ ≤
      w ξ * ‖𝓕 F ξ‖ ^ 2 := by
    by_cases hξ : ξ ∈ Icc (-T) T
    · rw [indicator_of_mem hξ, sub_self]
      exact mul_nonneg (hw ξ) (by positivity)
    · rw [indicator_of_notMem hξ, mul_zero, sub_zero]
      have hTξ : T < |ξ| := by
        by_contra h
        exact hξ (abs_le.mp (not_lt.mp h))
      exact mul_le_mul_of_nonneg_right (hwc ξ hTξ) (by positivity)
  have hmono := integral_mono (f := fun ξ ↦
    c * ‖𝓕 F ξ‖ ^ 2 - c * (Icc (-T) T).indicator (fun ξ ↦ ‖𝓕 F ξ‖ ^ 2) ξ)
    ((hG.const_mul c).sub ((hG.indicator measurableSet_Icc).const_mul c)) hwF hpt
  rw [integral_sub (hG.const_mul c) ((hG.indicator measurableSet_Icc).const_mul c),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc,
    hF.integral_norm_sq_fourier_of_support_subset hFs hs] at hmono
  have hlow := mul_le_mul_of_nonneg_left (hF.setIntegral_Icc_norm_fourier_sq_le hFs hs hT) hc
  linarith

end MeasureTheory.MemLp
