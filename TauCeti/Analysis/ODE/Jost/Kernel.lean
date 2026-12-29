/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Decay

/-!
# The Volterra kernel of the Schrödinger equation

For a spectral parameter `k : ℂ` the function `D_k(s) = ∫₀ˢ e^{2ikt} dt`, that is
`(e^{2iks} - 1) / (2ik)` for `k ≠ 0` and `s` for `k = 0`, solves `D'' = 2ik D'`, `D(0) = 0`,
`D'(0) = 1`. It is the kernel of the Volterra equation
`m(x) = 1 + ∫_x^∞ D_k(y - x) q(y) m(y) dy` for the functions `m(x) = e^{-ikx} f(x)`, where `f` is a
solution of `-f'' + q f = k² f` that behaves like `e^{ikx}` at `+∞`.

For `Im k ≥ 0` and `s ≥ 0` the exponential in the integral is at most one, which gives
`‖D_k(s)‖ ≤ s` and `‖D_k(s)‖ ≤ 1 / ‖k‖`. Both are contained, up to a constant, in
`‖D_k(s)‖ ≤ (1 + s) / (1 + ‖k‖)`, which is uniform in `k`.

## Main definitions and results

* `TauCeti.jostKernel`: the kernel `D_k(s)`.
* `TauCeti.jostKernel_of_ne_zero`: the closed form for `k ≠ 0`.
* `TauCeti.norm_jostKernel_le`, `TauCeti.norm_jostKernel_le_inv_norm`,
  `TauCeti.norm_jostKernel_le_div`: the three bounds.
* `TauCeti.countable_jostKernel_eq_zero`: `D_k` has countably many real zeros.

## References

* P. Deift and E. Trubowitz, *Inverse scattering on the line*, Comm. Pure Appl. Math. 32 (1979),
  121–251, Lemma 2.1, pp. 130–131.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ComplexOrder

noncomputable section

namespace TauCeti

/-- The kernel `D_k(s) = ∫₀ˢ e^{2ikt} dt` of the Volterra equation for the Jost solutions of
`-f'' + q f = k² f`. It is `s` for `k = 0` and `(e^{2iks} - 1) / (2ik)` otherwise; see
`TauCeti.jostKernel_zero_left` and `TauCeti.jostKernel_of_ne_zero`. -/
def jostKernel (k : ℂ) (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..s, Complex.exp (2 * Complex.I * k * t)

/-- At spectral parameter zero the kernel is the identity. -/
@[simp]
theorem jostKernel_zero_left (s : ℝ) : jostKernel 0 s = s := by simp [jostKernel]

/-- The kernel vanishes at the origin. -/
@[simp]
theorem jostKernel_zero_right (k : ℂ) : jostKernel k 0 = 0 := by simp [jostKernel]

/-- The closed form of the kernel for a nonzero spectral parameter. -/
theorem jostKernel_of_ne_zero {k : ℂ} (hk : k ≠ 0) (s : ℝ) :
    jostKernel k s = (Complex.exp (2 * Complex.I * k * s) - 1) / (2 * Complex.I * k) := by
  have hc : 2 * Complex.I * k ≠ 0 := by simp [hk]
  simp [jostKernel, integral_exp_mul_complex hc]

/-- The relation between the kernel and the exponential, valid also at `k = 0`. -/
theorem two_mul_I_mul_jostKernel (k : ℂ) (s : ℝ) :
    2 * Complex.I * k * jostKernel k s = Complex.exp (2 * Complex.I * k * s) - 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [jostKernel_of_ne_zero hk, mul_div_cancel₀]
    simp [hk]

/-- The derivative of the kernel is the exponential `e^{2iks}`. -/
theorem hasDerivAt_jostKernel (k : ℂ) (s : ℝ) :
    HasDerivAt (jostKernel k) (Complex.exp (2 * Complex.I * k * s)) s :=
  Continuous.integral_hasStrictDerivAt (by fun_prop) 0 s |>.hasDerivAt

/-- The kernel is continuous in the real variable. -/
@[fun_prop]
theorem continuous_jostKernel (k : ℂ) : Continuous (jostKernel k) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_jostKernel k s).continuousAt

/-- Reflecting the spectral parameter in the imaginary axis conjugates the kernel. -/
theorem jostKernel_neg_conj (k : ℂ) (s : ℝ) : jostKernel (-conj k) s = conj (jostKernel k s) := by
  rw [jostKernel, jostKernel, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [← Complex.exp_conj, Complex.conj_ofNat]

/-- For `Im k ≥ 0` and `s ≥ 0` the exponential `e^{2iks}` is at most one in norm. -/
theorem norm_exp_two_mul_I_mul_le_one {k : ℂ} (hk : 0 ≤ k.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (2 * Complex.I * k * s)‖ ≤ 1 := by
  simpa only [mul_assoc, mul_comm (s : ℂ)] using
    Complex.norm_exp_mul_I_mul_ofReal_mul_le_one (c := 2) zero_le_two hs hk

/-- For `Im k ≥ 0` and `s ≥ 0` the kernel is at most `s` in norm. -/
theorem norm_jostKernel_le {k : ℂ} (hk : 0 ≤ k.im) {s : ℝ} (hs : 0 ≤ s) : ‖jostKernel k s‖ ≤ s := by
  rw [jostKernel]
  simpa [abs_of_nonneg hs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := 0) (b := s) fun t ht ↦
      norm_exp_two_mul_I_mul_le_one hk (uIoc_of_le hs ▸ ht).1.le

/-- For `Im k ≥ 0` and `a ≤ x ≤ y` the translated kernel satisfies
`‖D_k(y - x)‖ ≤ (1 + |a|) (1 + |y|)`, a product of a constant and the first-moment weight. -/
theorem norm_jostKernel_sub_le {k : ℂ} (hk : 0 ≤ k.im) {a x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) :
    ‖jostKernel k (y - x)‖ ≤ (1 + |a|) * (1 + |y|) := by
  refine (norm_jostKernel_le hk (sub_nonneg.2 hxy)).trans ?_
  nlinarith [neg_abs_le a, le_abs_self y, mul_nonneg (abs_nonneg a) (abs_nonneg y)]

/-- For `Im k ≥ 0`, `k ≠ 0` and `s ≥ 0` the kernel is at most `1 / ‖k‖` in norm. -/
theorem norm_jostKernel_le_inv_norm {k : ℂ} (hk : 0 ≤ k.im) (hk₀ : k ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖jostKernel k s‖ ≤ ‖k‖⁻¹ := by
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk₀
  have h : 2 * ‖k‖ * ‖jostKernel k s‖ ≤ 1 + 1 := by
    have := norm_sub_le (Complex.exp (2 * Complex.I * k * s)) 1
    rw [← two_mul_I_mul_jostKernel] at this
    simpa using this.trans (add_le_add_left (norm_exp_two_mul_I_mul_le_one hk hs) _)
  rw [← one_div, le_div_iff₀ hk']
  linarith

/-- For `Im k ≥ 0` and `s ≥ 0` the kernel is at most `(1 + s) / (1 + ‖k‖)` in norm. This combines
linear growth in `s` with decay in `k`, uniformly down to `k = 0`. -/
theorem norm_jostKernel_le_div {k : ℂ} (hk : 0 ≤ k.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖jostKernel k s‖ ≤ (1 + s) / (1 + ‖k‖) := by
  have h₁ : ‖jostKernel k s‖ * ‖k‖ ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simp
    · rw [← le_div_iff₀ (norm_pos_iff.2 hk₀), one_div]
      exact norm_jostKernel_le_inv_norm hk hk₀ hs
  rw [le_div_iff₀ (by positivity)]
  linarith [norm_jostKernel_le hk hs]

/-- The kernel has at most countably many real zeros. -/
theorem countable_jostKernel_eq_zero (k : ℂ) : {s : ℝ | jostKernel k s = 0}.Countable := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · refine (countable_range fun n : ℤ ↦ ((n : ℂ) * Real.pi / k).re).mono fun s hs ↦ ?_
    have h := two_mul_I_mul_jostKernel k s
    rw [show jostKernel k s = 0 from hs, mul_zero, eq_comm, sub_eq_zero,
      Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have : (n : ℂ) * Real.pi = s * k := by
      have hI : (2 * Complex.I) ≠ 0 := by simp
      refine mul_left_cancel₀ hI ?_
      linear_combination -hn
    simp [this, hk]

/-- For every `x`, the translated kernel `y ↦ D_k(y - x)` is nonzero for almost every `y`. -/
theorem ae_jostKernel_sub_ne_zero (k : ℂ) (x : ℝ) : ∀ᵐ y : ℝ, jostKernel k (y - x) ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 <|
    ((countable_jostKernel_eq_zero k).preimage (sub_left_injective (b := x))).measure_zero volume

end TauCeti
