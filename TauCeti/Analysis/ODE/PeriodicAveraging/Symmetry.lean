/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Antiperiodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Half-period symmetry of periodic means and primitives

Symmetries of a periodic function force its mean to vanish, and some of them pass to its
primitives. This file records the ones used when averaging periodically forced equations.

A function `f : ℝ → E` with `f (t + P / 2) = -f t` (antiperiodic with antiperiod `P / 2`) has
mean zero over `P` (`Function.Antiperiodic.mean_eq_zero`). For `f` integrable over one period, the
mean-subtracted primitive `Q = PeriodicAveraging.primitive P f` then satisfies
`Q (t + P / 2) = Q (P / 2) - Q t` (`PeriodicAveraging.primitive_add_half_period`), so its period
mean is `Q (P / 2) / 2` (`PeriodicAveraging.mean_primitive_of_antiperiodic`). Consequently the
centered primitive has the same antiperiodicity as `f`
(`PeriodicAveraging.centeredPrimitive_antiperiodic`), and when `E` is complete it is the only
primitive of `f` that does (`PeriodicAveraging.antiperiodic_iff_eq_centeredPrimitive`). The
primitive vanishing at zero is antiperiodic exactly when `f` integrates to zero over a half period
(`PeriodicAveraging.antiperiodic_primitive_iff`). For `sin` with period `2 * π` this fails: the
primitive vanishing at zero is `1 - cos` (`PeriodicAveraging.primitive_sin`), which is not
antiperiodic (`PeriodicAveraging.not_antiperiodic_primitive_sin`), while the centered primitive is
`-cos` (`PeriodicAveraging.centeredPrimitive_sin`).

A periodic function that is odd about some phase `φ`, meaning `f (φ - τ) = -f (φ + τ)` for almost
every `τ`, also has mean zero (`Function.Periodic.mean_eq_zero_of_odd`).

The mean-zero statements need no integrability hypothesis: when `f` is not integrable over a
period, its mean is zero by convention.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8.
-/

public section

open MeasureTheory Real

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} {f : ℝ → E}

/-- A function antiperiodic with antiperiod `P / 2` has mean zero over `P`. -/
theorem _root_.Function.Antiperiodic.mean_eq_zero (hp : Function.Antiperiodic f (P / 2)) :
    mean P f = 0 := by
  have h := hp.intervalIntegral_add_two_mul_eq_zero 0
  rw [zero_add, mul_div_cancel₀ P two_ne_zero] at h
  rw [mean_eq_smul_integral, h, smul_zero]

/-- A `P`-periodic function that is odd about some phase `φ`, in the sense that
`f (φ - τ) = -f (φ + τ)` for almost every `τ`, has mean zero over `P`. -/
theorem _root_.Function.Periodic.mean_eq_zero_of_odd (hp : Function.Periodic f P) {φ : ℝ}
    (hodd : ∀ᵐ τ, f (φ - τ) = -f (φ + τ)) : mean P f = 0 := by
  rw [← hp.mean_comp_add_left φ, mean_eq_smul_integral,
    ← (hp.const_add φ).intervalIntegral_neg_div_two_eq, neg_div,
    intervalIntegral.integral_eq_zero_of_odd (g := fun τ => f (φ + τ))
      (by simpa only [sub_eq_add_neg] using hodd),
    smul_zero]

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, translating the
mean-subtracted primitive by the half period reflects it about half its value at `P / 2`:
`primitive P f (t + P / 2) = primitive P f (P / 2) - primitive P f t`. -/
theorem primitive_add_half_period (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) (t : ℝ) :
    primitive P f (t + P / 2) = primitive P f (P / 2) - primitive P f t := by
  have := HasUniqueDiv.of_isTorsionFree ℝ E
  have hint := hp.intervalIntegrable₀
    (hf.mono_set (Set.uIcc_subset_uIcc_left (by grind [Set.mem_uIcc])))
  have hshift := hp.intervalIntegral_add_eq_neg 0 t
  rw [zero_add] at hshift
  simp only [primitive_def, hp.mean_eq_zero, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (P / 2)) (hint (P / 2) _),
    hshift, sub_eq_add_neg]

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, the mean-subtracted
primitive minus half its value at `P / 2` is antiperiodic with antiperiod `P / 2`. -/
private theorem antiperiodic_primitive_sub_half (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) :
    Function.Antiperiodic
      (primitive P f - fun _ => (2 : ℝ)⁻¹ • primitive P f (P / 2)) (P / 2) := fun t => by
  rw [Pi.sub_apply, Pi.sub_apply, primitive_add_half_period hp hf]
  module

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, the period mean of
the mean-subtracted primitive is half its value at `P / 2`. -/
theorem mean_primitive_of_antiperiodic (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) :
    mean P (primitive P f) = (2 : ℝ)⁻¹ • primitive P f (P / 2) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [primitive_def]
  by_cases hE : CompleteSpace E
  swap
  · rw [mean_of_not_completeSpace hE, primitive_def,
      intervalIntegral.integral_of_not_completeSpace hE, smul_zero]
  have h := (antiperiodic_primitive_sub_half hp hf).mean_eq_zero
  rwa [mean_sub (intervalIntegrable_primitive hf) intervalIntegrable_const, mean_const hP,
    sub_eq_zero] at h

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, the centered
primitive is the mean-subtracted primitive minus half its value at `P / 2`. -/
theorem centeredPrimitive_eq_of_antiperiodic (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) (t : ℝ) :
    centeredPrimitive P f t = primitive P f t - (2 : ℝ)⁻¹ • primitive P f (P / 2) := by
  rw [centeredPrimitive_def, mean_primitive_of_antiperiodic hp hf]

/-- **The centered primitive preserves half-period antiperiodicity.** If `f` is antiperiodic with
antiperiod `P / 2` and integrable over `[0, P]`, then so is its centered primitive. -/
theorem centeredPrimitive_antiperiodic (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) :
    Function.Antiperiodic (centeredPrimitive P f) (P / 2) := by
  rw [funext (centeredPrimitive_eq_of_antiperiodic hp hf)]
  exact antiperiodic_primitive_sub_half hp hf

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, the
mean-subtracted primitive, which vanishes at zero, is antiperiodic exactly when `f` integrates to
zero over the first half period. -/
theorem antiperiodic_primitive_iff (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) :
    Function.Antiperiodic (primitive P f) (P / 2) ↔ ∫ t in 0..P / 2, f t = 0 := by
  have hhalf : primitive P f (P / 2) = ∫ t in 0..P / 2, f t := by
    simp only [primitive_def, hp.mean_eq_zero, sub_zero]
  rw [← hhalf]
  refine ⟨fun h => by simpa using h 0, fun h t => ?_⟩
  rw [primitive_add_half_period hp hf, h, zero_sub]

/-- Over a complete space, for `f` antiperiodic with antiperiod `P / 2` and integrable over
`[0, P]`, the centered primitive is the only antiperiodic primitive: a function `F` with
derivative `f` everywhere is antiperiodic with antiperiod `P / 2` if and only if it is the
centered primitive. -/
theorem antiperiodic_iff_eq_centeredPrimitive [CompleteSpace E]
    (hp : Function.Antiperiodic f (P / 2)) (hf : IntervalIntegrable f volume 0 P) {F : ℝ → E}
    (hF : ∀ t, HasDerivAt F (f t) t) :
    Function.Antiperiodic F (P / 2) ↔ F = centeredPrimitive P f := by
  have := HasUniqueDiv.of_isTorsionFree ℝ E
  refine ⟨fun hFa => ?_, fun h => h ▸ centeredPrimitive_antiperiodic hp hf⟩
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_div, Function.antiperiodic_zero_iff] at hp hFa
    subst hp hFa
    funext t
    simp [centeredPrimitive_def, primitive_def]
  exact eq_centeredPrimitive_of_hasDerivAt hP
    (hp.intervalIntegrable₀ (hf.mono_set (Set.uIcc_subset_uIcc_left (by grind [Set.mem_uIcc]))))
    (fun t => by simpa only [hp.mean_eq_zero, sub_zero] using hF t) hFa.mean_eq_zero

/-- `sin` is antiperiodic with antiperiod `2 * π / 2`. -/
private theorem sin_antiperiodic_two_mul_pi_div_two : Function.Antiperiodic sin (2 * π / 2) := by
  rw [mul_div_cancel_left₀ π two_ne_zero]
  exact sin_antiperiodic

/-- For period `2 * π`, the mean-subtracted primitive of `sin` vanishing at zero is `1 - cos`. -/
theorem primitive_sin : primitive (2 * π) sin = fun t => 1 - cos t := by
  funext t
  simp only [primitive_def, sin_antiperiodic_two_mul_pi_div_two.mean_eq_zero, sub_zero,
    integral_sin, cos_zero]

/-- For period `2 * π`, the centered primitive of `sin` is `-cos`. -/
theorem centeredPrimitive_sin : centeredPrimitive (2 * π) sin = fun t => -cos t := by
  funext t
  rw [centeredPrimitive_eq_of_antiperiodic sin_antiperiodic_two_mul_pi_div_two
    (continuous_sin.intervalIntegrable 0 _), primitive_sin, mul_div_cancel_left₀ π two_ne_zero]
  simp only [cos_pi]
  norm_num

/-- The primitive of `sin` vanishing at zero is not antiperiodic with antiperiod `π`: a primitive
of an antiperiodic function need not be antiperiodic. -/
theorem not_antiperiodic_primitive_sin : ¬Function.Antiperiodic (primitive (2 * π) sin) π := by
  intro h
  have h0 := h 0
  simp only [primitive_sin, zero_add, cos_pi, cos_zero] at h0
  norm_num at h0

end TauCeti.PeriodicAveraging
