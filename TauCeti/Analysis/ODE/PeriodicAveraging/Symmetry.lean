/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Antiperiodic
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Half-period symmetry of periodic means and primitives

Symmetries of a periodic function force its mean to vanish, and some of them pass to its
primitives. This file records the ones used when averaging periodically forced equations.

A function `f : ℝ → E` with `f (t + P / 2) = -f t` (antiperiodic with antiperiod `P / 2`) has
mean zero over `P` (`Function.Antiperiodic.mean_eq_zero`). For `f` integrable over one period, the
mean-subtracted primitive `Q = PeriodicAveraging.primitive P f` then satisfies
`Q (t + P / 2) = Q (P / 2) - Q t` (`PeriodicAveraging.primitive_add_half`), so its period mean is
`Q (P / 2) / 2` (`PeriodicAveraging.mean_primitive_of_antiperiodic`). Consequently the centered
primitive has the same antiperiodicity as `f` (`PeriodicAveraging.centeredPrimitive_antiperiodic`),
and when `E` is complete it is the only primitive of `f` that does
(`PeriodicAveraging.antiperiodic_iff_eq_centeredPrimitive`). The primitive vanishing at zero is
antiperiodic exactly when `f` integrates to zero over a half period
(`PeriodicAveraging.antiperiodic_primitive_iff`). For `sin` with period `2 * π` this fails: the
primitive vanishing at zero is `1 - cos` (`PeriodicAveraging.primitive_sin`), which is not
antiperiodic (`PeriodicAveraging.not_antiperiodic_primitive_sin`), while the centered primitive is
`-cos` (`PeriodicAveraging.centeredPrimitive_sin`).

A periodic function that is odd about some phase `φ`, meaning `f (φ - τ) = -f (φ + τ)`, also has
mean zero (`Function.Periodic.mean_eq_zero_of_odd`). Finally, a function with period `c` has the
same mean over `2 * c` as over `c` (`Function.Periodic.mean_two_mul`).

The mean-zero statements need no integrability hypothesis: when `f` is not integrable over a
period, its mean is zero by convention.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8.
-/

public section

open MeasureTheory Real

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P c : ℝ} {f : ℝ → E}

/-- A function antiperiodic with antiperiod `P / 2` has mean zero over `P`. -/
theorem _root_.Function.Antiperiodic.mean_eq_zero (hp : Function.Antiperiodic f (P / 2)) :
    mean P f = 0 := by
  have h := hp.intervalIntegral_add_two_mul_eq_zero 0
  rw [zero_add, mul_div_cancel₀ P two_ne_zero] at h
  rw [mean_eq_smul_integral, h, smul_zero]

/-- A function with period `c` has the same mean over `2 * c` as over `c`. -/
theorem _root_.Function.Periodic.mean_two_mul (hp : Function.Periodic f c) :
    mean (2 * c) f = mean c f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mul_zero]
  have hmem : c ∈ Set.uIcc 0 (2 * c) := by
    rcases le_total 0 c with h | h
    · exact Set.mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)
    · exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)
  have hint : ∫ t in 0..2 * c, f t = (2 : ℝ) • ∫ t in 0..c, f t := by
    by_cases hf : IntervalIntegrable f volume 0 c
    · have hloc := hp.intervalIntegrable₀ hc hf
      rw [two_mul, ← intervalIntegral.integral_add_adjacent_intervals (hloc 0 c) (hloc c (c + c)),
        hp.intervalIntegral_add_eq c 0, zero_add, two_smul]
    · have hf' : ¬IntervalIntegrable f volume 0 (2 * c) := fun h =>
        hf (h.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem))
      rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hf', smul_zero]
  rw [mean_eq_smul_integral, mean_eq_smul_integral, hint, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

/-- A `P`-periodic function that is odd about some phase `φ`, in the sense that
`τ ↦ f (φ + τ)` is odd, has mean zero over `P`. -/
theorem _root_.Function.Periodic.mean_eq_zero_of_odd (hp : Function.Periodic f P) {φ : ℝ}
    (hodd : Function.Odd fun τ => f (φ + τ)) : mean P f = 0 := by
  have h := hp.intervalIntegral_add_eq 0 (φ + -(P / 2))
  rw [zero_add, show φ + -(P / 2) + P = φ + P / 2 by ring,
    ← intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_eq_zero_of_odd (g := fun τ => f (φ + τ))
      (Filter.Eventually.of_forall hodd)] at h
  rw [mean_eq_smul_integral, h, smul_zero]

omit [NormedSpace ℝ E] in
/-- A function antiperiodic with antiperiod `P / 2` is `P`-periodic. -/
private theorem periodic_of_antiperiodic (hp : Function.Antiperiodic f (P / 2)) :
    Function.Periodic f P := fun t => by
  rw [← add_halves P, ← add_assoc, hp, hp, neg_neg]

/-- A function antiperiodic with antiperiod `0` vanishes. -/
private theorem eq_zero_of_antiperiodic_zero (hp : Function.Antiperiodic f (0 / 2)) : f = 0 := by
  funext t
  have h := hp t
  rw [zero_div, add_zero, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- A function antiperiodic with antiperiod `P / 2` and integrable over `[0, P]` is integrable
over every bounded interval. -/
private theorem intervalIntegrable_of_antiperiodic (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [eq_zero_of_antiperiodic_zero hp]
    exact intervalIntegrable_const
  · exact (periodic_of_antiperiodic hp).intervalIntegrable₀ hP hf a b

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, translating the
mean-subtracted primitive by the half period reflects it about half its value at `P / 2`:
`primitive P f (t + P / 2) = primitive P f (P / 2) - primitive P f t`. -/
theorem primitive_add_half (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) (t : ℝ) :
    primitive P f (t + P / 2) = primitive P f (P / 2) - primitive P f t := by
  have hint := intervalIntegrable_of_antiperiodic hp hf
  have hshift := hp.intervalIntegral_add_eq_neg 0 t
  rw [zero_add] at hshift
  simp only [primitive_def, hp.mean_eq_zero, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (P / 2)) (hint (P / 2) _),
    hshift, sub_eq_add_neg]

/-- For `f` antiperiodic with antiperiod `P / 2` and integrable over `[0, P]`, the period mean of
the mean-subtracted primitive is half its value at `P / 2`. -/
theorem mean_primitive_of_antiperiodic (hp : Function.Antiperiodic f (P / 2))
    (hf : IntervalIntegrable f volume 0 P) :
    mean P (primitive P f) = (2 : ℝ)⁻¹ • primitive P f (P / 2) := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [mean_period_zero, primitive_def, eq_zero_of_antiperiodic_zero hp, zero_div]
    simp
  by_cases hE : CompleteSpace E
  swap
  · rw [mean_of_not_completeSpace hE, primitive_def,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_of_not_completeSpace hE,
      smul_zero, smul_zero]
  have hint := intervalIntegrable_of_antiperiodic hp hf
  have hQ : Continuous (primitive P f) := by
    have h := intervalIntegral.continuous_primitive
      (fun a b => (hint a b).sub (intervalIntegrable_const (c := mean P f))) 0
    exact h.congr fun t => (primitive_def P f t).symm
  have hQper := primitive_periodic (periodic_of_antiperiodic hp) hf
  -- Averaging `Q (t + P / 2) + Q t = Q (P / 2)` over a period gives `2 • mean P Q = Q (P / 2)`.
  have hsum : mean P (fun t => primitive P f (t + P / 2) + primitive P f t) =
      mean P (primitive P f) + mean P (primitive P f) := by
    have hfun : (fun t => primitive P f (t + P / 2) + primitive P f t) =
        (fun t => primitive P f (t + P / 2)) + primitive P f := rfl
    rw [hfun, mean_add (f := fun t => primitive P f (t + P / 2))
      ((hQ.comp (continuous_id.add continuous_const)).intervalIntegrable 0 P)
      (hQ.intervalIntegrable 0 P)]
    congr 1
    simpa only [add_comm] using hQper.mean_comp_add_left (P / 2)
  simp only [primitive_add_half hp hf, sub_add_cancel, mean_const hP, ← two_smul ℝ] at hsum
  rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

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
    Function.Antiperiodic (centeredPrimitive P f) (P / 2) := fun t => by
  rw [centeredPrimitive_eq_of_antiperiodic hp hf, centeredPrimitive_eq_of_antiperiodic hp hf,
    primitive_add_half hp hf]
  module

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
  rw [primitive_add_half hp hf, h, zero_sub]

/-- Over a complete space, for `f` antiperiodic with antiperiod `P / 2` and integrable over
`[0, P]`, the centered primitive is the only antiperiodic primitive: a function `F` with
derivative `f` everywhere is antiperiodic with antiperiod `P / 2` if and only if it is the
centered primitive. -/
theorem antiperiodic_iff_eq_centeredPrimitive [CompleteSpace E]
    (hp : Function.Antiperiodic f (P / 2)) (hf : IntervalIntegrable f volume 0 P) {F : ℝ → E}
    (hF : ∀ t, HasDerivAt F (f t) t) :
    Function.Antiperiodic F (P / 2) ↔ F = centeredPrimitive P f := by
  refine ⟨fun hFa => ?_, fun h => h ▸ centeredPrimitive_antiperiodic hp hf⟩
  rcases eq_or_ne P 0 with rfl | hP
  · rw [eq_zero_of_antiperiodic_zero hFa]
    funext t
    simp [centeredPrimitive_def, primitive_def, eq_zero_of_antiperiodic_zero hp]
  exact eq_centeredPrimitive_of_hasDerivAt hP (intervalIntegrable_of_antiperiodic hp hf)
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
