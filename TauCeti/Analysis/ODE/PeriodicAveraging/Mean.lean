/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The mean over a period

`PeriodicAveraging.mean` specializes Mathlib's normalized interval average to the interval
from zero to a period. It is the time-average used to form the averaged vector field of a
periodic ODE `x′ = ε f(t, x)`. `PeriodicAveraging.mean_eq_smul_integral` gives the Bochner integral
formula, `PeriodicAveraging.integral_eq_smul_mean` recovers the integral from the mean over a
nonzero period, and the evaluation and linearity lemmas describe how the mean acts on functions.
`PeriodicAveraging.norm_mean_le` and `PeriodicAveraging.norm_mean_le_of_forall_norm_le` bound
the mean by the mean of the norm and by a uniform bound on the function, and
`PeriodicAveraging.lipschitzWith_mean` transfers a uniform Lipschitz bound in a parameter to the
mean. `PeriodicAveraging.mean_comp_div` rescales time and the averaging interval together.
For periodic functions, `Function.Periodic.intervalAverage_eq_mean` and
`Function.Periodic.mean_comp_add_left` express invariance under translation of the
interval and of the integrand, respectively, and `Function.Periodic.mean_comp_neg` expresses
invariance under time reversal.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of `f` over one period `P`, taken as the normalized average from `0` to `P`.
The definition does not require `f` to be periodic. -/
noncomputable def mean (P : ℝ) (f : ℝ → E) : E :=
  ⨍ t in (0 : ℝ)..P, f t

/-- The period mean is the normalized interval average from zero to the period. -/
theorem mean_def (P : ℝ) (f : ℝ → E) : mean P f = ⨍ t in (0 : ℝ)..P, f t := by
  rfl

/-- The mean over `P` is the oriented Bochner interval integral scaled by `P⁻¹`. -/
theorem mean_eq_smul_integral (P : ℝ) (f : ℝ → E) : mean P f = P⁻¹ • ∫ t in 0..P, f t := by
  rw [mean_def, interval_average_eq, sub_zero]

/-- Over a nonzero period `P`, the oriented integral from `0` to `P` is `P` times the mean. -/
theorem integral_eq_smul_mean {P : ℝ} (hP : P ≠ 0) (f : ℝ → E) :
    ∫ t in 0..P, f t = P • mean P f := by
  rw [mean_eq_smul_integral, smul_smul, mul_inv_cancel₀ hP, one_smul]

/-- Stretching time and the averaging interval by the same nonzero factor preserves the
mean. A negative factor also reverses the orientation of the interval. -/
@[simp]
theorem mean_comp_div (P : ℝ) (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    mean (c * P) (fun t => f (t / c)) = mean P f := by
  rw [mean_eq_smul_integral, intervalIntegral.integral_comp_div f hc, zero_div,
    mul_div_cancel_left₀ _ hc, smul_smul, mean_eq_smul_integral]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

section

variable {P : ℝ} {f : ℝ → E}

/-- The average over any interval of one period equals the mean based at zero. -/
theorem _root_.Function.Periodic.intervalAverage_eq_mean (hf : Function.Periodic f P) (a : ℝ) :
    (⨍ t in a..a + P, f t) = mean P f := by
  rw [interval_average_eq, add_sub_cancel_left, hf.intervalIntegral_add_eq a 0, zero_add,
    mean_eq_smul_integral]

/-- Changing the initial phase of a periodic function preserves its mean. -/
theorem _root_.Function.Periodic.mean_comp_add_left (hf : Function.Periodic f P) (α : ℝ) :
    mean P (fun t => f (α + t)) = mean P f := by
  rw [mean_eq_smul_integral, intervalIntegral.integral_comp_add_left, add_zero,
    ← hf.intervalAverage_eq_mean α, interval_average_eq, add_sub_cancel_left]

/-- Reversing time in a periodic function preserves its mean. -/
theorem _root_.Function.Periodic.mean_comp_neg (hf : Function.Periodic f P) :
    mean P (fun t => f (-t)) = mean P f := by
  have h := hf.intervalIntegral_add_eq (-P) 0
  rw [neg_add_cancel, zero_add] at h
  rw [mean_eq_smul_integral, intervalIntegral.integral_comp_neg, neg_zero, h,
    mean_eq_smul_integral]

end

/-- The mean of the zero function is zero. -/
@[simp]
theorem mean_zero (P : ℝ) : mean P (0 : ℝ → E) = 0 := by
  rw [mean_eq_smul_integral]
  simp

/-- The mean over a zero-length period is zero. -/
@[simp]
theorem mean_period_zero (f : ℝ → E) : mean 0 f = 0 := by
  rw [mean_eq_smul_integral]
  simp

/-- In a real normed space that is not complete, every period mean is zero, since the Bochner
integral vanishes there. -/
theorem mean_of_not_completeSpace (hE : ¬CompleteSpace E) (P : ℝ) (f : ℝ → E) : mean P f = 0 := by
  rw [mean_eq_smul_integral, intervalIntegral.intervalIntegral_eq_integral_uIoc,
    integral_of_not_completeSpace hE, smul_zero, smul_zero]

/-- The mean is additive for functions integrable on the period interval. -/
theorem mean_add {P : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable f volume 0 P) (hg : IntervalIntegrable g volume 0 P) :
    mean P (f + g) = mean P f + mean P g := by
  simp only [mean_eq_smul_integral, Pi.add_apply, intervalIntegral.integral_add hf hg, smul_add]

/-- The mean preserves differences of functions integrable on the period interval. -/
theorem mean_sub {P : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable f volume 0 P) (hg : IntervalIntegrable g volume 0 P) :
    mean P (f - g) = mean P f - mean P g := by
  simp only [mean_eq_smul_integral, Pi.sub_apply, intervalIntegral.integral_sub hf hg, smul_sub]

/-- Negation commutes with the mean. -/
@[simp]
theorem mean_neg (P : ℝ) (f : ℝ → E) : mean P (-f) = -mean P f := by
  simp only [mean_eq_smul_integral, Pi.neg_apply, intervalIntegral.integral_neg, smul_neg]

/-- Real scalar multiplication commutes with the mean. -/
@[simp]
theorem mean_smul (P : ℝ) (c : ℝ) (f : ℝ → E) : mean P (c • f) = c • mean P f := by
  simp only [mean_eq_smul_integral, Pi.smul_apply, intervalIntegral.integral_smul]
  exact smul_comm _ _ _

/-- The period mean commutes with a continuous real-linear map between Banach spaces when
the function is integrable on the period interval. -/
theorem _root_.ContinuousLinearMap.mean_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {P : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume 0 P) :
    mean P (fun t => L (f t)) = L (mean P f) := by
  simp only [mean_eq_smul_integral, L.intervalIntegral_comp_comm hf, map_smul]

/-- The mean of a constant `c` over a nonzero period in a real Banach space is `c`. -/
@[simp]
theorem mean_const [CompleteSpace E] {P : ℝ} (hP : P ≠ 0) (c : E) : mean P (fun _ => c) = c := by
  have h := integral_eq_smul_mean hP fun _ => c
  rw [intervalIntegral.integral_const, sub_zero] at h
  exact (smul_right_injective E hP h).symm

/-- The norm of the period mean is at most the period mean of the norm. By
`PeriodicAveraging.mean_eq_smul_integral`, the right-hand side is `P⁻¹ * ∫ t in 0..P, ‖f t‖`.
No integrability or sign condition on `P` is needed. -/
theorem norm_mean_le (P : ℝ) (f : ℝ → E) : ‖mean P f‖ ≤ mean P (fun t => ‖f t‖) := by
  rw [mean_def, mean_def, average_eq', average_eq']
  exact norm_integral_le_integral_norm f

/-- A uniform bound `M` on `‖f‖` bounds the norm of the period mean of `f` by `M`, for every
period `P`. -/
theorem norm_mean_le_of_forall_norm_le {P M : ℝ} {f : ℝ → E} (hM : ∀ t, ‖f t‖ ≤ M) :
    ‖mean P f‖ ≤ M := by
  rcases eq_or_ne P 0 with rfl | hP
  · simpa using (norm_nonneg _).trans (hM 0)
  have hint : ‖∫ t in 0..P, f t‖ ≤ M * |P - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hM t
  rw [mean_eq_smul_integral, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |P|⁻¹ * ‖∫ t in 0..P, f t‖ ≤ |P|⁻¹ * (M * |P - 0|) := by gcongr
    _ = M := by
      rw [sub_zero]
      field_simp [abs_ne_zero.2 hP]

/-- If a family `g x` of functions integrable over the period interval is `K`-Lipschitz in the
parameter `x` uniformly in time, then its period mean is `K`-Lipschitz in `x`, for every
period `P`. -/
theorem lipschitzWith_mean {X : Type*} [PseudoMetricSpace X] {P : ℝ} {K : ℝ≥0} {g : X → ℝ → E}
    (hg : ∀ t, LipschitzWith K fun x => g x t)
    (hint : ∀ x, IntervalIntegrable (g x) volume 0 P) :
    LipschitzWith K fun x => mean P (g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← mean_sub (hint x) (hint y)]
  refine norm_mean_le_of_forall_norm_le fun t => ?_
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact (hg t).dist_le_mul x y

end TauCeti.PeriodicAveraging
