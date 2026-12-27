/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.NumberTheory.SelbergSieve.Chen.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import Mathlib.Tactic.FieldSimp

/-!
# The principal integral in the switched sieve

On the interval from 1/10 to 1/3, write `log (2 - 3x) = log 2 + log (1 - 3x/2)`.
The series parameter is at most 1/2. The moments of its terms obey a one-step
recurrence, leaving only rational arithmetic and three fixed logarithms.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, Lemma 8, pp. 124–125, equations (23)–(24).
-/

public section

open Real Finset MeasureTheory

noncomputable section

namespace TauCeti.SieveWeighted.Chen

/-- The integral in the principal term of Chen's switched estimate. -/
@[expose] def switchedIntegral : ℝ :=
  ∫ x : ℝ in (1/10)..(1/3), log (2 - 3 * x) / (x * (1 - x))

private def coeff (n : ℕ) : ℚ := (3 / 2 : ℚ) ^ (n + 1) / (n + 1)

/-- The first coordinate keeps the truncated integral. The second keeps the
moment needed in the next step. -/
private def stage (a b : ℚ) (n : ℕ) : ℚ × ℚ :=
  Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a, b) (fun k z ↦
    (z.1 - coeff k * z.2,
      z.2 - ((1 / 3 : ℚ) ^ (k + 1) - (1 / 10 : ℚ) ^ (k + 1)) / (k + 1))) n

private theorem numerical_lower :
    let z := stage 1.04254700691941 0.30010459245033808076 35
    (0.4909952010044 : ℚ) < z.1 - 2 * (coeff 35 * z.2) := by
  decide +kernel

private theorem numerical_upper :
    (stage 1.04254700691942 0.30010459245033808075 35).1 < 0.4909952010045 := by
  decide +kernel

private theorem log_two :
    0.693147180559945 ≤ log 2 ∧ log 2 ≤ 0.693147180559946 := by
  have hx : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hx' : (1 : ℝ) / 3 < 1 := by norm_num
  have hl := sum_range_le_log_div hx hx' 17
  have hu := log_div_le_sum_range_add hx hx' 17
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith only [hl, hu]

private theorem log_halves :
    0.405465108108164 ≤ log (3 / 2) ∧ log (3 / 2) ≤ 0.405465108108165 := by
  have hx : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hx' : (1 : ℝ) / 5 < 1 := by norm_num
  have hl := sum_range_le_log_div hx hx' 12
  have hu := log_div_le_sum_range_add hx hx' 12
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith only [hl, hu]

private theorem log_mass :
    1.04254700691941 ≤ log 2 * log (9 / 2) ∧ log 2 * log (9 / 2) ≤ 1.04254700691942 := by
  have hw : log (9 / 2) = log 2 + 2 * log (3 / 2) := by
    rw [show (9 : ℝ) / 2 = 2 * (3 / 2) ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_two]
  obtain ⟨ha, hb⟩ := log_two
  obtain ⟨h₁, h₂⟩ := log_halves
  have hc : 1.504077396776273 ≤ log (9 / 2) := by linarith
  have hd : log (9 / 2) ≤ 1.504077396776276 := by linarith
  exact ⟨le_trans (by norm_num) (mul_le_mul ha hc (by norm_num) (log_nonneg (by norm_num))),
    le_trans (mul_le_mul hb hd (log_nonneg (by norm_num)) (by norm_num)) (by norm_num)⟩

private theorem log_ratio :
    0.30010459245033808075 ≤ log (27 / 20) ∧ log (27 / 20) ≤ 0.30010459245033808076 := by
  have hx : (0 : ℝ) ≤ 7 / 47 := by norm_num
  have hx' : (7 : ℝ) / 47 < 1 := by norm_num
  have hl := sum_range_le_log_div hx hx' 14
  have hu := log_div_le_sum_range_add hx hx' 14
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith only [hl, hu]

private abbrev lo : ℝ := 1 / 10
private abbrev hi : ℝ := 1 / 3

private theorem endpoints : lo ≤ hi := by norm_num [lo, hi]

private def kernel (n : ℕ) (x : ℝ) := x ^ n / (1 - x)

private def truncation (n : ℕ) (x : ℝ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ) (log 2 * (1 / x + 1 / (1 - x)))
    (fun k s ↦ s - (coeff k : ℝ) * kernel k x) n

private theorem truncation_zero (x : ℝ) :
    truncation 0 x = log 2 * (1 / x + 1 / (1 - x)) := rfl

private theorem truncation_succ (n : ℕ) (x : ℝ) :
    truncation (n + 1) x = truncation n x - (coeff n : ℝ) * kernel n x := rfl

private def moment (n : ℕ) : ℝ := ∫ x in lo..hi, kernel n x

private def approx (n : ℕ) : ℝ := ∫ x in lo..hi, truncation n x

private theorem kernel_integrable (n : ℕ) :
    IntervalIntegrable (kernel n) volume lo hi := by
  apply ContinuousOn.intervalIntegrable_of_Icc endpoints
  refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
  have h : x ≤ 1 / 3 := hx.2
  unfold kernel
  fun_prop (disch := linarith)

private theorem start_integrable :
    IntervalIntegrable (fun x : ℝ ↦ 1 / x) volume lo hi := by
  apply ContinuousOn.intervalIntegrable_of_Icc endpoints
  refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
  have h : 1 / 10 ≤ x := hx.1
  fun_prop (disch := linarith)

private theorem end_integrable :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (1 - x)) volume lo hi := by
  simpa only [kernel, pow_zero] using
    (show IntervalIntegrable (fun x ↦ kernel 0 x) volume lo hi from kernel_integrable 0)

private theorem truncation_integrable (n : ℕ) :
    IntervalIntegrable (truncation n) volume lo hi := by
  induction n with
  | zero => exact (start_integrable.add end_integrable).const_mul _
  | succ n ih => exact ih.sub ((kernel_integrable n).const_mul _)

private theorem moment_zero : moment 0 = log (27 / 20) := by
  simp only [moment, kernel, pow_zero]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ 1 / x) 1,
    integral_one_div_of_pos (by norm_num [hi]) (by norm_num [lo])]
  norm_num [lo, hi]

private theorem moment_succ (n : ℕ) :
    moment (n + 1) = moment n - (hi ^ (n + 1) - lo ^ (n + 1)) / (n + 1) := by
  have hi' : IntervalIntegrable (fun x : ℝ ↦ x ^ n) volume lo hi :=
    (continuous_id.pow n).intervalIntegrable _ _
  unfold moment
  rw [← integral_pow, ← intervalIntegral.integral_sub (kernel_integrable n) hi']
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le endpoints]
  intro x hx
  have h : x ≤ 1 / 3 := hx.2
  have h' : 0 < 1 - x := by linarith
  unfold kernel
  rw [pow_succ]
  field_simp
  ring

private theorem approx_zero : approx 0 = log 2 * log (9 / 2) := by
  have h : (∫ x : ℝ in lo..hi, 1 / (1 - x)) = log (27 / 20) := by
    simpa only [moment, kernel, pow_zero] using moment_zero
  simp only [approx, truncation_zero]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add start_integrable end_integrable, h,
    integral_one_div_of_pos (by norm_num [lo]) (by norm_num [hi]),
    ← log_mul (by norm_num [lo, hi]) (by norm_num)]
  norm_num [lo, hi]

private theorem approx_succ (n : ℕ) :
    approx (n + 1) = approx n - coeff n * moment n := by
  simp only [approx, truncation_succ, moment]
  rw [intervalIntegral.integral_sub (truncation_integrable n)
    ((kernel_integrable n).const_mul _), intervalIntegral.integral_const_mul]

private theorem coeff_nonneg (n : ℕ) : 0 ≤ (coeff n : ℝ) := by
  unfold coeff
  positivity

/-- Subtracting a positive multiple of a moment reverses its two bounds.
Track the lower approximation with the upper moment, and conversely. -/
private theorem stage_bounds (n : ℕ) :
    let z := stage 1.04254700691941 0.30010459245033808076 n
    let w := stage 1.04254700691942 0.30010459245033808075 n
    (z.1 : ℝ) ≤ approx n ∧ moment n ≤ z.2 ∧ approx n ≤ w.1 ∧ (w.2 : ℝ) ≤ moment n := by
  induction n with
  | zero =>
    norm_num [stage, approx_zero, moment_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [log_mass.1, log_mass.2, log_ratio.1, log_ratio.2]
  | succ n ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    simp only [stage, approx_succ, moment_succ, Rat.cast_sub, Rat.cast_mul]
    refine ⟨sub_le_sub ha (mul_le_mul_of_nonneg_left hb (coeff_nonneg n)), ?_,
      sub_le_sub hc (mul_le_mul_of_nonneg_left hd (coeff_nonneg n)), ?_⟩ <;>
      unfold lo hi <;> push_cast
    · exact sub_le_sub hb le_rfl
    · exact sub_le_sub hd le_rfl

private theorem scaled_kernel (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (coeff n : ℝ) * kernel n x =
      ((3 / 2 * x) ^ (n + 1) / (n + 1)) / (x * (1 - x)) := by
  unfold coeff kernel
  push_cast
  rw [mul_pow, pow_succ x]
  by_cases h : 1 - x = 0
  · simp [h]
  field_simp

private theorem truncation_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) (hx' : 1 - x ≠ 0) :
    truncation n x =
      (log 2 - ∑ k ∈ Icc 1 n, (3 / 2 * x) ^ k / (k : ℝ)) / (x * (1 - x)) := by
  induction n with
  | zero =>
    simp only [truncation_zero, show Icc (1 : ℕ) 0 = ∅ by decide, sum_empty, sub_zero]
    field_simp
    ring
  | succ n ih =>
    rw [truncation_succ, ih, scaled_kernel n hx, sum_Icc_succ_top (by omega),
      ← sub_div, sub_add_eq_sub_sub]
    push_cast
    rfl

private theorem pointwise (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    truncation n x - 2 * ((coeff n : ℝ) * kernel n x) ≤ log (2 - 3 * x) / (x * (1 - x)) ∧
    log (2 - 3 * x) / (x * (1 - x)) ≤ truncation n x := by
  let t := 3 / 2 * x
  have hl : 1 / 10 ≤ x := hx.1
  have hu : x ≤ 1 / 3 := hx.2
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < 1 - x := by linarith
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ 1 / 2 := by unfold t; linarith
  have ht' : t < 1 := by linarith
  have h₁ := neg_log_one_sub_sub_sum_Icc_nonneg ht₀ ht' n
  have h₂ := abs_neg_log_one_sub_sub_sum_Icc_le_div (x := t)
    (by rwa [abs_of_nonneg ht₀]) n
  rw [abs_of_nonneg ht₀, abs_of_nonneg h₁] at h₂
  have he : t ^ (n + 1) / ((n + 1) * (1 - t)) ≤ 2 * (t ^ (n + 1) / (n + 1)) := by
    have hpos : 0 < 1 - t := by linarith
    rw [← div_div, div_le_iff₀ hpos, mul_comm 2, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hlog : log (2 - 3 * x) = log 2 + log (1 - t) := by
    rw [← log_mul (by norm_num) (by linarith)]
    congr 1
    unfold t
    ring
  rw [truncation_eq n hx₀.ne' hx₁.ne', scaled_kernel n hx₀.ne',
    ← mul_div_assoc, ← sub_div, hlog]
  have hd := mul_pos hx₀ hx₁
  constructor <;> apply div_le_div_of_nonneg_right _ hd.le <;>
    unfold t at * <;> linarith only [h₁, h₂, he]

private theorem integral_bounds (n : ℕ) :
    approx n - 2 * ((coeff n : ℝ) * moment n) ≤ switchedIntegral ∧
      switchedIntegral ≤ approx n := by
  have hg : IntervalIntegrable
      (fun x : ℝ ↦ log (2 - 3 * x) / (x * (1 - x))) volume lo hi := by
    apply ContinuousOn.intervalIntegrable_of_Icc endpoints
    refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
    have hl : 1 / 10 ≤ x := hx.1
    have hu : x ≤ 1 / 3 := hx.2
    have hd : 0 < x * (1 - x) := mul_pos (by linarith) (by linarith)
    fun_prop (disch := linarith)
  have hc := (kernel_integrable n).const_mul (coeff n : ℝ)
  constructor
  · have h := intervalIntegral.integral_mono_on endpoints
      ((truncation_integrable n).sub (hc.const_mul 2)) hg fun _ hx ↦ (pointwise n hx).1
    rw [intervalIntegral.integral_sub (truncation_integrable n) (hc.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    exact h
  · exact intervalIntegral.integral_mono_on endpoints hg (truncation_integrable n)
      fun _ hx ↦ (pointwise n hx).2

/-- A two-sided enclosure of the principal integral in Chen's Lemma 8. The
width is `10⁻¹³`. The proof uses 35 terms and an integrated geometric tail. -/
theorem switchedIntegral_bounds :
    0.4909952010044 < switchedIntegral ∧ switchedIntegral < 0.4909952010045 := by
  obtain ⟨hl, hu⟩ := integral_bounds 35
  obtain ⟨ha, hb, hc, _⟩ := stage_bounds 35
  constructor
  · refine lt_of_lt_of_le ?_ (le_trans (sub_le_sub ha
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (coeff_nonneg _))
        (by norm_num : (0 : ℝ) ≤ 2))) hl)
    have h := Rat.cast_lt (K := ℝ) |>.mpr numerical_lower
    push_cast at h
    exact h
  · refine lt_of_le_of_lt (hu.trans hc) ?_
    have h := Rat.cast_lt (K := ℝ) |>.mpr numerical_upper
    push_cast at h
    exact h

/-- The difference of the two numerical main terms before rounding and
allowing for analytic errors. -/
theorem integral_main_term_bounds :
    let c := 8 * (log 4 - 1 / 2 * log 8 + correction) - 4 * switchedIntegral
    0.676826901618 < c ∧ c < 0.676826901620 := by
  dsimp only
  have h := log_halves
  rw [log_div (by norm_num) (by norm_num)] at h
  rw [lower_constant_eq]
  constructor <;> linarith only [h.1, h.2, log_two.1, log_two.2,
    switchedIntegral_bounds.1, switchedIntegral_bounds.2]

end TauCeti.SieveWeighted.Chen
