/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mean-value trapezoidal error

With no subintervals, `trapezoidal_integral_zero` gives zero for any integrand and endpoints.
`trapezoidal_integral_eq_mul_sum_range_sub` writes the composite rule with step `h` and `K` cells
through the values at the `K + 1` nodes: `h` times their sum minus half the two end values.

For a `C²` function on `[a, b]` and `0 < N`, `exists_trapezoidal_error_eq` gives
the signed composite trapezoidal error as `(b - a) * ((b - a) / N) ^ 2 / 12`
times the second derivative within `[a, b]` at some point of that interval.
The bound `abs_trapezoidal_error_sub_quadratic_le` extends Mathlib’s
`trapezoidal_error_le_of_c2` to a second derivative bounded around a constant.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

/-- The trapezoidal rule with no subintervals is zero. -/
@[simp] theorem trapezoidal_integral_zero (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidal_integral f 0 a b = 0 := by
  simp [trapezoidal_integral]

/-- The composite trapezoidal rule with step `h` and `K` cells, starting at `p₀`, is `h` times the
sum of the values at the nodes `p₀ + j h`, `0 ≤ j ≤ K`, minus half of the two end values. -/
theorem trapezoidal_integral_eq_mul_sum_range_sub (f : ℝ → ℝ) (K : ℕ) (p₀ h : ℝ) :
    trapezoidal_integral f K p₀ (p₀ + K * h) =
      h * (∑ j ∈ Finset.range (K + 1), f (p₀ + j * h) - (f p₀ + f (p₀ + K * h)) / 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  -- The sum of the values is the sum of the trapezoid averages plus half of the end values.
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), f (p₀ + j * h) =
      ∑ j ∈ Finset.range n, (f (p₀ + j * h) + f (p₀ + (j + 1) * h)) / 2 +
        (f p₀ + f (p₀ + n * h)) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring
  rw [← sum_trapezoidal_integral_adjacent_intervals hK, hsum, add_sub_cancel_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trapezoidal_integral_one]
  ring

/-- The signed `trapezoidal_error` of a difference of interval-integrable functions
is the difference of their errors. -/
theorem trapezoidal_error_sub {f g : ℝ → ℝ} {a b : ℝ} (N : ℕ)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    trapezoidal_error (f - g) N a b = trapezoidal_error f N a b - trapezoidal_error g N a b := by
  simp only [trapezoidal_error, intervalIntegral.integral_sub hf hg, trapezoidal_integral,
    Pi.sub_apply, Finset.sum_sub_distrib]
  ring

/-- For the quadratic `x ↦ (c / 2) * x ^ 2`, the signed `trapezoidal_error` is
the constant second derivative `c` times `(b - a) * ((b - a) / N) ^ 2 / 12`, for `0 < N`. -/
theorem trapezoidal_error_quadratic (c a b : ℝ) {N : ℕ} (hN : 0 < N) :
    trapezoidal_error (fun x => (c / 2) * x ^ 2) N a b =
      (b - a) * ((b - a) / N) ^ 2 / 12 * c := by
  let h : ℝ := (b - a) / N
  have hcast : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hend : a + N * h = b := by dsimp [h]; field_simp; ring
  have hpoly : Continuous (fun x : ℝ => (c / 2) * x ^ 2) := by fun_prop
  have hpanel (u v : ℝ) :
      trapezoidal_error (fun x => (c / 2) * x ^ 2) 1 u v = (v - u) ^ 3 / 12 * c := by
    rw [trapezoidal_error, trapezoidal_integral_one, intervalIntegral.integral_const_mul,
      integral_pow]
    ring
  calc
    _ = ∑ i ∈ Finset.range N, trapezoidal_error (fun x => (c / 2) * x ^ 2) 1
        (a + i * h) (a + (i + 1) * h) := by
      rw [sum_trapezoidal_error_adjacent_intervals hN (hpoly.intervalIntegrable _ _), hend]
    _ = ∑ _i ∈ Finset.range N, h ^ 3 / 12 * c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpanel]
      ring
    _ = (b - a) * h ^ 2 / 12 * c := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination h ^ 2 / 12 * c * hend

/-- For `0 < N`, if the second derivative taken within `[[a, b]]` of a `C²` function
differs from `c` by at most `r` on `[[a, b]]`, its signed `trapezoidal_error`
differs from the error for `x ↦ (c / 2) * x ^ 2` by at most
`|b - a| * ((b - a) / N) ^ 2 / 12 * r`. -/
theorem abs_trapezoidal_error_sub_quadratic_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f [[a, b]]) {c r : ℝ}
    (hbound : ∀ x ∈ [[a, b]], |iteratedDerivWithin 2 f [[a, b]] x - c| ≤ r)
    {N : ℕ} (hN : 0 < N) :
    |trapezoidal_error f N a b - (b - a) * ((b - a) / N) ^ 2 / 12 * c| ≤
      |b - a| * ((b - a) / N) ^ 2 / 12 * r := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  let q := fun x : ℝ => (c / 2) * x ^ 2
  have hq : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
  have hu : UniqueDiffOn ℝ [[a, b]] := uniqueDiffOn_uIcc hab
  have hcentered (x : ℝ) : |iteratedDerivWithin 2 (f - q) [[a, b]] x| ≤ r := by
    by_cases hx : x ∈ [[a, b]]
    · have hq_second : iteratedDerivWithin 2 q [[a, b]] x = c := by
        dsimp [q]
        rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_pow hx hu]
        norm_num [Nat.descFactorial]
      rw [iteratedDerivWithin_sub hx hu (hf x hx) hq.contDiffAt.contDiffWithinAt, hq_second]
      exact hbound x hx
    · have hnot : ¬ UniqueDiffWithinAt ℝ [[a, b]] x := fun h =>
        hx (by simpa only [isClosed_uIcc.closure_eq] using h.mem_closure)
      rw [iteratedDerivWithin_succ (n := 1), derivWithin_zero_of_not_uniqueDiffWithinAt hnot,
        abs_zero]
      exact (abs_nonneg _).trans (hbound a left_mem_uIcc)
  have hg : ContDiffOn ℝ 2 (f - q) [[a, b]] := hf.sub hq.contDiffOn
  have herr := trapezoidal_error_le_of_c2 hg hcentered hN
  rw [trapezoidal_error_sub N hf.continuousOn.intervalIntegrable
    (hq.continuous.intervalIntegrable _ _), trapezoidal_error_quadratic c a b hN] at herr
  convert herr using 1
  rw [div_pow, ← sq_abs (b - a)]
  ring

/-- For a `C²` function on `[a, b]`, the signed composite trapezoidal error is
`(b - a) * h ^ 2 / 12` times the second derivative at some point in `[a, b]`,
where the mesh width `h` is `(b - a) / N` and `0 < N`.
See Abramowitz–Stegun, formulas 25.4.1–25.4.2 (with the opposite error sign). -/
theorem exists_trapezoidal_error_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {N : ℕ} (hN : 0 < N) :
    ∃ ξ ∈ Icc a b, trapezoidal_error f N a b =
      (b - a) * ((b - a) / N) ^ 2 / 12 * iteratedDerivWithin 2 f (Icc a b) ξ := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨a, left_mem_Icc.mpr le_rfl, by simp⟩
  rw [← uIcc_of_le hab] at hf ⊢
  let d := iteratedDerivWithin 2 f [[a, b]]
  have hd : ContinuousOn d [[a, b]] :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hab'.ne)
  obtain ⟨u, hu_mem, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hd
  obtain ⟨v, hv_mem, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hd
  let c := (d u + d v) / 2
  let r := (d v - d u) / 2
  have hbound (x : ℝ) (hx : x ∈ [[a, b]]) : |d x - c| ≤ r := by
    have hxlo : d u ≤ d x := hmin hx
    have hxhi : d x ≤ d v := hmax hx
    rw [abs_le]
    dsimp [c, r]
    exact ⟨by linarith only [hxlo], by linarith only [hxhi]⟩
  let K := (b - a) * ((b - a) / N) ^ 2 / 12
  have hK : 0 < K := by dsimp [K]; positivity
  have herror : |trapezoidal_error f N a b - K * c| ≤ K * r := by
    have herr := abs_trapezoidal_error_sub_quadratic_le hf hbound hN
    rw [abs_of_pos (sub_pos.mpr hab')] at herr
    exact herr
  have hmem : trapezoidal_error f N a b / K ∈ Icc (d u) (d v) := by
    rw [mem_Icc, le_div_iff₀ hK, div_le_iff₀ hK]
    obtain ⟨hl, hh⟩ := abs_le.mp herror
    dsimp [c, r] at hl hh
    constructor <;> linarith
  obtain ⟨ξ, hξ, hval⟩ := isPreconnected_uIcc.intermediate_value hu_mem hv_mem hd hmem
  have hscaled : d ξ * K = trapezoidal_error f N a b := (eq_div_iff hK.ne').mp hval
  exact ⟨ξ, hξ, hscaled.symm.trans (mul_comm _ _)⟩

end TauCeti
