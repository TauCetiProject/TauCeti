/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cosine majorants for short prime intervals

A symmetric sum of five pairs of translates and a central term has a
degree-five cosine polynomial as its Fourier multiplier. To bound the
absolute value on the zero side of a smoothed explicit formula, we need
a majorant with a small constant term. We give two pointwise certificates.

The calculation is exact. To show that a cosine polynomial is nonnegative,
subtract a multiple of a squared modulus. If the remaining constant dominates
the absolute values of the other coefficients, the triangle inequality
finishes the proof. The coefficients of the square are integral
autocorrelations. Only these integer operations are checked by reduction.

The application is the Fourier optimization in Carneiro, Milinovich and
Soundararajan, *Fourier optimization and prime gaps*, Theorem 5. The
polynomials here are discrete alternatives to the test functions in that paper.
-/

public section

open Real Finset

namespace TauCeti

/-- The cosine polynomial with the given integral coefficients, constant term first. -/
noncomputable def cosineSum (c : List ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ range c.length, ((c[j]?.getD 0 : ℤ) : ℝ) * cos (j * x)

namespace CosineMajorant

private noncomputable def series (f : ℝ → ℝ) (x : ℝ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: c, t => a * f t + series f x c (t + x)

private theorem series_eq (c : List ℤ) (x t : ℝ) :
    series cos x c t =
      ∑ j ∈ range c.length, ((c[j]?.getD 0 : ℤ) : ℝ) * cos (t + j * x) := by
  induction c generalizing t with
  | nil => simp [series]
  | cons a c ih =>
    rw [series, ih, List.length_cons, sum_range_succ']
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    refine congrArg (· + (a : ℝ) * cos t) (sum_congr rfl fun j _ ↦ ?_)
    rw [show t + x + j * x = t + (j * x + x) by ring]

private theorem series_zero (c : List ℤ) (x : ℝ) :
    series cos x c 0 = cosineSum c x := by
  simp only [series_eq, zero_add, cosineSum]

private noncomputable def combine : List ℤ → List ℤ → List ℤ
  | [], d => d
  | a :: c, [] => a :: c
  | a :: c, b :: d => (a + b) :: combine c d

private theorem series_combine (c d : List ℤ) (x t : ℝ) :
    series cos x (combine c d) t = series cos x c t + series cos x d t := by
  induction c generalizing d t with
  | nil => simp [combine, series]
  | cons a c ih =>
    cases d with
    | nil => simp [combine, series]
    | cons b d =>
      simp only [combine, series, ih, Int.cast_add]
      ring

private theorem series_scale (a : ℤ) (c : List ℤ) (x t : ℝ) :
    series cos x (c.map (a * ·)) t = a * series cos x c t := by
  induction c generalizing t with
  | nil => simp [series]
  | cons b c ih =>
    simp only [List.map_cons, series, ih, Int.cast_mul]
    ring

private theorem series_sub (c : List ℤ) (x s t : ℝ) :
    series cos x c (s - t) =
      series cos x c s * cos t + series sin x c s * sin t := by
  induction c generalizing s with
  | nil => simp [series]
  | cons a c ih =>
    rw [series, series, series, show s - t + x = s + x - t by ring, ih, cos_sub]
    ring

/-- The cosine coefficients of the squared modulus of a polynomial on the circle. -/
private noncomputable def square : List ℤ → List ℤ
  | [] => []
  | a :: c => combine (a * a :: c.map (2 * a * ·)) (square c)

private theorem series_square (c : List ℤ) (x t : ℝ) :
    series cos x (square c) 0 = series cos x c t ^ 2 + series sin x c t ^ 2 := by
  induction c generalizing t with
  | nil => simp [series, square]
  | cons a c ih =>
    have h := series_sub c x (t + x) t
    rw [add_sub_cancel_left] at h
    rw [square, series_combine, series, zero_add, series_scale, h, ih (t + x), series, series,
      cos_zero]
    push_cast
    linear_combination - (a : ℝ) ^ 2 * cos_sq_add_sin_sq t

private noncomputable def mass : List ℤ → ℤ
  | [] => 0
  | a :: c => |a| + mass c

private theorem abs_series_le (c : List ℤ) (x t : ℝ) :
    |series cos x c t| ≤ (mass c : ℝ) := by
  induction c generalizing t with
  | nil => simp [series, mass]
  | cons a c ih =>
    rw [series, mass, Int.cast_add, Int.cast_abs]
    refine (abs_add_le ..).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

private noncomputable def dominated : List ℤ → Bool
  | [] => true
  | a :: c => decide (mass c ≤ a)

private theorem series_nonneg {c : List ℤ} (h : dominated c) (x : ℝ) :
    0 ≤ series cos x c 0 := by
  cases c with
  | nil => simp [series]
  | cons a c =>
    have ha : mass c ≤ a := of_decide_eq_true h
    rw [series, cos_zero, mul_one, zero_add]
    have hh := (abs_le.mp (abs_series_le c x x)).1
    linarith only [hh, (Int.cast_le.mpr ha : (mass c : ℝ) ≤ a)]

private noncomputable def residual (k : ℤ) (p q a : List ℤ) : List ℤ :=
  combine (q.map (k * ·)) (combine (p.map (k * ·)) ((square a).map ((-1 : ℤ) * ·)))

private theorem sum_nonneg {k : ℤ} (hk : 0 < k) {p q a : List ℤ}
    (h : dominated (residual k p q a)) (x : ℝ) : 0 ≤ cosineSum q x + cosineSum p x := by
  have he := series_nonneg h x
  rw [residual, series_combine, series_combine, series_scale, series_scale, series_scale,
    series_square a x 0, series_zero q, series_zero p] at he
  push_cast at he
  apply nonneg_of_mul_nonneg_right _ (Int.cast_pos.mpr hk : (0 : ℝ) < k)
  linarith only [he, sq_nonneg (series cos x a 0), sq_nonneg (series sin x a 0)]

private theorem majorize {k : ℤ} (hk : 0 < k) (p q a b : List ℤ)
    (ha : dominated (residual k p q a))
    (hb : dominated (residual k (p.map ((-1 : ℤ) * ·)) q b)) (x : ℝ) :
    |cosineSum p x| ≤ cosineSum q x := by
  have h := sum_nonneg hk hb x
  rw [← series_zero, ← series_zero, series_scale, series_zero q, series_zero p] at h
  push_cast at h
  exact abs_le.mpr ⟨by linarith only [sum_nonneg hk ha x], by linarith only [h]⟩

/-- A three-translate weight with no edge terms. Twice the constant
of the majorant divided by the sum of the original coefficients is
`9502 / 10000`. -/
theorem abs_linear_le (x : ℝ) :
    |cosineSum [8088, 11912] x| ≤
      cosineSum [9502, 9352, 1980, -1267, 609, -138, -100, 142, -76] x := by
  refine majorize (k := 250000) (by decide) _ _
    [30321, 53940, 22288, -7678, 61, 2457, -2218, 1144, -314]
    [4582, -7399, 9195, -9427, 8038, -5409, 2265, 511, -2081] ?_ ?_ x
  · decide +kernel
  · decide +kernel

/-- An eleven-translate weight. Subtracting twice the last coefficient
to pay for two outer half-triangles at density four leaves
`9314 + 17882 + 15734 + 12168 + 7518 - 2616 = 60000`.
The resulting ratio `5 * 10522 / 60000 = 5261 / 6000` is below `22 / 25`. -/
theorem abs_quintic_le (x : ℝ) :
    |cosineSum [9314, 17882, 15734, 12168, 7518, 2616] x| ≤
      cosineSum [10522, 18655, 14457, 10462, 6857, 3862, 1513, -62, -838, -764, -68, 588, 371,
                 -62, -113, -156, -87, -16, 69, 96, 65, -29, -80, -32, 30] x := by
  refine majorize (k := 250000) (by decide) _ _
    [11562, 19046, 25246, 30441, 36631, 31737, 16766, 12388, 5115, -2139, -7799, -1663, 2278,
     -526, 1384, 1403, 909, -2182, -1007, 47, 682, 965, -131, -882, 328]
    [4662, 895, -4270, -3563, -1844, 4465, 8143, -2644, -5801, -3860, 166, 6726, 4062, -4123,
     -2700, -1918, 1031, 2440, 650, -357, 352, -838, -1212, -1003, 814] ?_ ?_ x
  · decide +kernel
  · decide +kernel

end CosineMajorant

end TauCeti
