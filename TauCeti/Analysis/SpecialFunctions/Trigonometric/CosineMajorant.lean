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
@[expose] noncomputable def cosineSum (c : List ℤ) (x : ℝ) : ℝ :=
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
The resulting ratio `5 * 10484 / 60000 = 2621 / 3000` is below `7 / 8`. -/
theorem abs_quintic_le (x : ℝ) :
    |cosineSum [9314, 17882, 15734, 12168, 7518, 2616] x| ≤
      cosineSum [10484, 18615, 14470, 10505, 6899, 3884, 1501, -99, -879, -774, -41, 628, 390,
                 -66, -140, -182, -104, -6, 97, 130, 75, -51, -123, -60, 35, 38, 38, 24, -6, -29,
                 -36, -13, 20, 34, 9, -16, -9] x := by
  refine majorize (k := 100000000) (by decide) _ _
    [203015, 353432, 484693, 583168, 723534, 663352, 374481, 276898, 126448, -22799, -168717,
     -49939, 34318, -14777, 26889, 43259, 33917, -44818, -30990, -7479, 4600, 20088, 10189, -1790,
     4759, -10304, -16330, -4831, 16678, 13636, -3828, -7742, -7873, 1515, 7520, 141, -2322]
    [73892, -4728, -73935, -46942, -16262, 93490, 133779, -84482, -113411, -57388, 33858, 149093,
     52068, -112007, -60867, -24563, 49769, 63474, -599, -29749, -9104, -16170, -6592, 4341,
     28101, 10534, -1761, -16418, -20047, 3425, 10621, 3642, 4328, 7478, -993, -11128,
     -6379] ?_ ?_ x
  · decide +kernel
  · decide +kernel

end CosineMajorant

end TauCeti
