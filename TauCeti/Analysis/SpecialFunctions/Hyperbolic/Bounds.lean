/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds and nonvanishing estimates for hyperbolic functions

At a positive argument, the real hyperbolic cotangent is strictly smaller than the reciprocal
plus one third of the argument (`Real.cosh_div_sinh_lt_inv_add_div_three`). Two derivative
comparisons, each starting at zero, give the strict inequality. The radius sign is essential.

For positive `x`, `sinh x < x * cosh x` (`Real.sinh_lt_mul_cosh_of_pos`). At `x = d / 2`
this gives the exponential secant bound `2 * (exp d - 1) < d * (exp d + 1)`
(`Real.two_mul_exp_sub_one_lt_mul_exp_add_one`).

The Gaussian bound `Real.cosh_le_exp_half_sq` for `cosh` bounds a sum of two exponentials by the
mean and the squared difference of the exponents (`Real.exp_add_exp_le_two_mul_exp`), adapted
from `exp_add_exp_le_two` in `DLMF/Gamma/Inequalities.lean` of
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).

This converts hyperbolic cotangent comparison terms into reciprocal-plus-linear bounds
for distance-support estimates, comparing the matched hyperbolic and linear profiles.

For the hyperbolic tangent, `tanh (a + b) - tanh (a - b) = 2 sinh (2 b) / (cosh (2 a) + cosh (2 b))`
(`Real.tanh_add_sub_tanh_sub`), and so `|tanh (a + b) - tanh (a - b)| ≤ tanh (2 |b|)` if `|b| ≤ |a|`
(`Real.abs_tanh_add_sub_tanh_sub_le`). For
`x ≥ 0`, `tanh (2 x) ≤ 2 tanh x` (`Real.tanh_two_mul_le`).

At a nonnegative argument, `sinh x` is at least `x + x ^ 3 / 6`
(`Real.add_pow_three_div_six_le_sinh`), the first two terms of its power series. When
`x ^ 2 ≤ (2 n + 1) (n + 1)`, the sum of the first `n` terms of the power series of `cosh x` plus
twice the next term bounds `cosh x` from above (`Real.cosh_le_sum_range_add`).

For the complex hyperbolic functions on the imaginary axis,
`Complex.cosh_pi_mul_I_div_ne_zero` and `Complex.sinh_ofReal_mul_pi_mul_I_div_ne_zero` give
nonvanishing at rational multiples of `π * I` from the corresponding trigonometric positivity
bounds, and `Complex.norm_ofReal_tanh_lt_one` places the real hyperbolic tangent in the open unit
disc of `ℂ`.

On every vertical line the norm of `sinh` attains its minimum on the real axis
(`Complex.abs_sinh_re_le_norm_sinh`). Its only zero in `|Im z| < π` is the origin
(`Complex.sinh_ne_zero_of_abs_im_lt_pi`).

The modulus of the complex hyperbolic cosine is comparable to `exp |Re z|`, uniformly on
horizontal strips that stay away from its zeros: `‖cosh z‖ ≤ exp |Re z|`
(`Complex.norm_cosh_le_exp_abs_re`), and `(cos y / 2) exp |Re z| ≤ ‖cosh z‖` for `|Im z| ≤ y ≤ π`
(`Complex.cos_div_two_mul_exp_abs_re_le_norm_cosh`).

Adapted from Otis Chodosh's formalization in
`ForTauCeti/Analysis/SpecialFunctions/Hyperbolic/Bounds.lean` in
[ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/6966e539d9352a70e8cdeb9596f6cc098b2a18cb/ForTauCeti/Analysis/SpecialFunctions/Hyperbolic/Bounds.lean
-/

public noncomputable section

open Set
open scoped Nat

namespace Real

/-- `x + x ^ 3 / 6 ≤ sinh x` for `x ≥ 0`: the first two terms of the power series of
`Real.sinh` bound it from below. -/
theorem add_pow_three_div_six_le_sinh {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by positivity) (hasSum_sinh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- The even Taylor polynomials of `cosh` with twice the first omitted term added are upper bounds
for `cosh x`, as long as `x ^ 2 ≤ (2 n + 1) (n + 1)`: from there on the terms of the power series at
least halve. -/
theorem cosh_le_sum_range_add {x : ℝ} {n : ℕ} (h : x ^ 2 ≤ (2 * n + 1) * (n + 1)) :
    cosh x ≤ ∑ k ∈ Finset.range n, x ^ (2 * k) / (2 * k)! + 2 * (x ^ (2 * n) / (2 * n)!) := by
  -- From the index `n` on, each term of the series is at most half the preceding one.
  have hterm (j : ℕ) : x ^ (2 * (j + n)) / (2 * (j + n))! ≤
      x ^ (2 * n) / (2 * n)! * (1 / 2) ^ j := by
    have hstep (k : ℕ) : x ^ (2 * (k + 1 + n)) / (2 * (k + 1 + n))! ≤
        1 / 2 * (x ^ (2 * (k + n)) / (2 * (k + n))!) := by
      have hfac : ((2 * (k + 1 + n))! : ℝ) =
          (2 * (k + n) + 2) * (2 * (k + n) + 1) * (2 * (k + n))! := by
        rw [show 2 * (k + 1 + n) = 2 * (k + n) + 1 + 1 by ring, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      have hratio : x ^ 2 / ((2 * (k + n) + 2) * (2 * (k + n) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n)]
      have hnonneg : 0 ≤ x ^ (2 * (k + n)) / (2 * (k + n))! := by
        have := (even_two_mul (k + n)).pow_nonneg x
        positivity
      calc x ^ (2 * (k + 1 + n)) / (2 * (k + 1 + n))!
          = x ^ 2 / ((2 * (k + n) + 2) * (2 * (k + n) + 1)) *
              (x ^ (2 * (k + n)) / (2 * (k + n))!) := by
            rw [hfac, show 2 * (k + 1 + n) = 2 * (k + n) + 2 by ring, pow_add]
            field_simp
        _ ≤ _ := by gcongr
    simpa [mul_comm] using le_geom (u := fun j ↦ x ^ (2 * (j + n)) / (2 * (j + n))!)
      (c := 1 / 2) (by norm_num) j fun k _ ↦ hstep k
  have hgeom := hasSum_geometric_two.mul_left (x ^ (2 * n) / (2 * n)!)
  have htail := hasSum_le hterm ((hasSum_nat_add_iff' n).2 (hasSum_cosh x)) hgeom
  linarith

/-- At a positive argument `x`, the hyperbolic sine is strictly less than `x * cosh x`. -/
theorem sinh_lt_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * cosh t - sinh t) (t * sinh t) t := by
    convert (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)) using 1
    · rfl
    · dsimp
      ring
  have hmono : StrictMonoOn (fun t ↦ t * cosh t - sinh t) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici, mem_Ioi] at ht
        exact mul_pos ht (sinh_pos_iff.mpr ht)
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  simpa only [zero_mul, sinh_zero, sub_zero, sub_pos] using h

/-- For a positive argument, twice the increment of the exponential is less than the
argument times the sum of its endpoint values. -/
theorem two_mul_exp_sub_one_lt_mul_exp_add_one {d : ℝ} (hd : 0 < d) :
    2 * (exp d - 1) < d * (exp d + 1) := by
  have h := mul_lt_mul_of_pos_right (sinh_lt_mul_cosh_of_pos (half_pos hd)) (exp_pos (d / 2))
  have hpos : exp (d / 2) * exp (d / 2) = exp d := by rw [← exp_add, add_halves]
  have hneg : exp (-(d / 2)) * exp (d / 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [sinh_eq, cosh_eq, mul_assoc] at h
  simp only [div_mul_eq_mul_div, sub_mul, add_mul, hpos, hneg] at h
  linarith only [h]

private theorem linear_sinh_sub_mul_cosh_pos {x : ℝ} (hx : 0 < x) :
    0 < (x ^ 2 + 3) * sinh x - 3 * x * cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (t ^ 2 + 3) * sinh t - 3 * t * cosh t)
      (t * (t * cosh t - sinh t)) t := by
    convert (((((hasDerivAt_id t).pow 2).add_const 3).mul (hasDerivAt_sinh t)).sub
      (((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_cosh t))) using 1
    · rfl
    · dsimp
      ring
  have hmono : StrictMonoOn (fun t ↦ (t ^ 2 + 3) * sinh t - 3 * t * cosh t) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici, mem_Ioi] at ht
        exact mul_pos ht (sub_pos.mpr (sinh_lt_mul_cosh_of_pos ht))
  simpa only [sinh_zero, mul_zero, zero_mul, sub_zero] using
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

/-- At a positive argument, the hyperbolic cotangent is strictly less than the reciprocal
plus one third of that argument. -/
theorem cosh_div_sinh_lt_inv_add_div_three {x : ℝ} (hx : 0 < x) :
    cosh x / sinh x < x⁻¹ + x / 3 := by
  apply (div_lt_iff₀ (sinh_pos_iff.mpr hx)).mpr
  have hpos : 0 < 3 * x := by positivity
  apply (mul_lt_mul_iff_right₀ hpos).mp
  have hfactor : 3 * x * ((x⁻¹ + x / 3) * sinh x) = (x ^ 2 + 3) * sinh x := by
    field_simp [hx.ne']
    ring
  rw [hfactor]
  exact sub_pos.mp (linear_sinh_sub_mul_cosh_pos hx)

/-- The sum of two real exponentials is at most twice the exponential of the mean plus one eighth
of the squared difference: `exp x + exp y ≤ 2 exp ((x + y) / 2 + (x - y)² / 8)`. -/
theorem exp_add_exp_le_two_mul_exp (x y : ℝ) :
    exp x + exp y ≤ 2 * exp ((x + y) / 2 + (x - y) ^ 2 / 8) := by
  have heq : exp x + exp y = 2 * exp ((x + y) / 2) * cosh ((x - y) / 2) := by
    rw [cosh_eq, mul_assoc, mul_div_assoc', mul_add, ← exp_add, ← exp_add]
    ring_nf
  calc exp x + exp y ≤ 2 * exp ((x + y) / 2) * exp (((x - y) / 2) ^ 2 / 2) := by
        rw [heq]
        gcongr
        exact cosh_le_exp_half_sq _
    _ = 2 * exp ((x + y) / 2 + (x - y) ^ 2 / 8) := by
        rw [mul_assoc, ← exp_add]
        ring_nf

/-- If `|b| ≤ |a|`, the hyperbolic tangent changes by at most `tanh (2 |b|)` between `a - b` and
`a + b`. -/
theorem abs_tanh_add_sub_tanh_sub_le {a b : ℝ} (h : |b| ≤ |a|) :
    |tanh (a + b) - tanh (a - b)| ≤ tanh (2 * |b|) := by
  have hcosh : cosh (2 * b) ≤ cosh (2 * a) := by
    rw [cosh_le_cosh, abs_mul, abs_mul]
    gcongr
  have hb := cosh_pos (2 * b)
  have hsum : 0 < cosh (2 * a) + cosh (2 * b) := add_pos (cosh_pos _) hb
  have ht : tanh (2 * |b|) = |sinh (2 * b)| / cosh (2 * b) := by
    rw [show 2 * |b| = |2 * b| by simp [abs_mul], ← abs_tanh,
      tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hb]
  rw [tanh_add_sub_tanh_sub, ht]
  simp only [abs_div, abs_mul, abs_two, abs_of_pos hsum]
  rw [div_le_div_iff₀ hsum hb]
  nlinarith [mul_le_mul_of_nonneg_left hcosh (abs_nonneg (sinh (2 * b)))]

/-- For `x ≥ 0` the hyperbolic tangent of `2 x` is at most `2 tanh x`. -/
theorem tanh_two_mul_le {x : ℝ} (hx : 0 ≤ x) : tanh (2 * x) ≤ 2 * tanh x := by
  have h := tanh_nonneg_iff.2 hx
  rw [two_mul, two_mul, tanh_add]
  exact div_le_self (add_nonneg h h) (le_add_of_nonneg_right (mul_nonneg h h))

end Real

namespace Complex

open scoped Real

/-- The norm of the complex hyperbolic sine is at least `|Real.sinh z.re|`. -/
theorem abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖sinh z‖ := by
  simpa only [mul_I_im, sin_mul_I, norm_mul, norm_I, mul_one] using
    abs_sinh_im_le_norm_sin (z * I)

/-- The complex hyperbolic sine has no zero other than `0` in the strip `|Im z| < π`. -/
theorem sinh_ne_zero_of_abs_im_lt_pi {z : ℂ} (hz : z ≠ 0) (him : |z.im| < π) :
    sinh z ≠ 0 := by
  intro h
  have hr : z.re = 0 := by
    simpa only [h, norm_zero, abs_nonpos_iff, Real.sinh_eq_zero] using abs_sinh_re_le_norm_sinh z
  have hi : z.im ≠ 0 := fun h₀ ↦ hz (Complex.ext hr h₀)
  have hs : Real.sin z.im ≠ 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp him).1 (abs_lt.mp him).2).not.mpr hi
  have he : (z.im : ℂ) * I = z := by simpa only [hr, ofReal_zero, zero_add] using z.re_add_im
  exact (sinh_ofReal_mul_I_ne_zero.mpr hs) (by rwa [he])

/-- The real hyperbolic tangent, viewed in `ℂ`, lies in the open unit disc:
`‖tanh t‖ < 1`. -/
theorem norm_ofReal_tanh_lt_one (t : ℝ) : ‖(Real.tanh t : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one t

/-- For a real denominator `2 < x`, `cosh (π * I / x)` is nonzero. -/
theorem cosh_pi_mul_I_div_ne_zero {x : ℝ} (hx : 2 < x) : cosh (π * I / x) ≠ 0 := by
  rw [mul_div_right_comm, ← ofReal_div, cosh_ofReal_mul_I_ne_zero]
  exact (TauCeti.cos_pi_div_pos hx).ne'

/-- For real `0 < x < l`, `sinh (x * (π * I / l))` is nonzero. -/
theorem sinh_ofReal_mul_pi_mul_I_div_ne_zero {x l : ℝ} (h0 : 0 < x) (hx : x < l) :
    sinh ((x : ℂ) * (π * I / l)) ≠ 0 := by
  have h : (x : ℂ) * (π * I / l) = ↑(x * π / l) * I := by
    rw [ofReal_div, ofReal_mul]
    ring
  rw [h, sinh_ofReal_mul_I_ne_zero]
  exact (TauCeti.sin_mul_pi_div_pos h0 hx).ne'

/-- The modulus of `cosh z` is at least that of its real part, `cos (Im z) cosh (Re z)`. -/
theorem abs_cos_im_mul_cosh_re_le_norm_cosh (z : ℂ) :
    |Real.cos z.im| * Real.cosh z.re ≤ ‖cosh z‖ := by
  have h := abs_sin_re_mul_cosh_im_le_norm_sin (π / 2 - z * I)
  rw [sin_pi_div_two_sub, cos_mul_I] at h
  simpa [div_re, div_im, add_comm, Real.sin_add_pi_div_two] using h

/-- The modulus of `cosh z` is at most `exp |Re z|`. -/
theorem norm_cosh_le_exp_abs_re (z : ℂ) : ‖cosh z‖ ≤ Real.exp |z.re| := by
  simpa [cos_mul_I] using norm_cos_le_exp_abs_im (z * I)

/-- For `|Im z| ≤ y ≤ π`, the modulus of `cosh z` is at least `(cos y / 2) exp |Re z|`. -/
theorem cos_div_two_mul_exp_abs_re_le_norm_cosh {y : ℝ} (hy : y ≤ π) {z : ℂ}
    (hz : |z.im| ≤ y) : Real.cos y / 2 * Real.exp |z.re| ≤ ‖cosh z‖ := by
  refine le_trans ?_ (abs_cos_im_mul_cosh_re_le_norm_cosh z)
  have hcos : Real.cos y ≤ Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hz
  have he := Real.exp_le_two_mul_cosh |z.re|
  rw [Real.cosh_abs] at he
  calc _ = Real.cos y * (Real.exp |z.re| / 2) := by ring
    _ ≤ _ := mul_le_mul (hcos.trans (le_abs_self _)) (by linarith) (by positivity) (abs_nonneg _)

end Complex
