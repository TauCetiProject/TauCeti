/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Hyperbolic tangent identities, regularity and calculus, and bounds on `sinh`

Mathlib's `Analysis/Complex/Trigonometric.lean` defines `Real.sinh`, `Real.cosh` and `Real.tanh`
and proves the two addition formulae `Real.sinh_add` and `Real.cosh_add`, but records none for
`Real.tanh`; `Analysis/SpecialFunctions/Artanh.lean` inverts `Real.tanh` on `(-1, 1)` and proves
that the inverse is strictly monotone, but does not state the monotonicity of `Real.tanh`
itself, nor its continuity, smoothness, derivative or limits at `±∞`. This file supplies these,
together with the identities `√(1 - tanh x ^ 2) = (cosh x)⁻¹` and `√(1 + sinh x ^ 2) = cosh x`, the
square of `Real.sinh (r / 2)`
in terms of the exponentials `exp (± r / 2)`, and the Gaussian bound
`sinh x ≤ x * exp (x ^ 2 / 6)` for `0 ≤ x`, the odd companion of Mathlib's
`Real.cosh_le_exp_half_sq`, with the bound it gives on `(1 - exp (-l)) / l`.

The file also places `cosh⁻² s` in the complex unit disc for real `s ≠ 0` and gives its
derivative. These facts support changes of variable in hypergeometric differential equations.

## Main declarations

* `Real.tanh_add` — `tanh (a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b)`: the hyperbolic
  tangent of a sum is the Möbius sum of the hyperbolic tangents.
* `Real.tanh_strictMono` and `Real.tanh_lt_tanh_iff` — `Real.tanh` is strictly monotone, so it
  compares two real numbers exactly as they compare, and is positive on the positive reals.
* `Real.tanh_pos_iff`, `Real.tanh_nonneg_iff`, `Real.tanh_neg_iff`, `Real.continuous_tanh`
  and `Real.contDiff_tanh` — `Real.tanh` is positive exactly on `(0, ∞)`, nonnegative exactly
  on `[0, ∞)`, negative exactly on `(-∞, 0)`, continuous and smooth.
* `Real.abs_tanh` — `|tanh x| = tanh |x|`.
* `Real.tanh_mul_cosh` — `tanh x * cosh x = sinh x`.
* `Real.sqrt_one_sub_tanh_sq` — `√(1 - tanh x ^ 2) = (cosh x)⁻¹`, the hyperbolic secant.
* `Real.sqrt_one_add_sinh_sq` — `√(1 + sinh x ^ 2) = cosh x`.
* `Real.hasDerivAt_tanh`, `Real.deriv_tanh` and `Real.one_sub_tanh_sq` — the derivative of
  `Real.tanh` is `1 / cosh x ^ 2 = 1 - tanh x ^ 2`.
* `Real.lipschitzWith_tanh` and `Real.abs_tanh_sub_tanh_le`: `Real.tanh` is `1`-Lipschitz,
  because that derivative is at most `1`.
* `Real.tanh_half` — `tanh (x / 2) = (exp x - 1) / (exp x + 1)`.
* `Real.tendsto_tanh_atTop` and `Real.tendsto_tanh_atBot` — `Real.tanh` tends to `±1` at `±∞`.
* `Real.mul_tanh_pow_nonneg` — `x * tanh y ^ n` is nonnegative for odd `n` when `x` and `y`
  have the same sign.
* `Real.hasDerivAt_inv_cosh` — the derivative of `(cosh x)⁻¹` is `-tanh x * (cosh x)⁻¹`.
* `Real.one_add_exp_two_mul`, `Real.one_add_tanh`, `Real.one_sub_tanh`,
  `Real.one_sub_tanh_div_two`, `Real.one_add_tanh_div_two`, `Real.one_add_tanh_le` and
  `Real.one_sub_tanh_le` — `1 + exp (2 * x) = 2 * cosh x * exp x`,
  `1 ± tanh x = exp (± x) / cosh x`, `(1 - tanh x) / 2 = Real.sigmoid (-(2 * x))`,
  `(1 + tanh x) / 2 = Real.sigmoid (2 * x)`, and `Real.tanh` approaches `∓1` at the rate
  `2 * exp (± 2 x)`.
* `Real.one_sub_tanh_sq_le`, `Real.exists_iteratedDeriv_succ_tanh_eq_mul_eval` and
  `Real.exists_abs_iteratedDeriv_succ_tanh_le` — every derivative of positive order of
  `Real.tanh` is `1 - tanh x ^ 2 ≤ 4 * exp (-(2 * |x|))` times a polynomial in `tanh x`, so it is
  at most a constant times `exp (-(2 * |x|))`: `Real.tanh` converges to `±1` in every `C^k` norm.
* `Real.exp_mul_eq_cosh_add_mul_sinh` — `exp (t * s) = cosh t + s * sinh t` for a sign `s = ±1`.
* `Real.exp_le_two_mul_cosh` — `exp x ≤ 2 * cosh x`.
* `Real.tendsto_cosh_atTop` and `Real.tendsto_cosh_atBot` — `Real.cosh` tends to infinity at both
  ends of the line.
* `Real.tendsto_sinh_atTop` — `Real.sinh` tends to infinity at `+∞`.
* `Real.cosh_add_le_exp_abs_mul_cosh` — `cosh (x + y) ≤ exp |y| * cosh x`: a shift by `y` changes
  `Real.cosh` by a factor between `exp (-|y|)` and `exp |y|`.
* `Real.cosh_dist_le_exp_dist_mul_cosh_dist` — in a pseudometric space,
  `cosh (dist x z) ≤ exp (dist x y) * cosh (dist y z)`.
* `Real.strictMonoOn_cosh_div_sq` — for `c ≠ 0`, `t ↦ cosh (t / c) ^ 2` is strictly increasing
  on the nonnegative reals.
* `Real.bijOn_cosh_sub_one_Ioi` — `u ↦ cosh u - 1` maps `(0, ∞)` bijectively onto `(0, ∞)`.
* `Real.abs_lt_arcosh_iff`, `Real.abs_le_arcosh_iff` and `Real.image_cosh_Ioi_abs` — for
  `1 ≤ u`, `|s| < arcosh u ↔ cosh s < u` and `|s| ≤ arcosh u ↔ cosh s ≤ u`, so `Real.cosh` maps
  `(|s|, ∞)` onto `(cosh s, ∞)`.
* `Real.hasDerivAt_log_cosh`, `Real.abs_sub_log_two_le_log_cosh` and `Real.log_cosh_le_abs` —
  `log (cosh x)` has derivative `tanh x` and lies between `|x| - log 2` and `|x|`, so it is a
  smooth version of `|x|`.
* `Real.deriv_log_cosh` and `Real.iteratedDeriv_two_log_cosh` — the derivative of `log (cosh x)`
  is `tanh x` and its second derivative is `1 / cosh² x`.
* `Real.tendsto_cosh_sub_div_cosh_add_atTop` — `cosh (x - a) / cosh (x + a) → exp (-(2 * a))` as
  `x → ∞`.
* `Real.tendsto_cosh_mul_div_cosh_mul_atTop` — `cosh (a * x) / cosh (b * x)` tends to infinity
  as `x → ∞` when `|b| < |a|`.
* `Real.tendsto_two_mul_cosh_div_exp_sub_one_atTop` — `2 cosh x / (exp x - 1) → 1` as `x → ∞`,
  the limiting ratio in the sharpness example for the trapezoidal rule (Trefethen and Weideman,
  *The exponentially convergent trapezoidal rule*, example following Theorem 2.2).
* `Complex.norm_inv_ofReal_cosh_sq_lt_one` and `Complex.hasDerivAt_inv_ofReal_cosh_sq` —
  `cosh⁻² s` lies in the complex unit disc for real `s ≠ 0`, and its derivative is
  `-2 cosh⁻² s tanh s`.
* `Complex.one_add_exp_two_mul`, `Complex.cosh_sub_div_eq_one_sub_tanh_mul_tanh_div_two`,
  `Complex.sinh_add_pi_mul_I_div_two`, `Complex.cosh_add_pi_mul_I_div_two`,
  `Complex.cosh_add_pi_mul_I_div_two_ne_zero`, `Complex.tanh_add_pi_mul_I_div_two`,
  `Complex.cosh_ofReal_ne_zero`, `Complex.sinh_ofReal_ne_zero`,
  `Complex.sinh_intCast_mul_ofReal_ne_zero`, `Complex.cosh_ofReal_mul_I_ne_zero`, and
  `Complex.sinh_ofReal_mul_I_ne_zero` — complex exponential-hyperbolic factorization,
  `cosh (α - θ) / (2 * cosh α * cosh θ) = (1 - tanh α * tanh θ) / 2`, quarter-period shifts by
  `π * I / 2`, and nonvanishing on the real and imaginary axes.
* `Complex.norm_cosh_le` — `‖cosh z‖ ≤ (‖exp z‖ + ‖exp (-z)‖) / 2` for complex `z`.
* `Complex.norm_cosh_mul_le` — `‖cosh z * w‖ ≤ (‖exp z * w‖ + ‖exp (-z) * w‖) / 2` for complex
  `z` and `w`.
* `Complex.norm_sq_sinh_eq` — `‖sinh w‖ ^ 2 = (cosh (2 Re w) - cos (2 Im w)) / 2`.
* `Complex.eventually_sinh_ne_zero` — the zeros of `Complex.sinh` are isolated.
* `Real.four_mul_sinh_half_sq` — `4 * sinh (r / 2) ^ 2 = (exp (r / 2) - exp (-(r / 2))) ^ 2`.
* `Real.one_div_sinh_sq` — `1 / sinh x ^ 2 = 4 * exp (-2 * x) / (1 - exp (-2 * x)) ^ 2`.
* `Real.cosh_eq_one_add_two_mul_sinh_half_sq` — `cosh x = 1 + 2 * sinh (x / 2) ^ 2`, the
  half-argument formula that turns `cosh` into a square under the substitution
  `s = 2 sinh (x / 2)`.
* `Real.cosh_add_one_div_cosh_sub_one` — `(cosh x + 1) / (cosh x - 1) = (tanh² (x / 2))⁻¹`,
  written with `sinh (x / 2) / cosh (x / 2)`.
* `Real.one_add_sq_div_two_le_cosh` — `1 + x ^ 2 / 2 ≤ cosh x`, the lower companion of
  Mathlib's `Real.cosh_le_exp_half_sq`, which bounds Laplace-type integrals of `exp (-c cosh x)`
  by Gaussian ones.
* `Real.pow_two_mul_div_factorial_le_cosh` — `x ^ (2 * m) / (2 * m)! ≤ cosh x`: `Real.cosh` is at
  least each term of its power series.
* `Real.sq_div_one_add_sq_le_tanh_sq` — the lower bound `x² / (1 + x²) ≤ tanh² x`.
* `Real.one_le_sinh_div_self` — `1 ≤ sinh u / u` for `u ≠ 0`.
* `Real.one_lt_cosh_div_sinh` — `1 < cosh x / sinh x`, the hyperbolic cotangent, for `x > 0`.
* `Real.sinh_le_mul_exp_sq_div_six` — `sinh x ≤ x * exp (x ^ 2 / 6)` for `0 ≤ x`. It bounds the
  exponential moment `∫₀¹ exp (-λ x) dx = 2 exp (-λ / 2) sinh (λ / 2) / λ` of the uniform
  distribution on `[0, 1]`, which is what makes the volume of a simplex cut from a cube
  exponentially small below its centre.
* `Real.one_sub_exp_neg_div_le_exp` — `(1 - exp (-l)) / l ≤ exp (-(l / 2) + l ^ 2 / 24)`: the
  resulting bound on that exponential moment, for every real `l`.
* `Complex.hasDerivAt_tanh`, `Complex.differentiableAt_tanh`, `Complex.deriv_tanh` — the
  derivative of `Complex.tanh` is `1 / cosh z ^ 2` where `cosh z ≠ 0`, `Complex.tanh` is
  differentiable exactly there, and `deriv tanh z = 1 / cosh z ^ 2` holds at every `z`.
* `Complex.isEquivalent_tanh` — `tanh z ∼ z` as `z → 0` in `ℂ` (DLMF 2.1.4). It follows
  the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`.

The formula `Real.tanh_add` is the quotient of the other two, both sides carrying the factor
`cosh a * cosh b`, which is nonzero because `Real.cosh` is positive.

Where it is used: `TauCeti/Analysis/SpecialFunctions/Artanh.lean` inverts it into the additive
law of `Real.artanh`, which carries the Möbius addition of `(-1, 1)` to the addition of `ℝ`;
that law is in turn what makes the hyperbolic distance of the complex unit disc a metric.
The complex identity `Complex.cosh_sub_div_eq_one_sub_tanh_mul_tanh_div_two` rewrites the
projection parameter at which the two stabilization constants of the Ocneanu trace agree, in
`TauCeti/Algebra/TypeAHeckeAlgebra/Hyperbolic/Basic.lean`.
-/

public section

namespace Real

/-- **Addition formula for the hyperbolic tangent.** `Real.tanh (a + b)` is the Möbius sum
`(tanh a + tanh b) / (1 + tanh a * tanh b)`.

The pinned Mathlib has `Real.sinh_add` and `Real.cosh_add` but no addition formula for
`Real.tanh`. This one is their quotient, both sides of which carry the same factor: by those two
formulae `tanh a + tanh b = sinh (a + b) / (cosh a * cosh b)` and
`1 + tanh a * tanh b = cosh (a + b) / (cosh a * cosh b)`, and the right-hand denominator is
positive, so dividing cancels `cosh a * cosh b` and leaves `tanh (a + b)`. -/
theorem tanh_add (a b : ℝ) :
    tanh (a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b) := by
  have ha := (cosh_pos a).ne'
  have hb := (cosh_pos b).ne'
  -- `cosh (a + b)`, expanded by `Real.cosh_add`, is the denominator left after clearing.
  have : cosh a * cosh b + sinh a * sinh b ≠ 0 := cosh_add a b ▸ (cosh_pos _).ne'
  simp only [tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

/-- The increment of the hyperbolic tangent over the interval from `a - b` to `a + b` is
`2 sinh (2 b) / (cosh (2 a) + cosh (2 b))`. -/
theorem tanh_add_sub_tanh_sub (a b : ℝ) :
    tanh (a + b) - tanh (a - b) = 2 * sinh (2 * b) / (cosh (2 * a) + cosh (2 * b)) := by
  have hs : sinh (a + b) * cosh (a - b) - cosh (a + b) * sinh (a - b) = sinh (2 * b) := by
    rw [← sinh_sub]
    congr 1
    ring
  have hc : cosh (2 * a) + cosh (2 * b) = 2 * (cosh (a + b) * cosh (a - b)) := by
    rw [show 2 * a = a + b + (a - b) by ring, show 2 * b = a + b - (a - b) by ring, cosh_add,
      cosh_sub (a + b)]
    ring
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ (cosh_pos _).ne'
    (cosh_pos _).ne', hs, hc, mul_div_mul_left _ _ two_ne_zero]

/-- **The hyperbolic tangent is strictly monotone.** It is inverted on its range `(-1, 1)` by
the strictly monotone `Real.artanh`, so it cannot reverse a strict inequality. -/
theorem tanh_strictMono : StrictMono tanh := fun a b hab ↦
  (artanh_lt_artanh_iff ⟨neg_one_lt_tanh a, tanh_lt_one a⟩ ⟨neg_one_lt_tanh b, tanh_lt_one b⟩).mp
    (by rwa [artanh_tanh, artanh_tanh])

/-- The hyperbolic tangent compares two real numbers exactly as they compare. -/
@[simp]
theorem tanh_lt_tanh_iff {a b : ℝ} : tanh a < tanh b ↔ a < b :=
  tanh_strictMono.lt_iff_lt

/-- The hyperbolic tangent is nonnegative exactly on the nonnegative reals. -/
@[simp]
theorem tanh_nonneg_iff {x : ℝ} : 0 ≤ tanh x ↔ 0 ≤ x := by
  simpa only [tanh_zero] using tanh_strictMono.le_iff_le (a := 0) (b := x)

/-- The hyperbolic tangent is negative exactly on the negative reals. -/
@[simp]
theorem tanh_neg_iff {x : ℝ} : tanh x < 0 ↔ x < 0 := by
  simpa only [tanh_zero] using @tanh_lt_tanh_iff x 0

/-- The hyperbolic tangent is positive exactly on the positive reals. -/
@[simp]
theorem tanh_pos_iff {x : ℝ} : 0 < tanh x ↔ 0 < x := by
  simpa only [tanh_zero] using tanh_strictMono.lt_iff_lt (a := 0) (b := x)

/-- The absolute value of the hyperbolic tangent is the hyperbolic tangent of the absolute value,
as for `Real.abs_sinh`. -/
theorem abs_tanh (x : ℝ) : |tanh x| = tanh |x| := by
  rw [tanh_eq_sinh_div_cosh, abs_div, abs_sinh, abs_of_pos (cosh_pos x), ← cosh_abs,
    ← tanh_eq_sinh_div_cosh]

/-- The hyperbolic tangent is smooth: it is the quotient of `sinh` by the positive function
`cosh`. -/
@[fun_prop]
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  simp_rw [funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh fun x ↦ (cosh_pos x).ne'

/-- The hyperbolic tangent is continuous, being smooth (`Real.contDiff_tanh`). -/
@[continuity, fun_prop]
theorem continuous_tanh : Continuous tanh :=
  (contDiff_tanh (n := 0)).continuous

/-- `tanh x * cosh x = sinh x`; here `cosh x` never vanishes. -/
theorem tanh_mul_cosh (x : ℝ) : tanh x * cosh x = sinh x := by
  rw [tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (cosh_pos x).ne']

/-- `1 - tanh x ^ 2 = 1 / cosh x ^ 2`: the derivative of `Real.tanh` written through `Real.tanh`.
-/
theorem one_sub_tanh_sq (x : ℝ) : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  have h := cosh_sq_sub_sinh_sq x
  have hc := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linarith

/-- The positive square root of `1 - tanh x ^ 2` is the hyperbolic secant. -/
@[simp]
theorem sqrt_one_sub_tanh_sq (x : ℝ) :
    √(1 - tanh x ^ 2) = (cosh x)⁻¹ := by
  rw [one_sub_tanh_sq, one_div, sqrt_inv, sqrt_sq (cosh_pos x).le]

/-- The derivative of the hyperbolic tangent is `1 / cosh x ^ 2`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h : HasDerivAt (fun y ↦ sinh y / cosh y) _ x :=
    (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← funext tanh_eq_sinh_div_cosh] at h
  convert h using 1
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

/-- The derivative of the hyperbolic tangent is `1 / cosh x ^ 2`. -/
@[simp]
theorem deriv_tanh (x : ℝ) : deriv tanh x = 1 / cosh x ^ 2 :=
  (hasDerivAt_tanh x).deriv

/-- The hyperbolic tangent is `1`-Lipschitz: its derivative `1 / cosh x ^ 2` is at most `1`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, deriv_tanh, Real.norm_eq_abs, NNReal.coe_one,
    abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (one_le_pow₀ (one_le_cosh x)) (by positivity)

/-- The hyperbolic tangent is `1`-Lipschitz, in the form `|tanh a - tanh b| ≤ |a - b|`. -/
theorem abs_tanh_sub_tanh_le (a b : ℝ) : |tanh a - tanh b| ≤ |a - b| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul a b

/-- The derivative of `(cosh x)⁻¹` is `-tanh x * (cosh x)⁻¹`, so `(cosh x)⁻¹` solves
`v' = -tanh(x) v`. -/
theorem hasDerivAt_inv_cosh (x : ℝ) :
    HasDerivAt (fun y ↦ (cosh y)⁻¹) (-tanh x * (cosh x)⁻¹) x := by
  have hc := (cosh_pos x).ne'
  convert (hasDerivAt_cosh x).inv hc using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp

/-- The hyperbolic tangent of half a number in terms of the exponential:
`tanh (x / 2) = (exp x - 1) / (exp x + 1)`. -/
theorem tanh_half (x : ℝ) : tanh (x / 2) = (exp x - 1) / (exp x + 1) := by
  have h : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, add_halves]
  have := exp_pos (x / 2)
  rw [tanh_eq, exp_neg, h]
  field_simp

/-- The hyperbolic tangent tends to `1` at `+∞`. -/
theorem tendsto_tanh_atTop : Filter.Tendsto tanh Filter.atTop (nhds 1) := by
  -- Divide numerator and denominator of `tanh x = (exp x - exp (-x)) / (exp x + exp (-x))` by
  -- `exp x`; then `exp (-x) ^ 2` tends to zero.
  have h (x : ℝ) : tanh x = (1 - exp (-x) ^ 2) / (1 + exp (-x) ^ 2) := by
    have hx := (exp_pos x).ne'
    rw [tanh_eq, exp_neg]
    field_simp
  have hsq := tendsto_exp_neg_atTop_nhds_zero.pow 2
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hsq) (by norm_num)
  rw [funext h]
  convert hlim using 2
  norm_num

/-- The hyperbolic tangent tends to `-1` at `-∞`. -/
theorem tendsto_tanh_atBot : Filter.Tendsto tanh Filter.atBot (nhds (-1)) := by
  simpa [Function.comp_def, tanh_neg] using
    (tendsto_tanh_atTop.comp Filter.tendsto_neg_atBot_atTop).neg

/-- An odd power of `tanh y` has the sign of `y`, so its product with any `x` of the same sign as
`y` is nonnegative. -/
theorem mul_tanh_pow_nonneg {x y : ℝ} (h : 0 ≤ x * y) {n : ℕ} (hn : Odd n) :
    0 ≤ x * tanh y ^ n := by
  rcases mul_nonneg_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact mul_nonneg hx (pow_nonneg (tanh_nonneg_iff.2 hy) n)
  · refine mul_nonneg_of_nonpos_of_nonpos hx (hn.pow_nonpos ?_)
    exact not_lt.1 fun h' ↦ hy.not_gt (tanh_pos_iff.1 h')

/-- `1 + tanh x = exp x / cosh x`, since `cosh x + sinh x = exp x`. -/
theorem one_add_tanh (x : ℝ) : 1 + tanh x = exp x / cosh x := by
  have := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]
  field_simp

/-- `1 - tanh x = exp (-x) / cosh x`, since `cosh x - sinh x = exp (-x)`. -/
theorem one_sub_tanh (x : ℝ) : 1 - tanh x = exp (-x) / cosh x := by
  have := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]
  field_simp

/-- The hyperbolic tangent approaches `-1` exponentially fast:
`1 + tanh x ≤ 2 * exp (2 * x)`. -/
theorem one_add_tanh_le (x : ℝ) : 1 + tanh x ≤ 2 * exp (2 * x) := by
  rw [one_add_tanh, div_le_iff₀ (cosh_pos x), cosh_eq]
  have h : exp (2 * x) * exp (-x) = exp x := by rw [← exp_add]; ring_nf
  nlinarith [mul_pos (exp_pos (2 * x)) (exp_pos x)]

/-- The hyperbolic tangent approaches `1` exponentially fast:
`1 - tanh x ≤ 2 * exp (-(2 * x))`. -/
theorem one_sub_tanh_le (x : ℝ) : 1 - tanh x ≤ 2 * exp (-(2 * x)) := by
  simpa [tanh_neg, sub_eq_add_neg] using one_add_tanh_le (-x)

/-- `1 - tanh x ^ 2 ≤ 4 * exp (-(2 * |x|))`: the derivative `1 - tanh x ^ 2 = 1 / cosh x ^ 2` of
the hyperbolic tangent decays exponentially at both ends of the line. -/
theorem one_sub_tanh_sq_le (x : ℝ) : 1 - tanh x ^ 2 ≤ 4 * exp (-(2 * |x|)) := by
  have ha := neg_one_lt_tanh x
  have hb := tanh_lt_one x
  have e : 1 - tanh x ^ 2 = (1 + tanh x) * (1 - tanh x) := by ring
  rw [e]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    calc (1 + tanh x) * (1 - tanh x) ≤ 2 * (2 * exp (-(2 * x))) :=
          mul_le_mul (by linarith) (one_sub_tanh_le x) (by linarith) zero_le_two
      _ = 4 * exp (-(2 * x)) := by ring
  · rw [abs_of_nonpos hx, mul_neg, neg_neg]
    calc (1 + tanh x) * (1 - tanh x) ≤ 2 * exp (2 * x) * 2 :=
          mul_le_mul (one_add_tanh_le x) (by linarith) (by linarith) (by positivity)
      _ = 4 * exp (2 * x) := by ring

open _root_.Polynomial in
/-- Every derivative of positive order of the hyperbolic tangent is `1 - tanh x ^ 2` times a
polynomial in `tanh x`, since `tanh' = 1 - tanh ^ 2`. -/
theorem exists_iteratedDeriv_succ_tanh_eq_mul_eval (n : ℕ) :
    ∃ p : ℝ[X], ∀ x, iteratedDeriv (n + 1) tanh x = (1 - tanh x ^ 2) * p.eval (tanh x) := by
  have ht (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
    simpa [one_sub_tanh_sq] using hasDerivAt_tanh x
  induction n with
  | zero => exact ⟨1, fun x ↦ by simp [(ht x).deriv]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨-2 * X * p + (1 - X ^ 2) * derivative p, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hp]
    have h : HasDerivAt (fun y ↦ (1 - tanh y ^ 2) * p.eval (tanh y)) _ x :=
      (((ht x).pow 2).const_sub 1).fun_mul ((p.hasDerivAt (tanh x)).comp x (ht x))
    rw [h.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_add, eval_mul, eval_neg,
      eval_ofNat, eval_X, eval_sub, eval_one, eval_pow, Pi.pow_apply]
    ring

/-- **The derivatives of the hyperbolic tangent decay exponentially.** For every `n` there is a
constant `C` with `|tanh⁽ⁿ⁺¹⁾ x| ≤ C exp (-2 |x|)` for all `x`: every derivative of positive
order is `1 - tanh x ^ 2` (`Real.one_sub_tanh_sq_le`) times a polynomial in `tanh x`, which is
bounded since `tanh x ∈ [-1, 1]`. So `tanh` converges to `±1` at `±∞` in every `C^k` norm, at the
rate `exp (-2 |x|)`. -/
theorem exists_abs_iteratedDeriv_succ_tanh_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |iteratedDeriv (n + 1) tanh x| ≤ C * exp (-(2 * |x|)) := by
  obtain ⟨p, hp⟩ := exists_iteratedDeriv_succ_tanh_eq_mul_eval n
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.differentiable.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hb (x : ℝ) : |p.eval (tanh x)| ≤ C := by
    simpa [Real.norm_eq_abs] using hC (tanh x) ⟨(neg_one_lt_tanh x).le, (tanh_lt_one x).le⟩
  refine ⟨4 * C, by linarith [(abs_nonneg _).trans (hb 0)], fun x ↦ ?_⟩
  have hs : 0 ≤ 1 - tanh x ^ 2 := (sub_pos.2 (tanh_sq_lt_one x)).le
  rw [hp, abs_mul, abs_of_nonneg hs]
  calc (1 - tanh x ^ 2) * |p.eval (tanh x)| ≤ 4 * exp (-(2 * |x|)) * C :=
        mul_le_mul (one_sub_tanh_sq_le x) (hb x) (abs_nonneg _) (by positivity)
    _ = 4 * C * exp (-(2 * |x|)) := by ring

/-- `√(1 + sinh x ^ 2) = cosh x`. -/
@[simp]
theorem sqrt_one_add_sinh_sq (x : ℝ) : √(1 + sinh x ^ 2) = cosh x := by
  rw [← cosh_sq', sqrt_sq (cosh_pos x).le]

/-- The square of `sinh (r / 2)` in terms of `exp (± r / 2)`:
`4 * sinh (r / 2) ^ 2 = (exp (r / 2) - exp (-(r / 2))) ^ 2`. -/
theorem four_mul_sinh_half_sq (r : ℝ) :
    4 * sinh (r / 2) ^ 2 = (exp (r / 2) - exp (-(r / 2))) ^ 2 := by
  rw [sinh_eq]
  ring

/-- The reciprocal of `sinh² x` in terms of `exp (-2 * x)`:
`1 / sinh x ^ 2 = 4 * exp (-2 * x) / (1 - exp (-2 * x)) ^ 2`. Both sides are `0` at `x = 0`. -/
theorem one_div_sinh_sq (x : ℝ) :
    1 / sinh x ^ 2 = 4 * exp (-2 * x) / (1 - exp (-2 * x)) ^ 2 := by
  have h : sinh x ^ 2 = exp (2 * x) * (1 - exp (-2 * x)) ^ 2 / 4 := by
    have h2 : exp (-2 * x) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
    have h1 : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
    have h3 : exp x * (1 - exp (-x) * exp (-x)) = exp x - exp (-x) := by
      have h4 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
      linear_combination -exp (-x) * h4
    rw [sinh_eq, h1, h2, ← h3]
    ring
  rw [h, neg_mul, exp_neg]
  field_simp

/-- The half-argument formula `cosh x = 1 + 2 * sinh (x / 2) ^ 2`. -/
theorem cosh_eq_one_add_two_mul_sinh_half_sq (x : ℝ) : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
  have h := cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, cosh_sq] at h
  linarith

/-- The half-argument form of `(cosh x + 1) / (cosh x - 1)`: it is the reciprocal of
`tanh² (x / 2) = (sinh (x / 2) / cosh (x / 2)) ^ 2`, since `cosh x + 1 = 2 cosh² (x / 2)` and
`cosh x - 1 = 2 sinh² (x / 2)`. -/
theorem cosh_add_one_div_cosh_sub_one (x : ℝ) :
    (cosh x + 1) / (cosh x - 1) = ((sinh (x / 2) / cosh (x / 2)) ^ 2)⁻¹ := by
  rw [div_pow, inv_div, cosh_eq_one_add_two_mul_sinh_half_sq,
    show 1 + 2 * sinh (x / 2) ^ 2 + 1 = 2 * cosh (x / 2) ^ 2 by rw [cosh_sq]; ring,
    show 1 + 2 * sinh (x / 2) ^ 2 - 1 = 2 * sinh (x / 2) ^ 2 by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- `1 + x ^ 2 / 2 ≤ cosh x`: the first two terms of the power series of `Real.cosh` bound it
from below. -/
theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  -- `cosh x = 1 + 2 sinh (x / 2) ^ 2` and `|x / 2| ≤ |sinh (x / 2)|`
  have h : |x / 2| ≤ |sinh (x / 2)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hsq
  rw [cosh_eq_one_add_two_mul_sinh_half_sq]
  nlinarith

open scoped Nat in
/-- The hyperbolic cosine is at least each term of its power series:
`x ^ (2 * m) / (2 * m)! ≤ cosh x`. -/
theorem pow_two_mul_div_factorial_le_cosh (x : ℝ) (m : ℕ) : x ^ (2 * m) / (2 * m)! ≤ cosh x :=
  le_hasSum x.hasSum_cosh m fun n _ ↦ div_nonneg ((even_two_mul n).pow_nonneg x) (by positivity)

/-- The lower bound `x² / (1 + x²) ≤ tanh² x`. -/
theorem sq_div_one_add_sq_le_tanh_sq (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ tanh x ^ 2 := by
  -- `t / (1 + t)` is increasing, and `x² ≤ sinh² x`.
  have h : x ^ 2 ≤ sinh x ^ 2 := by
    rw [← sq_abs x, ← sq_abs (sinh x), abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg x) (self_le_sinh_iff.2 (abs_nonneg x)) 2
  rw [tanh_eq_sinh_div_cosh, div_pow, cosh_sq', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `sinh u / u ≥ 1` for `u ≠ 0`. -/
theorem one_le_sinh_div_self {u : ℝ} (hu : u ≠ 0) : 1 ≤ sinh u / u := by
  rcases hu.lt_or_gt with h | h
  · rw [le_div_iff_of_neg h, one_mul]
    exact sinh_le_self_iff.2 h.le
  · rw [le_div_iff₀ h, one_mul]
    exact self_le_sinh_iff.2 h.le

/-- `coth x = cosh x / sinh x > 1` for `x > 0`, since `sinh x < cosh x`. -/
theorem one_lt_cosh_div_sinh {x : ℝ} (hx : 0 < x) : 1 < cosh x / sinh x :=
  (one_lt_div (sinh_pos_iff.2 hx)).2 (sinh_lt_cosh x)

/-- `sinh x ≤ x * exp (x ^ 2 / 6)` for `0 ≤ x`, the odd companion of `Real.cosh_le_exp_half_sq`.
The constant `6` is sharp: the cubic terms of the two power series agree. -/
theorem sinh_le_mul_exp_sq_div_six {x : ℝ} (hx : 0 ≤ x) :
    sinh x ≤ x * exp (x ^ 2 / 6) := by
  -- Compare the power series `∑ x ^ (2 k + 1) / (2 k + 1)!` and
  -- `∑ x ^ (2 k + 1) / (6 ^ k * k !)` termwise, using
  -- `Nat.six_pow_mul_factorial_le_factorial_two_mul_add_one`.
  rw [sinh_eq_tsum, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun k ↦ ?_)
    ((NormedSpace.expSeries_summable' (x ^ 2 / 6)).mul_left x)
  have h : x * ((k.factorial : ℝ)⁻¹ • (x ^ 2 / 6) ^ k) =
      x ^ (2 * k + 1) / ((6 ^ k * k.factorial : ℕ) : ℝ) := by
    push_cast
    rw [smul_eq_mul, div_pow, ← pow_mul, pow_succ]
    field_simp
  rw [h]
  gcongr
  exact Nat.six_pow_mul_factorial_le_factorial_two_mul_add_one k

/-- `(1 - exp (-l)) / l ≤ exp (-(l / 2) + l ^ 2 / 24)` for every real `l`. For `l ≠ 0` the
left side is the exponential moment `∫₀¹ exp (-l x) dx`; at `l = 0` it is `0`. -/
theorem one_sub_exp_neg_div_le_exp (l : ℝ) :
    (1 - exp (-l)) / l ≤ exp (-(l / 2) + l ^ 2 / 24) := by
  -- Write the left side as `exp (-(l / 2)) * (2 * sinh (l / 2) / l)`. The factor
  -- `2 * sinh (l / 2) / l` is even in `l`, so `Real.sinh_le_mul_exp_sq_div_six` at `|l| / 2`
  -- bounds it by `exp (l ^ 2 / 24)`.
  have h1 : 1 - exp (-l) = exp (-(l / 2)) * (2 * sinh (l / 2)) := by
    have ha : exp (-(l / 2)) * exp (l / 2) = 1 := by rw [← exp_add]; simp
    have hb : exp (-l) = exp (-(l / 2)) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
    rw [sinh_eq]
    linear_combination -ha - hb
  have hsq : (l / 2) ^ 2 / 6 = l ^ 2 / 24 := by ring
  rw [h1, exp_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · have h := sinh_le_mul_exp_sq_div_six (by linarith : 0 ≤ -(l / 2))
    rw [sinh_neg, neg_sq, hsq] at h
    rw [div_le_iff_of_neg hl]
    linarith
  · simp
  · have h := sinh_le_mul_exp_sq_div_six (half_pos hl).le
    rw [hsq] at h
    rw [div_le_iff₀ hl]
    linarith

/-- For a sign `s = ±1`, `exp (t * s) = cosh t + s * sinh t`. For `|s| ≤ 1` the left side is at
most the right side, by Mathlib's `Real.exp_mul_le_cosh_add_mul_sinh`. -/
theorem exp_mul_eq_cosh_add_mul_sinh {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    exp (t * s) = cosh t + s * sinh t := by
  rcases hs with rfl | rfl
  · simp
  · simp [← sub_eq_add_neg]

/-- `exp x ≤ 2 * cosh x`: the hyperbolic cosine is at least half the exponential. -/
theorem exp_le_two_mul_cosh (x : ℝ) : exp x ≤ 2 * cosh x := by
  linarith [cosh_add_sinh x, sinh_lt_cosh x]

/-- The hyperbolic cosine tends to infinity at `+∞`: it is at least `exp x / 2`. -/
theorem tendsto_cosh_atTop : Filter.Tendsto cosh Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
  rw [cosh_eq]
  linarith [exp_pos (-x)]

/-- The hyperbolic cosine tends to infinity at `-∞`, since it is even. -/
theorem tendsto_cosh_atBot : Filter.Tendsto cosh Filter.atBot Filter.atTop := by
  simpa [Function.comp_def] using tendsto_cosh_atTop.comp Filter.tendsto_neg_atBot_atTop

/-- The hyperbolic sine tends to infinity at `+∞`: it is at least `x` for `x ≥ 0`. -/
theorem tendsto_sinh_atTop : Filter.Tendsto sinh Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' _
    ((Filter.eventually_ge_atTop 0).mono fun _ hx ↦ self_le_sinh_iff.2 hx) Filter.tendsto_id

/-- A shift by `y` multiplies the hyperbolic cosine by at most `exp |y|`:
`cosh (x + y) ≤ exp |y| * cosh x`. -/
theorem cosh_add_le_exp_abs_mul_cosh (x y : ℝ) : cosh (x + y) ≤ exp |y| * cosh x := by
  have h₁ : exp (x + y) ≤ exp |y| * exp x := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [le_abs_self y])
  have h₂ : exp (-(x + y)) ≤ exp |y| * exp (-x) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [neg_abs_le y])
  rw [cosh_eq, cosh_eq]
  linarith

/-- In a pseudometric space, moving one of two points from `y` to `x` multiplies the hyperbolic
cosine of their distance by at most `exp (dist x y)`. -/
theorem cosh_dist_le_exp_dist_mul_cosh_dist {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    cosh (dist x z) ≤ exp (dist x y) * cosh (dist y z) := by
  calc cosh (dist x z) ≤ cosh (dist y z + dist x y) := by
        rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity), add_comm]
        exact dist_triangle x y z
    _ ≤ exp (dist x y) * cosh (dist y z) := by
        simpa only [abs_of_nonneg dist_nonneg] using
          cosh_add_le_exp_abs_mul_cosh (dist y z) (dist x y)

/-- For any nonzero divisor `c`, the squared hyperbolic cosine of `t / c` is strictly increasing
in `t` on the nonnegative reals. -/
theorem strictMonoOn_cosh_div_sq {c : ℝ} (hc : c ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ cosh (t / c) ^ 2) (Set.Ici 0) := by
  intro s hs t ht hst
  refine (sq_lt_sq₀ (cosh_pos _).le (cosh_pos _).le).mpr (cosh_lt_cosh.mpr ?_)
  simpa only [abs_div, abs_of_nonneg (Set.mem_Ici.mp hs), abs_of_nonneg (Set.mem_Ici.mp ht)]
    using (div_lt_div_iff_of_pos_right (abs_pos.mpr hc)).mpr hst

/-- The shifted hyperbolic cosine `u ↦ cosh u - 1` maps `(0, ∞)` bijectively onto `(0, ∞)`. -/
theorem bijOn_cosh_sub_one_Ioi :
    Set.BijOn (fun u : ℝ ↦ cosh u - 1) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun u hu ↦ sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt hu)),
    sub_left_injective.comp_injOn coshOpenPartialHomeomorph.injOn, fun τ hτ ↦ ?_⟩
  have hτ' : 1 < τ + 1 := by linarith [Set.mem_Ioi.mp hτ]
  refine ⟨arcosh (τ + 1), arcosh_pos hτ', ?_⟩
  dsimp only
  rw [cosh_arcosh hτ'.le, add_sub_cancel_right]

/-- For `1 ≤ u`, `|s| < arcosh u` exactly when `cosh s < u`. -/
theorem abs_lt_arcosh_iff {s u : ℝ} (hu : 1 ≤ u) : |s| < arcosh u ↔ cosh s < u := by
  conv_rhs => rw [← cosh_arcosh hu, cosh_lt_cosh, abs_of_nonneg (arcosh_nonneg hu)]

/-- For `1 ≤ u`, `|s| ≤ arcosh u` exactly when `cosh s ≤ u`. -/
theorem abs_le_arcosh_iff {s u : ℝ} (hu : 1 ≤ u) : |s| ≤ arcosh u ↔ cosh s ≤ u := by
  conv_rhs => rw [← cosh_arcosh hu, cosh_le_cosh, abs_of_nonneg (arcosh_nonneg hu)]

/-- The hyperbolic cosine maps `(|s|, ∞)` onto `(cosh s, ∞)`. -/
theorem image_cosh_Ioi_abs (s : ℝ) : cosh '' Set.Ioi |s| = Set.Ioi (cosh s) := by
  rw [← cosh_abs s]
  exact continuous_cosh.continuousOn.image_Ioi_of_strictMonoOn
    (cosh_strictMonoOn.mono (Set.Ici_subset_Ici.2 (abs_nonneg s))) tendsto_cosh_atTop

/-- The derivative of `log (cosh x)` is `tanh x`. -/
theorem hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun x ↦ log (cosh x)) (tanh x) x :=
  ((hasDerivAt_cosh x).log (cosh_pos x).ne').congr_deriv (tanh_eq_sinh_div_cosh x).symm

/-- The derivative of `log (cosh x)` is `tanh x`. -/
@[simp]
theorem deriv_log_cosh : deriv (fun x => log (cosh x)) = tanh :=
  funext fun x => (hasDerivAt_log_cosh x).deriv

/-- The second derivative of `log (cosh x)` is `1 / cosh² x`. -/
theorem iteratedDeriv_two_log_cosh :
    iteratedDeriv 2 (fun x => log (cosh x)) = fun x => 1 / cosh x ^ 2 := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_log_cosh, deriv_tanh]

/-- `log (cosh x)` is at least `|x| - log 2`, because `cosh x ≥ exp |x| / 2`. -/
theorem abs_sub_log_two_le_log_cosh (x : ℝ) :
    |x| - log 2 ≤ log (cosh x) := by
  have hcosh : exp |x| / 2 ≤ cosh x := by
    rw [cosh_eq]
    linarith [exp_abs_le x]
  have := log_le_log (by positivity) hcosh
  rwa [log_div (exp_pos _).ne' two_ne_zero, log_exp] at this

/-- `log (cosh x)` is at most `|x|`, because `cosh x ≤ exp |x|`. -/
theorem log_cosh_le_abs (x : ℝ) : log (cosh x) ≤ |x| := by
  rw [log_le_iff_le_exp (cosh_pos x), cosh_eq]
  linarith [exp_le_exp.2 (le_abs_self x), exp_le_exp.2 (neg_le_abs x)]

/-- The ratio `cosh (x - a) / cosh (x + a)` tends to `exp (-(2 * a))` as `x → ∞`. -/
theorem tendsto_cosh_sub_div_cosh_add_atTop (a : ℝ) :
    Filter.Tendsto (fun x ↦ cosh (x - a) / cosh (x + a)) Filter.atTop
      (nhds (exp (-(2 * a)))) := by
  -- In terms of `t = exp (-x)`, the ratio is `(exp (-a) + exp a t²) / (exp a + exp (-a) t²)`.
  set g : ℝ → ℝ := fun t ↦
    (exp (-a) + exp a * t ^ 2) / (exp a + exp (-a) * t ^ 2)
  have hg : ContinuousAt g 0 :=
    ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt).div
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt)
      (by simp [(exp_pos a).ne'])
  have hg0 : g 0 = exp (-(2 * a)) := by
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [← exp_sub]
    ring_nf
  have heq : (fun x ↦ cosh (x - a) / cosh (x + a)) = g ∘ fun x ↦ exp (-x) := by
    funext x
    have := exp_pos x
    have := exp_pos a
    simp only [g, Function.comp_apply, cosh_eq, exp_neg, exp_sub, exp_add]
    field_simp
  rw [heq, ← hg0]
  exact hg.tendsto.comp tendsto_exp_neg_atTop_nhds_zero

open Filter in
/-- The quotient of hyperbolic cosines tends to infinity for a larger numerator scale in
absolute value. -/
theorem tendsto_cosh_mul_div_cosh_mul_atTop {a b : ℝ} (h : |b| < |a|) :
    Tendsto (fun x ↦ cosh (a * x) / cosh (b * x)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have habs (t : ℝ) : cosh (t * x) = cosh (|t| * x) := by
    rw [← cosh_abs, abs_mul, abs_of_nonneg hx]
  rw [habs a, habs b, le_div_iff₀ (cosh_pos _)]
  conv_rhs => rw [← sub_add_cancel |a| |b|, add_mul, cosh_add]
  exact le_add_of_nonneg_right (mul_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr h.le) hx))
    (sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg _) hx)))

open Filter Topology in
/-- The ratio `2 cosh a / (exp a - 1)` tends to one as `a` tends to infinity. -/
theorem tendsto_two_mul_cosh_div_exp_sub_one_atTop :
    Tendsto (fun a ↦ 2 * Real.cosh a / (Real.exp a - 1)) atTop (𝓝 1) := by
  have hden : Tendsto (fun a ↦ Real.exp a - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) tendsto_exp_atTop
  have h := ((tendsto_exp_neg_atTop_nhds_zero.add_const 1).div_atTop hden).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [one_add_div (sub_pos.mpr (one_lt_exp_iff.mpr ha)).ne', cosh_eq]
  ring

end Real

namespace Complex

open scoped Real Topology

/-- For a nonzero real `s`, the complex number `cosh⁻² s` lies in the open unit disc. -/
theorem norm_inv_ofReal_cosh_sq_lt_one {s : ℝ} (hs : s ≠ 0) :
    ‖((Real.cosh s : ℂ) ^ 2)⁻¹‖ < 1 := by
  rw [← ofReal_pow, ← ofReal_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos s) 2))]
  refine inv_lt_one_of_one_lt₀ ?_
  rw [Real.cosh_sq]
  linarith [sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hs)]

/-- The derivative of `s ↦ cosh⁻² s`, viewed as a complex-valued function on the real axis. -/
theorem hasDerivAt_inv_ofReal_cosh_sq (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cosh s : ℂ) ^ 2)⁻¹)
      (-2 * ((Real.cosh s : ℂ) ^ 2)⁻¹ * Real.tanh s) s := by
  have h := ((Real.hasDerivAt_inv_cosh s).pow 2).ofReal_comp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · push_cast
    ring
  · simp only [Pi.pow_apply]
    push_cast
    rw [inv_pow]

/-- `1 + exp (2 * z) = 2 * cosh z * exp z`. -/
theorem one_add_exp_two_mul (z : ℂ) : 1 + exp (2 * z) = 2 * cosh z * exp z := by
  rw [two_cosh]
  simp only [two_mul, add_mul, ← exp_add, neg_add_cancel, exp_zero]
  ring

/-- `cosh (α - θ) / (2 * cosh α * cosh θ) = (1 - tanh α * tanh θ) / 2` for complex `α`, `θ`
with `cosh α ≠ 0` and `cosh θ ≠ 0`: both sides are
`(cosh α * cosh θ - sinh α * sinh θ) / (2 * cosh α * cosh θ)` by `Complex.cosh_sub`. -/
theorem cosh_sub_div_eq_one_sub_tanh_mul_tanh_div_two {α θ : ℂ}
    (hα : cosh α ≠ 0) (hθ : cosh θ ≠ 0) :
    cosh (α - θ) / (2 * cosh α * cosh θ) =
      (1 - tanh α * tanh θ) / 2 := by
  rw [cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp

/-- Quarter-period imaginary shift for `Complex.sinh`: `sinh (z + π * I / 2) = I * cosh z`. -/
theorem sinh_add_pi_mul_I_div_two (z : ℂ) : sinh (z + π * I / 2) = I * cosh z := by
  rw [mul_div_right_comm]
  simp [sinh_add, cosh_mul_I, sinh_mul_I, mul_comm I]

/-- Quarter-period imaginary shift for `Complex.cosh`: `cosh (z + π * I / 2) = I * sinh z`. -/
theorem cosh_add_pi_mul_I_div_two (z : ℂ) : cosh (z + π * I / 2) = I * sinh z := by
  rw [mul_div_right_comm]
  simp [cosh_add, cosh_mul_I, sinh_mul_I, mul_comm I]

/-- `cosh (z + π * I / 2)` is nonzero if and only if `sinh z` is nonzero. -/
theorem cosh_add_pi_mul_I_div_two_ne_zero {z : ℂ} :
    cosh (z + π * I / 2) ≠ 0 ↔ sinh z ≠ 0 := by
  simp [cosh_add_pi_mul_I_div_two, I_ne_zero]

/-- Quarter-period imaginary shift for `Complex.tanh`:
`tanh (z + π * I / 2) = cosh z / sinh z`. -/
theorem tanh_add_pi_mul_I_div_two (z : ℂ) :
    tanh (z + π * I / 2) = cosh z / sinh z := by
  rw [tanh_eq_sinh_div_cosh, sinh_add_pi_mul_I_div_two, cosh_add_pi_mul_I_div_two,
    mul_div_mul_left _ _ I_ne_zero]

/-- The complex hyperbolic cosine is nonzero on the real axis. -/
theorem cosh_ofReal_ne_zero (x : ℝ) : cosh (x : ℂ) ≠ 0 := by
  exact_mod_cast (Real.cosh_pos x).ne'

/-- On the real axis, the complex hyperbolic sine is nonzero if and only if its argument is
nonzero. -/
theorem sinh_ofReal_ne_zero {x : ℝ} : sinh (x : ℂ) ≠ 0 ↔ x ≠ 0 := by
  rw [← ofReal_sinh, ne_eq, ofReal_eq_zero, ← ne_eq, Real.sinh_ne_zero]

/-- For a nonzero integer `k` and nonzero real `x`, `sinh ((k : ℂ) * x)` is nonzero. -/
theorem sinh_intCast_mul_ofReal_ne_zero {k : ℤ} (hk : k ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    sinh ((k : ℂ) * x) ≠ 0 := by
  simpa using sinh_ofReal_ne_zero.2 (mul_ne_zero (Int.cast_ne_zero.2 hk) hx)

/-- On the imaginary axis, `cosh (x * I)` is nonzero if and only if `Real.cos x ≠ 0`. -/
theorem cosh_ofReal_mul_I_ne_zero {x : ℝ} : cosh ((x : ℂ) * I) ≠ 0 ↔ Real.cos x ≠ 0 := by
  rw [cosh_mul_I, ← ofReal_cos, ne_eq, ofReal_eq_zero]

/-- On the imaginary axis, `sinh (x * I)` is nonzero if and only if `Real.sin x ≠ 0`. -/
theorem sinh_ofReal_mul_I_ne_zero {x : ℝ} : sinh ((x : ℂ) * I) ≠ 0 ↔ Real.sin x ≠ 0 := by
  rw [sinh_mul_I, ← ofReal_sin, mul_ne_zero_iff, and_iff_left I_ne_zero, ne_eq, ofReal_eq_zero]

/-- The complex hyperbolic cosine is bounded by the mean of the norms of the two exponentials:
`‖cosh z‖ ≤ (‖exp z‖ + ‖exp (-z)‖) / 2`. -/
theorem norm_cosh_le (z : ℂ) : ‖cosh z‖ ≤ (‖exp z‖ + ‖exp (-z)‖) / 2 := by
  rw [cosh, norm_div, Complex.norm_two]
  gcongr
  exact norm_add_le _ _

/-- The bound `Complex.norm_cosh_le` with a common factor `w`:
`‖cosh z * w‖ ≤ (‖exp z * w‖ + ‖exp (-z) * w‖) / 2`. It dominates `cosh z * w` by the two
exponential terms `exp (± z) * w`. -/
theorem norm_cosh_mul_le (z w : ℂ) : ‖cosh z * w‖ ≤ (‖exp z * w‖ + ‖exp (-z) * w‖) / 2 := by
  calc ‖cosh z * w‖ ≤ (‖exp z‖ + ‖exp (-z)‖) / 2 * ‖w‖ := by
        rw [norm_mul]
        gcongr
        exact norm_cosh_le z
    _ = _ := by rw [norm_mul, norm_mul]; ring

/-- `‖sinh w‖ ^ 2 = (cosh (2 Re w) - cos (2 Im w)) / 2`, that is `sinh² (Re w) + sin² (Im w)`. -/
theorem norm_sq_sinh_eq (w : ℂ) :
    ‖sinh w‖ ^ 2 = (Real.cosh (2 * w.re) - Real.cos (2 * w.im)) / 2 := by
  rw [← ofReal_inj, ofReal_pow, ← mul_conj', ← sinh_conj]
  -- product to sum: `sinh w sinh conj w = (cosh (w + conj w) - cosh (w - conj w)) / 2`
  have h : sinh w * sinh (starRingEnd ℂ w) =
      (cosh (w + starRingEnd ℂ w) - cosh (w - starRingEnd ℂ w)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  -- `w + conj w = 2 Re w` and `w - conj w = (2 Im w) i`, and `cosh (t i) = cos t`
  rw [h, add_conj, sub_conj, cosh_mul_I]
  push_cast
  ring

/-- The zeros of `sinh` are isolated: `sinh w ≠ 0` for every `w ≠ w₀` near `w₀`. -/
theorem eventually_sinh_ne_zero (w₀ : ℂ) : ∀ᶠ w in 𝓝[≠] w₀, sinh w ≠ 0 := by
  rcases eq_or_ne (sinh w₀) 0 with h | h
  · -- At a zero, `cosh w₀ ≠ 0` since `cosh² - sinh² = 1`, so `sinh` has a simple zero.
    have hc : cosh w₀ ≠ 0 := fun hc ↦ by simpa [h, hc] using cosh_sq_sub_sinh_sq w₀
    simpa [h] using (hasDerivAt_sinh w₀).eventually_ne hc
  · exact nhdsWithin_le_nhds (continuous_sinh.continuousAt.eventually_ne h)

/-- The derivative of the complex hyperbolic tangent at a point `z` with `cosh z ≠ 0` is
`1 / cosh z ^ 2`, as for `Real.hasDerivAt_tanh`. -/
theorem hasDerivAt_tanh (z : ℂ) (hz : cosh z ≠ 0) : HasDerivAt tanh (1 / cosh z ^ 2) z := by
  have h : HasDerivAt (fun y ↦ sinh y / cosh y) _ z :=
    (hasDerivAt_sinh z).div (hasDerivAt_cosh z) hz
  rw [← funext tanh_eq_sinh_div_cosh] at h
  convert h using 1
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

/-- The complex hyperbolic tangent is differentiable exactly where `cosh z ≠ 0`, as for Mathlib's
`Complex.differentiableAt_tan`. -/
@[simp]
theorem differentiableAt_tanh {z : ℂ} : DifferentiableAt ℂ tanh z ↔ cosh z ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasDerivAt_tanh z h).differentiableAt⟩
  -- `tan w = tanh (-(w * I)) * I`, so `tan` is continuous at `z * I`, where
  -- `cos (z * I) = cosh z`; `Complex.continuousAt_tan` then gives `cosh z ≠ 0`.
  have hI : ∀ w : ℂ, -(w * I * I) = w := fun w ↦ by rw [mul_assoc, I_mul_I, mul_neg_one, neg_neg]
  have htan : tan = fun w ↦ tanh (-(w * I)) * I := funext fun w ↦ by
    conv_lhs => rw [← hI w, ← neg_mul, tan_mul_I]
  rw [← cos_mul_I, ← continuousAt_tan, htan]
  exact (h.continuousAt.comp_of_eq (f := fun w : ℂ ↦ -(w * I)) (by fun_prop) (hI z)).mul
    continuousAt_const

/-- The derivative of the complex hyperbolic tangent is `1 / cosh z ^ 2`, as for
`Real.deriv_tanh` and Mathlib's `Complex.deriv_tan`. At a zero of `cosh`, where `tanh` is not
differentiable, both sides are `0`: the derivative by Mathlib's convention for
non-differentiable points, and `1 / 0 ^ 2` by `1 / 0 = 0`. -/
@[simp]
theorem deriv_tanh (z : ℂ) : deriv tanh z = 1 / cosh z ^ 2 :=
  if h : cosh z = 0 then by
    simp [deriv_zero_of_not_differentiableAt (mt differentiableAt_tanh.1 (not_not.2 h)), h]
  else (hasDerivAt_tanh z h).deriv

open Asymptotics Topology in
/-- `tanh z ∼ z` as `z → 0` in `ℂ` (DLMF 2.1.4), along the full neighbourhood filter: `tanh` has
derivative `1` at `0`, where both sides vanish. It parallels Mathlib's `Complex.isEquivalent_sinh`
and `Complex.isEquivalent_sin`. -/
theorem isEquivalent_tanh : tanh ~[𝓝 0] id := by
  refine IsLittleO.isEquivalent ?_
  -- At `0` the derivative remainder `tanh z - tanh 0 - (z - 0) • (1 / cosh 0 ^ 2)` is
  -- `tanh z - z`, since `tanh 0 = 0` and `cosh 0 = 1`; the goal `(tanh - id) =o[𝓝 0] id` is
  -- that statement with `Pi.sub` and `id` unfolded.
  have h : (fun z ↦ tanh z - z) =o[𝓝 0] fun z ↦ z := by
    simpa using (hasDerivAt_tanh 0 (by simp)).isLittleO
  exact h

/-- The function `z ↦ cosh (π * z) + cos (π * a)` vanishes at `(1 - a) i`. -/
theorem cosh_add_cos_eq_zero (a : ℂ) : cosh (π * ((1 - a) * I)) + cos (π * a) = 0 := by
  rw [← mul_assoc, cosh_mul_I, mul_sub, mul_one, cos_pi_sub, neg_add_cancel]

/-- The zeros of `cosh (π * z) + cos (π * a)` in a full period strip for `|a| < 1`. -/
theorem cosh_add_cos_eq_zero_iff {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (h0 : 0 ≤ z.im) (h2 : z.im ≤ 2) :
    cosh (π * z) + cos (π * a) = 0 ↔ z = (1 - a) * I ∨ z = (1 + a) * I := by
  constructor
  · intro hz
    have unique (b : ℝ) (hb : |b| < 1) (m : ℤ)
        (hm : (1 - b : ℂ) = 2 * m - z * I) : z = (1 - b) * I := by
      obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
      have him : 1 - b = 2 * m + z.im := by simpa using congrArg re hm
      obtain rfl : m = 0 := by
        have h₁ : (-1 : ℝ) < m := by linarith
        have h₂ : (m : ℝ) < 1 := by linarith
        norm_cast at h₁ h₂
        lia
      push_cast at hm
      linear_combination -I * hm + z * I_sq
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h : cos (π * z * I) = cos (π - π * a) := by
      rw [cos_mul_I, cos_pi_sub]
      linear_combination hz
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 h
    · right
      have hk' : (1 - a : ℂ) = 2 * k + z * I := mul_left_cancel₀ hπ (by linear_combination hk)
      simpa only [ofReal_neg, sub_neg_eq_add] using
        unique (-a) (by rwa [abs_neg]) (1 - k) (by push_cast; linear_combination -hk')
    · exact Or.inl (unique a ha k (mul_left_cancel₀ hπ (by linear_combination hk)))
  · rintro (rfl | rfl)
    · exact cosh_add_cos_eq_zero a
    · simpa only [sub_neg_eq_add, mul_neg, cos_neg] using cosh_add_cos_eq_zero (-(a : ℂ))

end Complex

namespace Real

/-- `1 + exp (2 * x) = 2 * cosh x * exp x`. -/
theorem one_add_exp_two_mul (x : ℝ) : 1 + exp (2 * x) = 2 * cosh x * exp x := by
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_exp, Complex.ofReal_cosh] using Complex.one_add_exp_two_mul (x : ℂ)

/-- `(1 + tanh x) / 2 = Real.sigmoid (2 * x)`, relating the hyperbolic tangent and the logistic
sigmoid. -/
theorem one_add_tanh_div_two (x : ℝ) :
    (1 + tanh x) / 2 = sigmoid (2 * x) := by
  have h1 : 1 + exp (-(2 * x)) = 2 * cosh x * exp (-x) := by
    simpa [mul_neg] using one_add_exp_two_mul (-x)
  have hexp : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  rw [sigmoid_def, one_add_tanh, div_div, h1, ← one_div, eq_comm,
    div_eq_div_iff (by positivity) (mul_ne_zero hc two_ne_zero)]
  linear_combination -2 * cosh x * hexp

/-- `(1 - tanh x) / 2 = Real.sigmoid (-(2 * x))`. -/
theorem one_sub_tanh_div_two (x : ℝ) :
    (1 - tanh x) / 2 = sigmoid (-(2 * x)) := by
  rw [sigmoid_neg, ← one_add_tanh_div_two]
  ring

end Real
