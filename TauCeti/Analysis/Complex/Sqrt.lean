/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic

/-!
# The principal square root and the slit plane

The principal square root has nonnegative real part, and its real part is strictly positive
exactly on the slit plane. Hence `√(z²) = z` for `Re z > 0` (`Complex.sqrt_sq_of_re_pos`), and
`‖√z - √w‖ Re √w ≤ ‖z - w‖` for all `z` and `w`
(`Complex.norm_sqrt_sub_sqrt_mul_sqrt_re_le`), where `Re √w ≥ √(‖w‖ / 2)` if `Re w ≥ 0`
(`Complex.sqrt_norm_div_two_le_sqrt_re`). Translating by a real `t ≥ 0` does not decrease the
real part of the root (`Complex.sqrt_re_le_sqrt_ofReal_add_re`). For principal powers,
`z ^ (1 / 2) = √z` (`Complex.cpow_one_half_eq_sqrt`) and `(√z) ^ s = z ^ (s / 2)`
(`Complex.sqrt_cpow`); also `log √z = log z / 2` (`Complex.log_sqrt`). These facts control the
branches in algebraic transformations involving sums of principal roots
(`Complex.arg_sqrt_add_sqrt_mem_Ioc`). Such a sum vanishes exactly when both radicands vanish
(`Complex.sqrt_add_sqrt_eq_zero_iff`). If `z` and `w` lie in the slit plane and `z + w` is a
positive real number, then `z ^ (-1 / 2)` and `w ^ (-1 / 2)` make an acute angle
(`Complex.re_cpow_neg_half_mul_conj_cpow_neg_half_pos`). The file also records the values
`√i = e^{π i / 4}` and `√(-i τ) = (√i)⁻¹ √τ` for `τ` in the open upper half-plane, the half-power
`(c i) ^ (1 / 2) = √|c| e^{π i sgn(c) / 4}` of a real multiple of `i`
(`Complex.ofReal_mul_I_cpow_one_half`), the splitting `√(r z) = √r √z`
for real `r ≥ 0`, with `√(z t) = √z √t` and `√(z / t) = √z / √t` for a real factor `t ≥ 0` in the
second place (`Complex.sqrt_mul_ofReal`, `Complex.sqrt_div_ofReal`), and the identification of the
real square root of `x ≥ 0` with the complex
half-power `x ^ (1 / 2)` (also for natural numbers and numerals, `Complex.natCast_cpow_one_half`,
`Complex.ofNat_cpow_one_half`), records that the real square root of a nonnegative real, cast to
`ℂ`, squares back to it, proves the negation law `Complex.sqrt_neg` and inversion product law
`Complex.sqrt_inv_mul_sqrt`, and packages the principal square root of a nonzero complex number as
a unit, `Complex.sqrtUnit`. On the open
upper half-plane the principal square root lies in the open first quadrant
(`Complex.sqrt_re_pos_iff`, `Complex.sqrt_im_pos`). A complex unit of absolute value one has a
square root of absolute value one, `Complex.exists_sq_eq_and_star_mul_self_eq_one`.

The real square root of a positive real, cast to `ℂ`, is nonzero, and that of a nonnegative
real `x` squares to `x` (`Complex.sq_ofReal_sqrt`, and `Complex.sq_ofReal_sqrt_two`,
`Complex.sq_ofReal_sqrt_three` at `x = 2, 3`; for a natural number `n`,
`Complex.mul_self_ofReal_sqrt_natCast`), so its inverse squares to `x⁻¹`
(`Complex.inv_ofReal_sqrt_mul_self`). Together with `1 + i ≠ 0` (`Complex.one_add_I_ne_zero`),
these at `x = 2` are the arithmetic facts behind `e^{π i / 4} = (1 + i) / √2`. It also follows
that `i√x` squares to `-x` (`Complex.I_mul_ofReal_sqrt_sq`). For every real `x`, the inverse of
`√x`, cast to `ℂ`, has norm `(√x)⁻¹` (`Complex.norm_inv_ofReal_sqrt`). On the real axis the
principal square root of `x` is `√x` for `x ≥ 0` (`Complex.sqrt_ofReal_of_nonneg`) and `√(-x) i` for
`x ≤ 0` (`Complex.sqrt_ofReal_of_nonpos`).
-/

public section

open scoped ComplexConjugate Real

namespace Complex

/-- The real square root of a nonnegative real, cast to `ℂ`, squares back to it:
`(√x : ℂ) * √x = x`. -/
@[simp]
theorem mul_self_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) * √x = x := by
  exact_mod_cast Real.mul_self_sqrt hx

/-- Factoring the scaled square of `√(1 + y² / x²)` into conjugate complex factors. -/
theorem mul_self_ofReal_sqrt_one_add_sq_div_sq_mul_sq {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (√(1 + y ^ 2 / x ^ 2) : ℂ) * √(1 + y ^ 2 / x ^ 2) * (x : ℂ) ^ 2 =
      (x + y * I) * (x - y * I) := by
  have h := mul_conj (x + y * I)
  rw [normSq_eq_norm_sq, norm_add_mul_I, Real.sqrt_sq_add_eq_mul_sqrt hx,
    mul_pow, sq_abs] at h
  simp only [ofReal_pow, ofReal_mul, map_add, map_mul, conj_ofReal, conj_I, mul_neg,
    ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- The square of the principal square root is the original complex number. -/
@[simp]
theorem sq_sqrt (z : ℂ) : sqrt z ^ 2 = z :=
  cpow_ofNat_inv_pow z 2

/-- The principal square root vanishes only at zero. -/
@[simp]
theorem sqrt_eq_zero_iff {z : ℂ} : sqrt z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sqrt_zero⟩
  rw [← sq_sqrt z, h, zero_pow two_ne_zero]

/-- Two principal square roots sum to zero exactly when both radicands are zero. -/
@[simp]
theorem sqrt_add_sqrt_eq_zero_iff {z w : ℂ} : sqrt z + sqrt w = 0 ↔ z = 0 ∧ w = 0 := by
  constructor
  · intro h
    have he : z = w := by
      rw [← sq_sqrt z, eq_neg_of_add_eq_zero_left h, neg_sq, sq_sqrt]
    subst w
    simpa [← two_mul] using h
  · rintro ⟨rfl, rfl⟩
    simp

/-- The principal square root is nonzero on the open right half-plane. -/
theorem sqrt_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : sqrt z ≠ 0 :=
  sqrt_eq_zero_iff.not.2 (ne_zero_of_re_pos hz)

/-- The real square root of a nonnegative real number is its principal complex half-power. -/
theorem ofReal_sqrt_eq_cpow {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hx]
  norm_num

/-- For a natural number `n`, `n ^ (1 / 2) = √n` as complex numbers. -/
theorem natCast_cpow_one_half (n : ℕ) : (n : ℂ) ^ (1 / 2 : ℂ) = ((√(n : ℝ) : ℝ) : ℂ) := by
  rw [ofReal_sqrt_eq_cpow n.cast_nonneg, ofReal_natCast]

/-- For a numeral `n`, `n ^ (1 / 2) = √n` as complex numbers, for instance
`(3 : ℂ) ^ (1 / 2 : ℂ) = √3`. -/
theorem ofNat_cpow_one_half (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℂ) ^ (1 / 2 : ℂ) = ((√(ofNat(n) : ℝ) : ℝ) : ℂ) := by
  rw [ofReal_sqrt_eq_cpow (Nat.ofNat_nonneg _), ofReal_ofNat]

/-- The principal square root splits across a nonnegative real factor: `√(r z) = √r √z`. -/
theorem sqrt_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : sqrt (r * z) = sqrt r * sqrt z := by
  simpa only [Complex.sqrt] using Complex.ofReal_mul_cpow hr z 2⁻¹

/-- The principal square root of `i` is `e^{π i / 4}`. -/
theorem sqrt_I_eq_exp : sqrt I = exp (π * I / 4) := by
  rw [sqrt_eq_exp I_ne_zero, log_I]
  congr 1
  ring

/-- The principal half-power of a real multiple of `i`:
`(c i) ^ (1 / 2) = √|c| e^{π i sgn(c) / 4}`. -/
theorem ofReal_mul_I_cpow_one_half (c : ℝ) :
    ((c : ℂ) * I) ^ (1 / 2 : ℂ) = √|c| * exp (π * Real.sign c / 4 * I) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  -- Split `c i = |c| (sgn(c) i)`; the unit factor `sgn(c) i = ±i` has half-power `e^{±π i / 4}`.
  have hsplit : (c : ℂ) * I = (|c| : ℝ) * ((Real.sign c : ℂ) * I) := by
    rcases hc.lt_or_gt with hc | hc
    · simp [abs_of_neg hc, Real.sign_of_neg hc]
    · simp [abs_of_pos hc, Real.sign_of_pos hc]
  have hunit : ((Real.sign c : ℂ) * I) ^ (1 / 2 : ℂ) = exp (π * Real.sign c / 4 * I) := by
    rcases hc.lt_or_gt with hc | hc
    · simp [Real.sign_of_neg hc, cpow_def_of_ne_zero, log_neg_I]
      ring_nf
    · simp [Real.sign_of_pos hc, cpow_def_of_ne_zero, log_I]
      ring_nf
  rw [hsplit, ofReal_mul_cpow (abs_nonneg c), ← ofReal_sqrt_eq_cpow (abs_nonneg c), hunit]

/-- In the open upper half-plane, the principal root of `-i τ` is `(√i)⁻¹ √τ`: both have
argument `(arg τ - π / 2) / 2`. -/
theorem sqrt_neg_I_mul {τ : ℂ} (hτ : 0 < τ.im) : sqrt (-I * τ) = (sqrt I)⁻¹ * sqrt τ := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hlog := log_neg_I_mul hτ₀ (by linarith [arg_nonneg_iff.2 hτ.le, Real.pi_pos])
  rw [sqrt_eq_exp (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ₀), sqrt_eq_exp I_ne_zero,
    sqrt_eq_exp hτ₀, hlog, log_I, ← exp_neg, ← exp_add]
  congr 1
  ring

/-- Negating the input multiplies the principal square root by `-i` when `z.im > 0` or `z` is a
negative real number, and by `i` otherwise. -/
theorem sqrt_neg (z : ℂ) :
    sqrt (-z) = if 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) then -I * sqrt z else I * sqrt z := by
  -- Normalize `π + z.arg - 2 * π` to match the right-hand side of `arg_neg_eq_arg_sub_pi_iff`.
  have hsub : π + z.arg - 2 * π = z.arg - π := by ring
  have hiff : π < (-1 : ℂ).arg + z.arg ↔ 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) := by
    rw [← arg_mul_eq_add_arg_sub_two_pi_iff, neg_one_mul, arg_neg_one, hsub,
      arg_neg_eq_arg_sub_pi_iff]
  rw [sqrt, neg_eq_neg_one_mul]
  split_ifs with h
  · -- Simplify the branch-cut correction exponent so `exp_neg_pi_mul_I` applies.
    have hexp : (-2 * π * I * (2⁻¹ : ℂ)) = -(π * I) := by ring
    rw [mul_cpow_of_pi_lt (hiff.mpr h), hexp, exp_neg_pi_mul_I, ← sqrt, sqrt_neg_one, ← sqrt]
    ring
  · have harg : (-1 : ℂ).arg + z.arg ∈ Set.Ioc (-π) π :=
      ⟨by linarith [arg_neg_one, neg_pi_lt_arg z, Real.pi_pos], not_lt.mp (mt hiff.mp h)⟩
    rw [mul_cpow harg, ← sqrt, sqrt_neg_one, ← sqrt]

/-- The principal square root has nonnegative real part. -/
@[simp]
theorem sqrt_re_nonneg (z : ℂ) : 0 ≤ (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  positivity

/-- The principal square root has nonnegative imaginary part when the input does. -/
theorem sqrt_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (sqrt z).im := by
  rw [sqrt, cpow_inv_two_im_eq_sqrt h]
  exact Real.sqrt_nonneg _

/-- The principal square root has positive imaginary part when the input does. -/
theorem sqrt_im_pos {z : ℂ} (h : 0 < z.im) : 0 < (sqrt z).im := by
  rw [sqrt, cpow_inv_two_im_eq_sqrt h.le, Real.sqrt_pos]
  linarith [le_abs_self z.re, abs_re_lt_norm.2 h.ne']

/-- The principal square root undoes squaring on the open right half-plane. -/
theorem sqrt_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) : sqrt (z ^ 2) = z :=
  sq_cpow_two_inv hz

/-- The principal half-power is the principal square root. -/
theorem cpow_one_half_eq_sqrt (z : ℂ) : z ^ (1 / 2 : ℂ) = sqrt z := by
  rw [sqrt, one_div]

/-- A principal power of the principal square root: `(√z) ^ s = z ^ (s / 2)` for all `z` and `s`. -/
theorem sqrt_cpow (z s : ℂ) : sqrt z ^ s = z ^ (s / 2) := by
  have him : (log z * 2⁻¹).im = arg z / 2 := by
    rw [← div_eq_mul_inv, div_ofNat_im, log_im]
  rw [sqrt, ← cpow_mul _ (by rw [him]; linarith [neg_pi_lt_arg z, Real.pi_pos])
    (by rw [him]; linarith [arg_le_pi z, Real.pi_pos]), inv_mul_eq_div]

/-- The principal logarithm of the principal square root: `log √z = log z / 2` for all `z`. -/
theorem log_sqrt (z : ℂ) : log (sqrt z) = log z / 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have him : (log z / 2).im = arg z / 2 := by rw [div_ofNat_im, log_im]
  rw [sqrt, cpow_def_of_ne_zero hz, ← div_eq_mul_inv,
    log_exp (by rw [him]; linarith [neg_pi_lt_arg z, Real.pi_pos])
      (by rw [him]; linarith [arg_le_pi z, Real.pi_pos])]

/-- A sum of two principal square roots has argument in `(-π/2, π/2]`. -/
theorem arg_sqrt_add_sqrt_mem_Ioc (z w : ℂ) :
    arg (sqrt z + sqrt w) ∈ Set.Ioc (-(π / 2)) (π / 2) := by
  have h (u : ℂ) : 0 < (sqrt u).re ∨ 0 ≤ (sqrt u).im := by
    rw [← neg_pi_div_two_lt_arg_iff, ← log_im, log_sqrt, div_ofNat_im, log_im]
    linarith [neg_pi_lt_arg u]
  have hz := sqrt_re_nonneg z
  have hw := sqrt_re_nonneg w
  rw [Set.mem_Ioc, neg_pi_div_two_lt_arg_iff, arg_le_pi_div_two_iff, add_re, add_im]
  refine ⟨?_, .inl (add_nonneg hz hw)⟩
  rcases h z with h₁ | h₁
  · exact .inl (add_pos_of_pos_of_nonneg h₁ hw)
  · exact (h w).imp (add_pos_of_nonneg_of_pos hz) (add_nonneg h₁)

/-- The modulus of the principal square root is the square root of the modulus. -/
@[simp]
theorem norm_sqrt (z : ℂ) : ‖sqrt z‖ = √‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (sqrt z)), ← norm_pow, sq_sqrt]

/-- On the closed right half-plane the real part of the principal square root is at least
`√(‖z‖ / 2)`: the argument of `√z` lies in `[-π / 4, π / 4]`. -/
theorem sqrt_norm_div_two_le_sqrt_re {z : ℂ} (hz : 0 ≤ z.re) : √(‖z‖ / 2) ≤ (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Translation by a nonnegative real number does not decrease the real part of the principal
square root. -/
theorem sqrt_re_le_sqrt_ofReal_add_re {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    (sqrt w).re ≤ (sqrt (t + w)).re := by
  have h := norm_sub_le ((t : ℂ) + w) t
  rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht] at h
  rw [sqrt, cpow_inv_two_re, sqrt, cpow_inv_two_re, add_re, ofReal_re]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The modulus of the difference of two principal square roots, times the real part of the second
root, is at most the modulus of the difference of their squares. By symmetry the same holds with the
real part of the first root. -/
theorem norm_sqrt_sub_sqrt_mul_sqrt_re_le (z w : ℂ) :
    ‖sqrt z - sqrt w‖ * (sqrt w).re ≤ ‖z - w‖ := by
  have hre : (sqrt w).re ≤ ‖sqrt z + sqrt w‖ :=
    (le_add_of_nonneg_left (sqrt_re_nonneg z)).trans
      ((add_re _ _).symm.trans_le (re_le_norm _))
  calc ‖sqrt z - sqrt w‖ * (sqrt w).re ≤ ‖sqrt z - sqrt w‖ * ‖sqrt z + sqrt w‖ := by gcongr
    _ = ‖sqrt z ^ 2 - sqrt w ^ 2‖ := by rw [← norm_mul, sq_sub_sq, mul_comm]
    _ = ‖z - w‖ := by rw [sq_sqrt, sq_sqrt]

/-- The principal square root has positive real part exactly on the slit plane. -/
@[simp]
theorem sqrt_re_pos_iff (z : ℂ) : 0 < (sqrt z).re ↔ z ∈ slitPlane := by
  rw [sqrt, cpow_inv_two_re, Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num),
    mem_slitPlane_iff_not_le_zero, ← neg_re_eq_norm]
  have h := (neg_le_abs z.re).trans (abs_re_le_norm z)
  constructor
  · intro hz heq
    linarith
  · intro hz
    have hlt := lt_of_le_of_ne h hz
    linarith

/-- If `Re z ≥ 0` and `w` lies in the slit plane, then `z + √w` has positive real part, and so is
nonzero. -/
theorem add_sqrt_ne_zero {z w : ℂ} (hz : 0 ≤ z.re) (hw : w ∈ slitPlane) : z + sqrt w ≠ 0 :=
  ne_zero_of_re_pos (add_pos_of_nonneg_of_pos hz ((sqrt_re_pos_iff w).2 hw))

/-- The principal half-power `z ^ (1 / 2)` has positive real part exactly on the slit plane. -/
theorem cpow_one_half_re_pos_iff (z : ℂ) : 0 < (z ^ (1 / 2 : ℂ)).re ↔ z ∈ slitPlane := by
  simpa only [sqrt, one_div] using sqrt_re_pos_iff z

/-- If `z` and `w` lie in the slit plane and have a positive real sum, then `z ^ (-1/2)` and
`w ^ (-1/2)` make an acute angle. -/
theorem re_cpow_neg_half_mul_conj_cpow_neg_half_pos {z w : ℂ} (hz : z ∈ slitPlane)
    (hw : w ∈ slitPlane) {c : ℝ} (hc : 0 < c) (hzw : z + w = c) :
    0 < (z ^ (-(1 / 2) : ℂ) * conj (w ^ (-(1 / 2) : ℂ))).re := by
  have hp := (cpow_one_half_re_pos_iff z).2 hz
  have hr := (cpow_one_half_re_pos_iff w).2 hw
  have hsq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by rw [cpow_one_half_eq_sqrt, sq_sqrt]
  rw [← hsq z, ← hsq w] at hzw
  rw [cpow_neg, cpow_neg]
  generalize z ^ (1 / 2 : ℂ) = p at hp hzw ⊢
  generalize w ^ (1 / 2 : ℂ) = r at hr hzw ⊢
  have h₁ := congrArg re hzw
  have h₂ := congrArg im hzw
  simp only [pow_two, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im] at h₁ h₂
  have h₃ : p.re * p.im = -(r.re * r.im) := by linarith
  -- `(p.re² + r.re²) (r.re² - p.im²) = c r.re²`, so `p.im² < r.re²`.
  have h₄ : (p.re ^ 2 + r.re ^ 2) * (r.re ^ 2 - p.im ^ 2) = c * r.re ^ 2 := by
    linear_combination r.re ^ 2 * h₁ - (p.re * p.im - r.re * r.im) * h₃
  have h₅ : 0 < r.re ^ 2 - p.im ^ 2 := by
    refine pos_of_mul_pos_right (a := p.re ^ 2 + r.re ^ 2) ?_ (by positivity)
    rw [h₄]
    positivity
  have h₆ : r.re * (p.re * r.re + p.im * r.im) = p.re * (r.re ^ 2 - p.im ^ 2) := by
    linear_combination p.im * h₃
  have h₇ : 0 < p.re * r.re + p.im * r.im := by
    refine pos_of_mul_pos_right (a := r.re) ?_ hr.le
    rw [h₆]
    exact mul_pos hp h₅
  rw [map_inv₀, ← mul_inv, inv_re_pos]
  simpa [mul_re] using h₇

/-- A sum of principal square roots has positive real part exactly when at least one
input lies in the slit plane. -/
@[simp]
theorem sqrt_add_sqrt_re_pos_iff (x y : ℂ) :
    0 < (sqrt x).re + (sqrt y).re ↔ x ∈ slitPlane ∨ y ∈ slitPlane := by
  rw [← sqrt_re_pos_iff x, ← sqrt_re_pos_iff y]
  have hx := sqrt_re_nonneg x
  have hy := sqrt_re_nonneg y
  constructor
  · intro h
    by_contra! hn
    linarith
  · rintro (h | h) <;> linarith

/-- Multiplying `√(z⁻¹)` by `√z` for `z ≠ 0` gives `-1` on the negative real branch cut
(`z.arg = π`) and `1` elsewhere. -/
theorem sqrt_inv_mul_sqrt {z : ℂ} (hz : z ≠ 0) :
    sqrt z⁻¹ * sqrt z = if z.arg = π then -1 else 1 := by
  have hne : sqrt z ≠ 0 := sqrt_eq_zero_iff.not.2 hz
  -- `inv_cpow_eq_ite` conjugates the exponent `2⁻¹`; since `2⁻¹` is real, this folds back to
  -- `sqrt z`.
  have hconj_exp : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by simp [map_ofNat]
  rw [sqrt, inv_cpow_eq_ite, hconj_exp, ← sqrt]
  split_ifs with h
  · have hre : (sqrt z).re = 0 :=
      le_antisymm
        (not_lt.mp fun hpos ↦ (mem_slitPlane_iff_arg.mp ((sqrt_re_pos_iff z).mp hpos)).1 h)
        (sqrt_re_nonneg z)
    have hconj : starRingEnd ℂ (sqrt z) = -sqrt z := Complex.ext (by simp [hre]) (by simp)
    rw [map_inv₀, hconj, inv_neg, neg_mul, inv_mul_cancel₀ hne]
  · exact inv_mul_cancel₀ hne

/-- The principal square root of a nonzero complex number, as a unit. -/
noncomputable def sqrtUnit {z : ℂ} (hz : z ≠ 0) : ℂˣ :=
  Units.mk0 (sqrt z) (sqrt_eq_zero_iff.not.2 hz)

/-- The value of `Complex.sqrtUnit` is the principal square root. -/
@[simp]
theorem val_sqrtUnit {z : ℂ} (hz : z ≠ 0) : (sqrtUnit hz : ℂ) = sqrt z :=
  Units.val_mk0 _

/-- The unit principal square root of `z` squares to `z`. -/
theorem sqrtUnit_mul_self {z : ℂ} (hz : z ≠ 0) : (sqrtUnit hz : ℂ) * sqrtUnit hz = z := by
  rw [← _root_.sq, val_sqrtUnit, sq_sqrt]

/-- A complex unit of absolute value one is `s ^ 2` for a unit `s` of absolute value one, that is,
with `conj s * s = 1`. -/
theorem exists_sq_eq_and_star_mul_self_eq_one {z : ℂˣ} (hz : normSq z = 1) :
    ∃ s : ℂˣ, s ^ 2 = z ∧ star s * s = 1 := by
  refine ⟨sqrtUnit z.ne_zero, Units.ext (by simp), Units.ext ?_⟩
  simp only [Units.val_mul, Units.coe_star, val_sqrtUnit, Units.val_one, star_def]
  rw [← normSq_eq_conj_mul_self, ofReal_eq_one,
    ← pow_eq_one_iff_of_nonneg (normSq_nonneg _) two_ne_zero, ← map_pow, sq_sqrt, hz]

/-- The real square root of a positive real, cast to `ℂ`, is nonzero. -/
theorem ofReal_sqrt_ne_zero {x : ℝ} (hx : 0 < x) : (√x : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr hx).ne'

/-- For `j ≤ n`, the real square root of the binomial coefficient `n.choose j` is nonzero
after casting to `ℂ`. -/
theorem ofReal_sqrt_choose_ne_zero {n j : ℕ} (hj : j ≤ n) : (√(n.choose j) : ℂ) ≠ 0 :=
  ofReal_sqrt_ne_zero (Nat.cast_pos.2 (Nat.choose_pos hj))

/-- The real square root of a nonnegative real, cast to `ℂ`, squares back to it:
`(√x : ℂ) ^ 2 = x`. -/
theorem sq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) ^ 2 = x := by
  exact_mod_cast Real.sq_sqrt hx

/-- `(√2)² = 2` in `ℂ`. -/
theorem sq_ofReal_sqrt_two : (√2 : ℂ) ^ 2 = 2 := by
  rw [sq_ofReal_sqrt zero_le_two, ofReal_ofNat]

/-- Scaling by `√2` cancels the denominator in a quadratic exponent. -/
theorem sq_ofReal_sqrt_two_mul_div_two (z : ℂ) : (√2 * z) ^ 2 / 2 = z ^ 2 := by
  rw [mul_pow, sq_ofReal_sqrt_two, mul_div_cancel_left₀ _ two_ne_zero]

/-- Scaling by `√2` halves the denominator in a quadratic exponent. -/
theorem sq_ofReal_sqrt_two_mul_div_four (z : ℂ) : (√2 * z) ^ 2 / 4 = z ^ 2 / 2 := by
  rw [← sq_ofReal_sqrt_two_mul_div_two z, div_div]
  norm_num

/-- `(√3)² = 3` in `ℂ`. -/
theorem sq_ofReal_sqrt_three : (√3 : ℂ) ^ 2 = 3 := by
  rw [sq_ofReal_sqrt (by norm_num), ofReal_ofNat]

/-- The real square root of a natural number `n`, cast to `ℂ`, times itself is `n`. -/
theorem mul_self_ofReal_sqrt_natCast (n : ℕ) : (√(n : ℝ) : ℂ) * √(n : ℝ) = n := by
  rw [mul_self_ofReal_sqrt n.cast_nonneg, ofReal_natCast]

/-- The inverse of the real square root of a nonnegative real `x`, cast to `ℂ`, times itself is
`x⁻¹`. -/
theorem inv_ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ)⁻¹ * (√x : ℂ)⁻¹ = (x : ℂ)⁻¹ := by
  rw [← mul_inv, mul_self_ofReal_sqrt hx]

/-- The inverse of the real square root of a real `x`, cast to `ℂ`, has norm `(√x)⁻¹`. -/
theorem norm_inv_ofReal_sqrt (x : ℝ) : ‖(√x : ℂ)⁻¹‖ = (√x)⁻¹ := by
  rw [norm_inv, Complex.norm_of_nonneg x.sqrt_nonneg]

/-- For a nonnegative real `x`, `i√x` is a square root of `-x`: `(i√x) ^ 2 = -x`. -/
theorem I_mul_ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : (I * √x) ^ 2 = -x := by
  rw [mul_pow, I_sq, sq_ofReal_sqrt hx]
  ring

/-- The principal square root of a nonnegative real is its real square root. -/
theorem sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrt x = √x := by
  rw [sqrt_of_nonneg (zero_le_real.2 hx), ofReal_re]

/-- The principal square root splits across a nonnegative real factor on the right:
`√(z t) = √z √t`, where `√t` is the real square root. -/
theorem sqrt_mul_ofReal (z : ℂ) {t : ℝ} (ht : 0 ≤ t) : sqrt (z * t) = sqrt z * √t := by
  rw [mul_comm, sqrt_ofReal_mul ht, sqrt_ofReal_of_nonneg ht, mul_comm]

/-- The principal square root splits across division by a nonnegative real:
`√(z / t) = √z / √t`, where `√t` is the real square root. -/
theorem sqrt_div_ofReal (z : ℂ) {t : ℝ} (ht : 0 ≤ t) : sqrt (z / t) = sqrt z / √t := by
  rw [div_eq_mul_inv, ← ofReal_inv, sqrt_mul_ofReal z (inv_nonneg.2 ht), Real.sqrt_inv,
    ofReal_inv, div_eq_mul_inv]

/-- The principal square root of a nonpositive real `x` is `√(-x) i`. -/
theorem sqrt_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : sqrt x = √(-x) * I := by
  have h := sqrt_neg_of_nonneg (zero_le_real.2 (neg_nonneg.2 hx))
  rwa [sqrt_ofReal_of_nonneg (neg_nonneg.2 hx), ofReal_neg, neg_neg, mul_comm] at h

/-- The complex number `1 + i` is nonzero. -/
theorem one_add_I_ne_zero : 1 + I ≠ 0 := fun h ↦ by
  simpa using congrArg re h

/-- `(1 + √(1 − z))/2` has positive real part. -/
theorem half_add_sqrt_one_sub_re_pos (z : ℂ) : 0 < (1 / 2 + sqrt (1 - z) / 2).re := by
  have h := sqrt_re_nonneg (1 - z)
  have h2 : (1 / 2 + sqrt (1 - z) / 2).re = (1 + (sqrt (1 - z)).re) / 2 := by
    rw [← add_div, div_ofNat_re, add_re, one_re]
  rw [h2]
  positivity

end Complex

namespace Nat

open Complex

/-- The half-integral powers of `2`: `2^{−m/2} = √2⁻ᵐ`. -/
theorem two_cpow_neg_natCast_div_two (m : ℕ) :
    (2 : ℂ) ^ (-(m / 2 : ℂ)) = ((√2 : ℂ) ^ m)⁻¹ := by
  rw [ofReal_sqrt_eq_cpow zero_le_two, ofReal_ofNat, ← cpow_nat_mul, ← cpow_neg]
  congr 1
  ring

/-- The product of two copies of the `n`th power of a real square root in `ℂ`. -/
theorem ofReal_sqrt_pow_mul_self (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (√x : ℂ) ^ n * (√x : ℂ) ^ n = (x : ℂ) ^ n := by
  rw [← mul_pow, mul_self_ofReal_sqrt hx]

end Nat
