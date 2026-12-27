/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.ParabolicCylinder
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Polynomial
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Hermite polynomials as confluent hypergeometric functions

The physicists' Hermite polynomials `H_n` are Kummer's and Tricomi's functions at the lower
parameters `½` and `3/2` and the argument `z²`. With `H_n` written through Mathlib's probabilists'
polynomials `Polynomial.hermite` as `H_n(z) = √2ⁿ He_n(√2 z)`, and Kummer's function as
`M(a, b, z) = Γ(b) 𝐌(a, b, z)` with `𝐌 = Complex.regularizedHGFun`:

* `M(-n, ½, z²) = (-1)ⁿ n! / (2n)! · H_{2n}(z)` for every `z` (DLMF 13.6.16);
* `M(-n, 3/2, z²) = (-1)ⁿ n! / ((2n + 1)! · 2z) · H_{2n+1}(z)` for `z ≠ 0` (DLMF 13.6.17);
* `U(½ - ½n, 3/2, z²) = 2⁻ⁿ z⁻¹ H_n(z)` (DLMF 13.6.18).

The principal branch of `U(a, b, z²)` is even in `z`, while `z⁻¹ H_n(z)` has the parity of
`n + 1`. So 13.6.18 holds for every `z ≠ 0` when `n` is odd, where `½ - ½n` is a nonpositive
integer and `U` is a polynomial, but for even `n` only where the principal `log (z²)` is `2 log z`,
that is for `z ≠ 0` with `-π/2 < arg z ≤ π/2`. At `n = 2`, `z = -1` the left side is
`U(-½, 3/2, 1) = ½` and the right side `-½`. For even `n = 2m` the polynomial case is instead
`U(-m, ½, z²) = 2^{-2m} H_{2m}(z)`, for every `z ≠ 0`.

All of this is read off from Weber's function: `U(-n - ½, z) = e^{-z²/4} He_n(z)` (DLMF 12.7.2,
`TauCeti.parabolicCylinderU_neg_natCast_sub_one_half`), and Weber's function is Tricomi's at
`b = ½` and `b = 3/2` (DLMF 13.6.12–13.6.13, `Complex.kummerULog_one_half_eq_parabolicCylinderU`
and `Complex.kummerULog_three_halves_eq_parabolicCylinderU`). On the logarithmic plane these hold
everywhere; when `½ - ½n` is a nonpositive integer, `kummerULog` depends only on `e^w`, which
removes the branch condition. The Kummer forms then come from the polynomial case
`U(-m, b, z) = (-1)ᵐ (b)ₘ M(-m, b, z)` (DLMF 13.2.7, `Complex.kummerU_neg_nat`) and the values
`(½)ₘ = (2m)! / (4ᵐ m!)` and `(3/2)ₘ = (2m + 1)! / (4ᵐ m!)`
(`TauCeti.ascPochhammer_eval_one_half_mul_four_pow_mul_factorial` and
`TauCeti.ascPochhammer_eval_three_halves_mul_four_pow_mul_factorial`).

## Main results

* `Complex.kummerU_three_halves_eq_hermite`: DLMF 13.6.18 for `z ≠ 0` with
  `-π/2 < arg z ≤ π/2`.
* `Complex.kummerU_neg_natCast_three_halves_eq_hermite`: DLMF 13.6.18 for odd `n = 2m + 1`, for
  every `z ≠ 0`.
* `Complex.kummerU_neg_natCast_one_half_eq_hermite`: `U(-m, ½, z²) = 2^{-2m} H_{2m}(z)` for every
  `z ≠ 0`.
* `Complex.Gamma_one_half_mul_regularizedHGFun_neg_natCast_eq_hermite`: DLMF 13.6.16.
* `Complex.Gamma_three_halves_mul_regularizedHGFun_neg_natCast_eq_hermite`: DLMF 13.6.17.

## References

* NIST Digital Library of Mathematical Functions, §13.6(v), <https://dlmf.nist.gov/13.6.v>.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (6.4.3)–(6.4.4), p. 198.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (9.13.8)–(9.13.9),
  p. 273.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, Ex. 10.3,
  p. 259.
-/

public section

open Polynomial TauCeti
open scoped Nat Real

namespace Complex

/-! ### Constants -/

/-- `2^{½ - n/2} = √2 / √2ⁿ`. -/
private theorem two_cpow_one_half_sub_natCast_div_two (n : ℕ) :
    (2 : ℂ) ^ (1 / 2 - (n : ℂ) / 2) = √2 / (√2 : ℂ) ^ n := by
  rw [cpow_sub _ _ two_ne_zero, show (n : ℂ) / 2 = n * (1 / 2) by ring, cpow_nat_mul,
    ofNat_cpow_one_half]

/-- `√2 / √2ⁿ · p / (√2 z) = 2⁻ⁿ z⁻¹ (√2ⁿ p)`: the scaling of 13.6.18 from `He_n` to `H_n`. -/
private theorem sqrt_two_div_pow_mul_div (n : ℕ) (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    √2 / (√2 : ℂ) ^ n * p / (√2 * z) = 2⁻¹ ^ n * z⁻¹ * ((√2 : ℂ) ^ n * p) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  have hs : ((√2 : ℂ) ^ n) ^ 2 = 2 ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq_ofReal_sqrt_two]
  rw [inv_pow, ← hs]
  field_simp

/-! ### Tricomi's function on the logarithmic plane -/

/-- DLMF 13.6.13 at the Hermite parameter `a = -n - ½`, on the logarithmic plane:
`U(½ - ½n, 3/2, e^{2w - log 2}) = 2^{½-½n} He_n(e^w) / e^w`. -/
private theorem kummerULog_three_halves_eq_hermite (n : ℕ) (w : ℂ) :
    kummerULog (1 / 2 - n / 2) (3 / 2) (2 * w - log 2) =
      √2 / (√2 : ℂ) ^ n * aeval (exp w) (hermite n) / exp w := by
  have h := kummerULog_three_halves_eq_parabolicCylinderU (-n - 1 / 2) w
  rw [parabolicCylinderU_neg_natCast_sub_one_half,
    show (-(n : ℂ) - 1 / 2) / 2 + 3 / 4 = 1 / 2 - n / 2 by ring,
    two_cpow_one_half_sub_natCast_div_two] at h
  rw [h, neg_div, exp_neg]
  field_simp

/-- DLMF 13.6.12 at the Hermite parameter `a = -2m - ½`, on the logarithmic plane:
`U(-m, ½, e^{2w - log 2}) = 2⁻ᵐ He_{2m}(e^w)`. -/
private theorem kummerULog_neg_natCast_one_half_eq_hermite (m : ℕ) (w : ℂ) :
    kummerULog (-m) (1 / 2) (2 * w - log 2) = 2⁻¹ ^ m * aeval (exp w) (hermite (2 * m)) := by
  have h := kummerULog_one_half_eq_parabolicCylinderU (-((2 * m : ℕ) : ℂ) - 1 / 2) w
  rw [parabolicCylinderU_neg_natCast_sub_one_half,
    show (-((2 * m : ℕ) : ℂ) - 1 / 2) / 2 + 1 / 4 = -(m : ℂ) by push_cast; ring] at h
  rw [h, cpow_neg, cpow_natCast, inv_pow, neg_div, exp_neg]
  field_simp

/-- At a nonpositive integer `a = -m`, `kummerULog (-m) b w` depends only on `e^w`, since
`U(-m, b, ·)` is a polynomial (DLMF 13.2.7). -/
private theorem kummerULog_neg_natCast_left_congr (m : ℕ) (b : ℂ) {w w' : ℂ}
    (h : exp w = exp w') : kummerULog (-m) b w = kummerULog (-m) b w' := by
  rw [kummerULog_neg_natCast_left, kummerULog_neg_natCast_left, h]

/-- `log (√2 z)` is a logarithm on the logarithmic plane for the argument `z²`:
`e^{2 log (√2 z) - log 2} = z²`. -/
private theorem exp_two_mul_log_sqrt_two_mul_sub_log_two {z : ℂ} (hz : z ≠ 0) :
    exp (2 * log (√2 * z) - log 2) = z ^ 2 := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  rw [exp_sub, exp_log two_ne_zero, show (2 : ℂ) * log (√2 * z) = ((2 : ℕ) : ℂ) * log (√2 * z)
    by norm_num, exp_natCast_mul, exp_log (mul_ne_zero h2 hz), sq_ofReal_sqrt_two_mul_div_two]

/-- For `-π/2 < arg z ≤ π/2`, the principal `log (z²)` is `2 log (√2 z) - log 2`. -/
private theorem log_sq_eq_two_mul_log_sqrt_two_mul_sub_log_two {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    log (z ^ 2) = 2 * log (√2 * z) - log 2 := by
  rw [log_sq h₁ h₂, log_ofReal_mul (Real.sqrt_pos.2 two_pos) hz, Real.log_sqrt zero_le_two,
    ofReal_div, ofReal_log zero_le_two]
  push_cast
  ring

/-! ### Tricomi's function -/

/-- **DLMF 13.6.18**: `U(½ - ½n, 3/2, z²) = 2⁻ⁿ z⁻¹ H_n(z)` for `z ≠ 0` with
`-π/2 < arg z ≤ π/2`, with the physicists' Hermite polynomial written as
`H_n(z) = √2ⁿ He_n(√2 z)`. For even `n` the condition on `arg z` is needed: at `n = 2`, `z = -1`
the left side is `½` and the right side `-½`. For odd `n` see
`Complex.kummerU_neg_natCast_three_halves_eq_hermite`. -/
theorem kummerU_three_halves_eq_hermite (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    kummerU (1 / 2 - n / 2) (3 / 2) (z ^ 2) =
      2⁻¹ ^ n * z⁻¹ * ((√2 : ℂ) ^ n * aeval (√2 * z) (hermite n)) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  rw [kummerU_def, log_sq_eq_two_mul_log_sqrt_two_mul_sub_log_two hz h₁ h₂,
    kummerULog_three_halves_eq_hermite, exp_log (mul_ne_zero h2 hz),
    sqrt_two_div_pow_mul_div n _ hz]

/-- **DLMF 13.6.18 for odd `n = 2m + 1`**, where `½ - ½n = -m`:
`U(-m, 3/2, z²) = 2^{-2m-1} z⁻¹ H_{2m+1}(z)` for every `z ≠ 0`, with
`H_n(z) = √2ⁿ He_n(√2 z)`. Both sides are even in `z`. -/
theorem kummerU_neg_natCast_three_halves_eq_hermite (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    kummerU (-m) (3 / 2) (z ^ 2) = 2⁻¹ ^ (2 * m + 1) * z⁻¹ *
      ((√2 : ℂ) ^ (2 * m + 1) * aeval (√2 * z) (hermite (2 * m + 1))) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  rw [kummerU_def, kummerULog_neg_natCast_left_congr m _
      (w' := 2 * log (√2 * z) - log 2) (by
        rw [exp_log (pow_ne_zero 2 hz), exp_two_mul_log_sqrt_two_mul_sub_log_two hz]),
    show -(m : ℂ) = 1 / 2 - ((2 * m + 1 : ℕ) : ℂ) / 2 by push_cast; ring,
    kummerULog_three_halves_eq_hermite, exp_log (mul_ne_zero h2 hz),
    sqrt_two_div_pow_mul_div _ _ hz]

/-- **The Hermite case of `U(-m, ½, ·)`**: `U(-m, ½, z²) = 2^{-2m} H_{2m}(z)` for every `z ≠ 0`,
with `H_n(z) = √2ⁿ He_n(√2 z)`. This is DLMF 13.6.16 through the polynomial case DLMF 13.2.7. -/
theorem kummerU_neg_natCast_one_half_eq_hermite (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    kummerU (-m) (1 / 2) (z ^ 2) =
      2⁻¹ ^ (2 * m) * ((√2 : ℂ) ^ (2 * m) * aeval (√2 * z) (hermite (2 * m))) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  have hs : (√2 : ℂ) ^ (2 * m) = 2 ^ m := by rw [pow_mul, sq_ofReal_sqrt_two]
  rw [kummerU_def, kummerULog_neg_natCast_left_congr m _
      (w' := 2 * log (√2 * z) - log 2) (by
        rw [exp_log (pow_ne_zero 2 hz), exp_two_mul_log_sqrt_two_mul_sub_log_two hz]),
    kummerULog_neg_natCast_one_half_eq_hermite, exp_log (mul_ne_zero h2 hz), hs, pow_mul,
    ← mul_assoc, ← mul_pow, show (2⁻¹ : ℂ) ^ 2 * 2 = 2⁻¹ by norm_num]

/-! ### Kummer's function -/

/-- **DLMF 13.6.16**: `M(-n, ½, z²) = (-1)ⁿ n! / (2n)! · H_{2n}(z)` for every `z`, with Kummer's
function `M(a, b, z) = Γ(b) 𝐌(a, b, z)` and `H_n(z) = √2ⁿ He_n(√2 z)`. -/
theorem Gamma_one_half_mul_regularizedHGFun_neg_natCast_eq_hermite (n : ℕ) (z : ℂ) :
    Gamma (1 / 2) * regularizedHGFun {-(n : ℂ)} {1 / 2} (z ^ 2) =
      (-1) ^ n * n ! / (2 * n)! *
        ((√2 : ℂ) ^ (2 * n) * aeval (√2 * z) (hermite (2 * n))) := by
  have hL : Continuous fun z : ℂ => Gamma (1 / 2) * regularizedHGFun {-(n : ℂ)} {1 / 2} (z ^ 2) :=
    continuous_const.mul (continuous_const.regularizedHGFun_singleton continuous_const
      (continuous_pow 2))
  have hR : Continuous fun z : ℂ => (-1) ^ n * n ! / (2 * n)! *
      ((√2 : ℂ) ^ (2 * n) * aeval (√2 * z) (hermite (2 * n))) :=
    continuous_const.mul (continuous_const.mul
      ((Polynomial.continuous_aeval _).comp (continuous_const.mul continuous_id)))
  -- both sides are continuous, so it suffices to prove the identity for `z ≠ 0`
  refine congrFun (hL.ext_on (dense_compl_singleton 0) hR fun z hz => ?_) z
  have hz : z ≠ 0 := hz
  have hb : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -k := fun k hk => by
    have h := congrArg re hk
    norm_num at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hU := (kummerU_neg_nat n (1 / 2) (pow_ne_zero 2 hz)).2 hb
  rw [kummerU_neg_natCast_one_half_eq_hermite n hz] at hU
  have hP := ascPochhammer_eval_one_half_mul_four_pow_mul_factorial (K := ℂ) n
  have hf : ((2 * n)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h4 : (2⁻¹ : ℂ) ^ (2 * n) * 4 ^ n = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_mul_eq_mul_div, eq_div_iff hf]
  set X := Gamma (1 / 2) * regularizedHGFun {-(n : ℂ)} {1 / 2} (z ^ 2)
  set H := (√2 : ℂ) ^ (2 * n) * aeval (√2 * z) (hermite (2 * n))
  set P := (ascPochhammer ℂ n).eval (1 / 2)
  linear_combination (-X) * hP - ((-1) ^ n * 4 ^ n * n !) * hU + ((-1) ^ n * n ! * H) * h4 -
    (X * P * 4 ^ n * n !) * hsq

/-- **DLMF 13.6.17**: `M(-n, 3/2, z²) = (-1)ⁿ n! / ((2n + 1)! · 2z) · H_{2n+1}(z)` for `z ≠ 0`,
with Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)` and `H_n(z) = √2ⁿ He_n(√2 z)`. -/
theorem Gamma_three_halves_mul_regularizedHGFun_neg_natCast_eq_hermite (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    Gamma (3 / 2) * regularizedHGFun {-(n : ℂ)} {3 / 2} (z ^ 2) =
      (-1) ^ n * n ! / ((2 * n + 1)! * (2 * z)) *
        ((√2 : ℂ) ^ (2 * n + 1) * aeval (√2 * z) (hermite (2 * n + 1))) := by
  have hb : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -k := fun k hk => by
    have h := congrArg re hk
    norm_num at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hU := (kummerU_neg_nat n (3 / 2) (pow_ne_zero 2 hz)).2 hb
  rw [kummerU_neg_natCast_three_halves_eq_hermite n hz] at hU
  have hP := ascPochhammer_eval_three_halves_mul_four_pow_mul_factorial (K := ℂ) n
  have hf : ((2 * n + 1)! : ℂ) * (2 * z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (mul_ne_zero two_ne_zero hz)
  have h4 : (2⁻¹ : ℂ) ^ (2 * n + 1) * 4 ^ n * 2 = 1 := by
    rw [pow_succ, pow_mul, show (2⁻¹ : ℂ) ^ 2 = 4⁻¹ by norm_num, inv_pow]
    field_simp
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  rw [div_mul_eq_mul_div, eq_div_iff hf]
  set X := Gamma (3 / 2) * regularizedHGFun {-(n : ℂ)} {3 / 2} (z ^ 2)
  set H := (√2 : ℂ) ^ (2 * n + 1) * aeval (√2 * z) (hermite (2 * n + 1))
  set P := (ascPochhammer ℂ n).eval (3 / 2)
  linear_combination (-X * 2 * z) * hP - ((-1) ^ n * 4 ^ n * n ! * 2 * z) * hU +
    ((-1) ^ n * n ! * H * z * z⁻¹) * h4 - (2 * z * X * P * 4 ^ n * n !) * hsq +
    ((-1) ^ n * n ! * H) * hzz

end Complex
