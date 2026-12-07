/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Bessel functions of order `±1/2`

At the orders `±1/2` the Bessel functions are elementary (DLMF 10.16.1, 10.39.1): off the
negative real axis (`arg z ≠ π`, which includes `z = 0`, where both sides are `0` with the
junk value `0^{1/2} = 0`), with principal powers,

`J_{1/2}(z) = (2/(πz))^{1/2} sin z`,    `J_{−1/2}(z) = (2/(πz))^{1/2} cos z`,
`Y_{1/2}(z) = −(2/(πz))^{1/2} cos z`,   `Y_{−1/2}(z) = (2/(πz))^{1/2} sin z`,
`I_{−1/2}(z) = (2/(πz))^{1/2} cosh z`.

The `₀F₁` series at the parameters `1/2` and `3/2` are `cosh` and `sinh`
(`TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/SquareArgument.lean`), which gives
the forms with the denominator `√π (z/2)^{1/2}` on all of `ℂ`; off the negative real axis the
prefactor is `(2/(πz))^{1/2}` by `Complex.two_div_pi_mul_cpow_one_half`. Since `±1/2` is not an
integer, `Y_{±1/2}` is the quotient DLMF 10.2.3, with `cos(±π/2) = 0` and `sin(±π/2) = ±1`, so
`Y_{1/2} = −J_{−1/2}` and `Y_{−1/2} = J_{1/2}` on all of `ℂ`. More generally, at the orders
`±(n + 1/2)` with `n ∈ ℕ`, `cos((n + 1/2)π) = 0` and `sin((n + 1/2)π) = (−1)ⁿ` give
`Y_{n+1/2} = (−1)^{n+1} J_{−n−1/2}` and `Y_{−n−1/2} = (−1)ⁿ J_{n+1/2}`, which relate the spherical
Bessel functions to `J` and `Y`. The order `1/2` of `I` is `Complex.besselI_one_half`.

## Main results

* `Complex.besselJ_one_half_eq_sin_div`, `Complex.besselJ_one_half`: `J_{1/2}`;
* `Complex.besselJ_neg_one_half_eq_cos_div`, `Complex.besselJ_neg_one_half`: `J_{−1/2}`;
* `Complex.besselY_one_half_eq_neg_besselJ`, `Complex.besselY_one_half`: `Y_{1/2} = −J_{−1/2}`;
* `Complex.besselY_neg_one_half_eq_besselJ`, `Complex.besselY_neg_one_half`:
  `Y_{−1/2} = J_{1/2}`;
* `Complex.besselY_natCast_add_one_half_eq_besselJ`,
  `Complex.besselY_neg_natCast_add_one_half_eq_besselJ`: `Y_{±(n+1/2)}` through `J_{∓(n+1/2)}`;
* `Complex.besselI_neg_one_half_eq_cosh_div`, `Complex.besselI_neg_one_half`,
  `Real.besselI_neg_one_half`: `I_{−1/2}`.

## References

* NIST Digital Library of Mathematical Functions, 10.2.3, 10.16.1 and 10.39.1,
  <https://dlmf.nist.gov/10.16>, <https://dlmf.nist.gov/10.39>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.3)–(4.6.4) and (4.12.4)–(4.12.5).

The statements are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/Bessel/RegularizedSeries.lean` (`besselJ_half`, `besselJ_neg_half`) and
`DLMF/Bessel/Elementary.lean` (`besselY_half_eq`, `besselY_neg_half_eq`, `besselY_half`,
`besselY_neg_half`); the proofs follow main's `Complex.besselI_one_half`.
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- At every complex argument, `J_{1/2}(z) = sin z / (√π (z/2)^{1/2})`, with the principal power
(DLMF 10.16.1). The quotient is totalized to zero at `z = 0`. -/
theorem besselJ_one_half_eq_sin_div (z : ℂ) :
    besselJ (1 / 2) z = sin z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · norm_num [besselJ_zero]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz₀ two_ne_zero))
  have hp : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, Nat.cast_ofNat, pow_two] using
      cpow_nat_inv_pow (z / 2) (n := 2) (by decide)
  -- `-(z/2)² = (iz)²/4` and `sinh (iz) = i sin z`.
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (z * I)
  rw [sinh_mul_I, show (z * I) ^ 2 / 4 = -(z / 2) ^ 2 by ring_nf; rw [I_sq]; ring,
    Gamma_one_half_eq_sqrt] at h
  have h' : (√π : ℝ) * (z / 2) * regularizedHGFun 0 {3 / 2} (-(z / 2) ^ 2) = sin z :=
    mul_right_cancel₀ I_ne_zero (by linear_combination h)
  simp only [besselJ_def]
  -- write the parameter `1/2 + 1` of the series as `3/2`, the parameter in `h'`
  rw [eq_div_iff (mul_ne_zero hs hq), show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
  linear_combination ((√π : ℝ) * regularizedHGFun 0 {3 / 2} (-(z / 2) ^ 2)) * hp + h'

/-- Off the negative real axis, `J_{1/2}(z) = (2/(πz))^{1/2} sin z`, with the principal power
(DLMF 10.16.1). -/
theorem besselJ_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselJ (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sin z := by
  rw [two_div_pi_mul_cpow_one_half hz,
    besselJ_one_half_eq_sin_div, div_eq_mul_one_div, mul_comm]

/-- At every complex argument, `J_{−1/2}(z) = cos z / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.16.1). The quotient is totalized to zero at `z = 0`, where both sides vanish. -/
theorem besselJ_neg_one_half_eq_cos_div (z : ℂ) :
    besselJ (-(1 / 2)) z = cos z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  -- `-(z/2)² = (iz)²/4` and `cosh (iz) = cos z`.
  have h := Gamma_one_half_mul_regularizedHGFun_sq_div_four (z * I)
  rw [cosh_mul_I, show (z * I) ^ 2 / 4 = -(z / 2) ^ 2 by ring_nf; rw [I_sq]; ring,
    Gamma_one_half_eq_sqrt] at h
  simp only [besselJ_def]
  -- write the parameter `-1/2 + 1` of the series as `1/2`, the parameter in `h`
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, cpow_neg, ← h]
  field_simp

/-- Off the negative real axis, `J_{−1/2}(z) = (2/(πz))^{1/2} cos z`, with the principal power
(DLMF 10.16.1). -/
theorem besselJ_neg_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselJ (-(1 / 2)) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * cos z := by
  rw [two_div_pi_mul_cpow_one_half hz,
    besselJ_neg_one_half_eq_cos_div, div_eq_mul_one_div, mul_comm]

/-- At every complex argument, `Y_{1/2}(z) = −J_{−1/2}(z)`: in the quotient DLMF 10.2.3,
`cos(π/2) = 0` and `sin(π/2) = 1`. -/
theorem besselY_one_half_eq_neg_besselJ (z : ℂ) : besselY (1 / 2) z = -besselJ (-(1 / 2)) z := by
  have hc : cos ((1 / 2 : ℂ) * π) = 0 := by rw [one_div_mul_eq_div, cos_pi_div_two]
  have hs : sin ((1 / 2 : ℂ) * π) = 1 := by rw [one_div_mul_eq_div, sin_pi_div_two]
  have hn : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := fun n h => TauCeti.ne_intCast_of_mem_Ioo_zero_one
    (δ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ n (by simpa using congrArg re h)
  rw [besselY_eq_div_sin hn, hc, hs]
  ring

/-- At every complex argument, `Y_{−1/2}(z) = J_{1/2}(z)`: in the quotient DLMF 10.2.3,
`cos(−π/2) = 0` and `sin(−π/2) = −1`. -/
theorem besselY_neg_one_half_eq_besselJ (z : ℂ) : besselY (-(1 / 2)) z = besselJ (1 / 2) z := by
  have hc : cos (-(1 / 2 : ℂ) * π) = 0 := by
    rw [neg_mul, cos_neg, one_div_mul_eq_div, cos_pi_div_two]
  have hs : sin (-(1 / 2 : ℂ) * π) = -1 := by
    rw [neg_mul, sin_neg, one_div_mul_eq_div, sin_pi_div_two]
  have hn : ∀ n : ℤ, -(1 / 2 : ℂ) ≠ n := fun n h => TauCeti.ne_intCast_of_mem_Ioo_zero_one
    (δ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (-n)
    (by simpa using congrArg (fun w => -re w) h)
  rw [besselY_eq_div_sin hn, hc, hs, neg_neg]
  ring

/-- Off the negative real axis, `Y_{1/2}(z) = −(2/(πz))^{1/2} cos z`, with the principal power
(DLMF 10.16.1). -/
theorem besselY_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselY (1 / 2) z = -((2 / (π * z)) ^ (1 / 2 : ℂ) * cos z) := by
  rw [besselY_one_half_eq_neg_besselJ, besselJ_neg_one_half hz]

/-- Off the negative real axis, `Y_{−1/2}(z) = (2/(πz))^{1/2} sin z`, with the principal power
(DLMF 10.16.1). -/
theorem besselY_neg_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselY (-(1 / 2)) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sin z := by
  rw [besselY_neg_one_half_eq_besselJ, besselJ_one_half hz]

/-- At every complex argument, `Y_{n+1/2}(z) = (−1)^{n+1} J_{−n−1/2}(z)` for a natural number `n`:
in the quotient DLMF 10.2.3, `cos((n + 1/2)π) = 0` and `sin((n + 1/2)π) = (−1)ⁿ`. -/
theorem besselY_natCast_add_one_half_eq_besselJ (n : ℕ) (z : ℂ) :
    besselY (n + 1 / 2) z = (-1) ^ (n + 1) * besselJ (-(n + 1 / 2)) z := by
  have hc : cos (((n : ℂ) + 1 / 2) * π) = 0 := by
    rw [add_mul, one_div_mul_eq_div, cos_add, cos_pi_div_two, sin_pi_div_two, sin_nat_mul_pi]
    ring
  have hs : sin (((n : ℂ) + 1 / 2) * π) = (-1) ^ n := by
    rw [add_mul, one_div_mul_eq_div, sin_add, cos_pi_div_two, sin_pi_div_two]
    simpa using cos_int_mul_pi n
  have hn : ∀ k : ℤ, (n : ℂ) + 1 / 2 ≠ k := fun k h => TauCeti.ne_intCast_of_mem_Ioo_zero_one
    (δ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (k - n)
    (by simpa [eq_sub_iff_add_eq, add_comm] using congrArg re h)
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  rw [besselY_eq_div_sin hn, hc, hs, div_eq_iff (pow_ne_zero _ (by norm_num))]
  linear_combination besselJ (-(n + 1 / 2)) z * h1

/-- At every complex argument, `Y_{−n−1/2}(z) = (−1)ⁿ J_{n+1/2}(z)` for a natural number `n`:
in the quotient DLMF 10.2.3, `cos((n + 1/2)π) = 0` and `sin(−(n + 1/2)π) = −(−1)ⁿ`. -/
theorem besselY_neg_natCast_add_one_half_eq_besselJ (n : ℕ) (z : ℂ) :
    besselY (-(n + 1 / 2)) z = (-1) ^ n * besselJ (n + 1 / 2) z := by
  have hc : cos (-((n : ℂ) + 1 / 2) * π) = 0 := by
    rw [neg_mul, cos_neg, add_mul, one_div_mul_eq_div, cos_add, cos_pi_div_two, sin_pi_div_two,
      sin_nat_mul_pi]
    ring
  have hs : sin (-((n : ℂ) + 1 / 2) * π) = -(-1) ^ n := by
    rw [neg_mul, sin_neg, add_mul, one_div_mul_eq_div, sin_add, cos_pi_div_two, sin_pi_div_two]
    simpa using cos_int_mul_pi n
  have hn : ∀ k : ℤ, -((n : ℂ) + 1 / 2) ≠ k := fun k h => TauCeti.ne_intCast_of_mem_Ioo_zero_one
    (δ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (-k - n)
    (by simpa [eq_sub_iff_add_eq, add_comm] using congrArg (fun w => -re w) h)
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  rw [besselY_eq_div_sin hn, hc, hs, neg_neg, div_eq_iff (neg_ne_zero.mpr
    (pow_ne_zero _ (by norm_num)))]
  linear_combination besselJ (n + 1 / 2) z * h1

/-- At every complex argument, `I_{−1/2}(z) = cosh z / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.39.1). The quotient is totalized to zero at `z = 0`, where both sides vanish. -/
theorem besselI_neg_one_half_eq_cosh_div (z : ℂ) :
    besselI (-(1 / 2)) z = cosh z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  -- match the argument `z²/4` and the parameter `-1/2 + 1` with those of the `₀F₁` lemma
  have h := Gamma_one_half_mul_regularizedHGFun_sq_div_four z
  rw [show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Gamma_one_half_eq_sqrt] at h
  rw [besselI_def, show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, cpow_neg, ← h]
  field_simp

/-- Off the negative real axis, `I_{−1/2}(z) = (2/(πz))^{1/2} cosh z`, with the principal power
(DLMF 10.39.1). -/
theorem besselI_neg_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselI (-(1 / 2)) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * cosh z := by
  rw [two_div_pi_mul_cpow_one_half hz,
    besselI_neg_one_half_eq_cosh_div, div_eq_mul_one_div, mul_comm]

end Complex

/-- The order-`−1/2` modified Bessel function satisfies `I_{−1/2}(x) = √(2/(πx)) cosh x`
(DLMF 10.39.1). Both sides vanish for `x ≤ 0` with the real totalizations. -/
theorem Real.besselI_neg_one_half (x : ℝ) :
    Real.besselI (-(1 / 2)) x = √(2 / (π * x)) * Real.cosh x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcos : Real.cos (-(1 / 2 : ℝ) * π) = 0 := by
      rw [neg_mul, Real.cos_neg, mul_comm, mul_one_div, Real.cos_pi_div_two]
    have hs : 2 / (π * x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx.le)
    have hp : (x / 2) ^ (-(1 / 2) : ℝ) = 0 := by
      rw [Real.rpow_def_of_neg (div_neg_of_neg_of_pos hx (by norm_num)), hcos, mul_zero]
    rw [Real.besselI_eq_rpow_mul, hp, Real.sqrt_eq_zero_of_nonpos hs, zero_mul, zero_mul]
  · norm_num [Real.besselI_zero]
  · rw [Real.besselI_eq_re_besselI]
    push_cast
    rw [Complex.besselI_neg_one_half
        (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr hx)),
      Complex.two_div_pi_mul_ofReal_cpow_one_half hx.le, ← Complex.ofReal_cosh,
      ← Complex.ofReal_mul, Complex.ofReal_re]
