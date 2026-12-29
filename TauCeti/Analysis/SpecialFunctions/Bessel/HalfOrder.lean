/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Bessel and Hankel functions of order `±1/2`, and `Y` at half-odd orders

At the orders `±1/2` the Bessel and Hankel functions are elementary (DLMF 10.16.1, 10.16.2,
10.39.1): off the
negative real axis (`arg z ≠ π`, which includes `z = 0`, where both sides are `0` with the
junk value `0^{1/2} = 0`), with principal powers,

`J_{1/2}(z) = (2/(πz))^{1/2} sin z`,    `J_{−1/2}(z) = (2/(πz))^{1/2} cos z`,
`Y_{1/2}(z) = −(2/(πz))^{1/2} cos z`,   `Y_{−1/2}(z) = (2/(πz))^{1/2} sin z`,
`I_{−1/2}(z) = (2/(πz))^{1/2} cosh z`,
`H⁽¹⁾_{1/2}(z) = −i (2/(πz))^{1/2} e^{iz}`,   `H⁽²⁾_{1/2}(z) = i (2/(πz))^{1/2} e^{−iz}`,
`H⁽¹⁾_{−1/2}(z) = (2/(πz))^{1/2} e^{iz}`,     `H⁽²⁾_{−1/2}(z) = (2/(πz))^{1/2} e^{−iz}`
(DLMF 10.16.2).

The `₀F₁` series at the parameters `1/2` and `3/2` are `cosh` and `sinh`
(`TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/SquareArgument.lean`), which gives
the forms with the denominator `√π (z/2)^{1/2}` on all of `ℂ`; off the negative real axis the
prefactor is `(2/(πz))^{1/2}` by `Complex.two_div_pi_mul_cpow_one_half`. Since `±1/2` is not an
integer, `Y_{±1/2}` is the quotient DLMF 10.2.3, with `cos(±π/2) = 0` and `sin(±π/2) = ±1`, so
`Y_{1/2} = −J_{−1/2}` and `Y_{−1/2} = J_{1/2}` on all of `ℂ`. More generally, at the
half-odd orders `m + 1/2` with `m ∈ ℤ`, `cos((m + 1/2)π) = 0` and `sin((m + 1/2)π) = (−1)ᵐ`
give `Y_{m+1/2} = (−1)^{m+1} J_{−m−1/2}`; for `n ∈ ℕ` this reads
`Y_{n+1/2} = (−1)^{n+1} J_{−n−1/2}` and `Y_{−n−1/2} = (−1)ⁿ J_{n+1/2}`, which relate the
spherical Bessel functions to `J` and `Y`. The order `1/2` of `I` is `Complex.besselI_one_half`.

## Main results

* `Complex.besselJ_one_half_eq_sin_div`, `Complex.besselJ_one_half`: `J_{1/2}`;
* `Complex.besselJ_neg_one_half_eq_cos_div`, `Complex.besselJ_neg_one_half`: `J_{−1/2}`;
* `Complex.besselY_one_half_eq_neg_besselJ`, `Complex.besselY_one_half`: `Y_{1/2} = −J_{−1/2}`;
* `Complex.besselY_neg_one_half_eq_besselJ`, `Complex.besselY_neg_one_half`:
  `Y_{−1/2} = J_{1/2}`;
* `Complex.besselY_intCast_add_one_half_eq_besselJ`: `Y_{m+1/2} = (−1)^{m+1} J_{−m−1/2}` for
  `m ∈ ℤ`;
* `Complex.besselY_natCast_add_one_half_eq_besselJ`,
  `Complex.besselY_neg_natCast_add_one_half_eq_besselJ`: `Y_{±(n+1/2)}` through `J_{∓(n+1/2)}`;
* `Complex.besselI_neg_one_half_eq_cosh_div`, `Complex.besselI_neg_one_half`,
  `Real.besselI_neg_one_half`: `I_{−1/2}`;
* `Complex.hankelH1_one_half_eq_exp_div`, `Complex.hankelH2_one_half_eq_exp_div`,
  `Complex.hankelH1_neg_one_half_eq_exp_div`, `Complex.hankelH2_neg_one_half_eq_exp_div`: the
  Hankel functions of order `±1/2` on all of `ℂ`, with the denominator `√π (z/2)^{1/2}`;
* `Complex.hankelH1_one_half`, `Complex.hankelH2_one_half`, `Complex.hankelH1_neg_one_half`,
  `Complex.hankelH2_neg_one_half`: the same off the negative real axis, with the prefactor
  `(2/(πz))^{1/2}` (DLMF 10.16.2).

## References

* NIST Digital Library of Mathematical Functions, 10.2.3, 10.16.1, 10.16.2 and 10.39.1,
  <https://dlmf.nist.gov/10.16>, <https://dlmf.nist.gov/10.39>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.3)–(4.6.4) and (4.12.4)–(4.12.5).

The statements are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/Bessel/RegularizedSeries.lean` (`besselJ_half`, `besselJ_neg_half`) and
`DLMF/Bessel/Elementary.lean` (`besselY_half_eq`, `besselY_neg_half_eq`, `besselY_half`,
`besselY_neg_half`, `hankelH1_half`, `hankelH2_half`, `hankelH1_neg_half`, `hankelH2_neg_half`);
the proofs follow main's `Complex.besselI_one_half`.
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

/-- At every complex argument, `Y_{m+1/2}(z) = (−1)^{m+1} J_{−m−1/2}(z)` for an integer `m`:
in the quotient DLMF 10.2.3, `cos((m + 1/2)π) = 0` and `sin((m + 1/2)π) = (−1)ᵐ`. -/
theorem besselY_intCast_add_one_half_eq_besselJ (m : ℤ) (z : ℂ) :
    besselY (m + 1 / 2) z = (-1) ^ (m + 1) * besselJ (-(m + 1 / 2)) z := by
  rw [besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr fun k h =>
      TauCeti.intCast_add_one_half_ne_intCast m k h.symm)),
    cos_intCast_add_one_half_mul_pi, sin_intCast_add_one_half_mul_pi,
    div_eq_iff (zpow_ne_zero _ (by norm_num)), zpow_add_one₀ (by norm_num)]
  linear_combination besselJ (-(m + 1 / 2)) z * TauCeti.neg_one_zpow_mul_neg_one_zpow (β := ℂ) m

/-- At every complex argument, `Y_{n+1/2}(z) = (−1)^{n+1} J_{−n−1/2}(z)` for a natural number `n`,
the case `m = n` of `Complex.besselY_intCast_add_one_half_eq_besselJ`. -/
theorem besselY_natCast_add_one_half_eq_besselJ (n : ℕ) (z : ℂ) :
    besselY (n + 1 / 2) z = (-1) ^ (n + 1) * besselJ (-(n + 1 / 2)) z := by
  exact_mod_cast besselY_intCast_add_one_half_eq_besselJ n z

/-- At every complex argument, `Y_{−n−1/2}(z) = (−1)ⁿ J_{n+1/2}(z)` for a natural number `n`,
the case `m = −n − 1` of `Complex.besselY_intCast_add_one_half_eq_besselJ`. -/
theorem besselY_neg_natCast_add_one_half_eq_besselJ (n : ℕ) (z : ℂ) :
    besselY (-(n + 1 / 2)) z = (-1) ^ n * besselJ (n + 1 / 2) z := by
  have h := besselY_intCast_add_one_half_eq_besselJ (-n - 1) z
  rw [sub_add_cancel, zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one] at h
  push_cast at h
  convert h using 3 <;> ring

/-- At every complex argument, `Y_{1/2}(z) = −J_{−1/2}(z)`: in the quotient DLMF 10.2.3,
`cos(π/2) = 0` and `sin(π/2) = 1`. -/
theorem besselY_one_half_eq_neg_besselJ (z : ℂ) : besselY (1 / 2) z = -besselJ (-(1 / 2)) z := by
  simpa using besselY_natCast_add_one_half_eq_besselJ 0 z

/-- At every complex argument, `Y_{−1/2}(z) = J_{1/2}(z)`: in the quotient DLMF 10.2.3,
`cos(−π/2) = 0` and `sin(−π/2) = −1`. -/
theorem besselY_neg_one_half_eq_besselJ (z : ℂ) : besselY (-(1 / 2)) z = besselJ (1 / 2) z := by
  simpa using besselY_neg_natCast_add_one_half_eq_besselJ 0 z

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

/-- At every complex argument, `H⁽¹⁾_{1/2}(z) = −i e^{iz} / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.16.2). The quotient is totalized to zero at `z = 0`. -/
theorem hankelH1_one_half_eq_exp_div (z : ℂ) :
    hankelH1 (1 / 2) z = -I * exp (I * z) / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rw [hankelH1_def, besselY_one_half_eq_neg_besselJ, besselJ_one_half_eq_sin_div,
    besselJ_neg_one_half_eq_cos_div, mul_comm I z, exp_mul_I]
  linear_combination sin z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) * I_sq

/-- At every complex argument, `H⁽²⁾_{1/2}(z) = i e^{−iz} / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.16.2). The quotient is totalized to zero at `z = 0`. -/
theorem hankelH2_one_half_eq_exp_div (z : ℂ) :
    hankelH2 (1 / 2) z = I * exp (-I * z) / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rw [hankelH2_def, besselY_one_half_eq_neg_besselJ, besselJ_one_half_eq_sin_div,
    besselJ_neg_one_half_eq_cos_div, neg_mul, mul_comm I z, ← neg_mul, exp_mul_I, cos_neg, sin_neg]
  linear_combination sin z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) * I_sq

/-- At every complex argument, `H⁽¹⁾_{−1/2}(z) = e^{iz} / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.16.2). The quotient is totalized to zero at `z = 0`. -/
theorem hankelH1_neg_one_half_eq_exp_div (z : ℂ) :
    hankelH1 (-(1 / 2)) z = exp (I * z) / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rw [hankelH1_def, besselY_neg_one_half_eq_besselJ, besselJ_one_half_eq_sin_div,
    besselJ_neg_one_half_eq_cos_div, mul_comm I z, exp_mul_I]
  ring

/-- At every complex argument, `H⁽²⁾_{−1/2}(z) = e^{−iz} / (√π (z/2)^{1/2})`, with the principal
power (DLMF 10.16.2). The quotient is totalized to zero at `z = 0`. -/
theorem hankelH2_neg_one_half_eq_exp_div (z : ℂ) :
    hankelH2 (-(1 / 2)) z = exp (-I * z) / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rw [hankelH2_def, besselY_neg_one_half_eq_besselJ, besselJ_one_half_eq_sin_div,
    besselJ_neg_one_half_eq_cos_div, neg_mul, mul_comm I z, ← neg_mul, exp_mul_I, cos_neg, sin_neg]
  ring

/-- Off the negative real axis, `H⁽¹⁾_{1/2}(z) = −i (2/(πz))^{1/2} e^{iz}`, with the principal
power (DLMF 10.16.2). -/
theorem hankelH1_one_half {z : ℂ} (hz : z.arg ≠ π) :
    hankelH1 (1 / 2) z = -I * (2 / (π * z)) ^ (1 / 2 : ℂ) * exp (I * z) := by
  rw [two_div_pi_mul_cpow_one_half hz, hankelH1_one_half_eq_exp_div]
  ring

/-- Off the negative real axis, `H⁽²⁾_{1/2}(z) = i (2/(πz))^{1/2} e^{−iz}`, with the principal
power (DLMF 10.16.2). -/
theorem hankelH2_one_half {z : ℂ} (hz : z.arg ≠ π) :
    hankelH2 (1 / 2) z = I * (2 / (π * z)) ^ (1 / 2 : ℂ) * exp (-I * z) := by
  rw [two_div_pi_mul_cpow_one_half hz, hankelH2_one_half_eq_exp_div]
  ring

/-- Off the negative real axis, `H⁽¹⁾_{−1/2}(z) = (2/(πz))^{1/2} e^{iz}`, with the principal
power (DLMF 10.16.2). -/
theorem hankelH1_neg_one_half {z : ℂ} (hz : z.arg ≠ π) :
    hankelH1 (-(1 / 2)) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * exp (I * z) := by
  rw [two_div_pi_mul_cpow_one_half hz, hankelH1_neg_one_half_eq_exp_div, div_eq_mul_one_div,
    mul_comm]

/-- Off the negative real axis, `H⁽²⁾_{−1/2}(z) = (2/(πz))^{1/2} e^{−iz}`, with the principal
power (DLMF 10.16.2). -/
theorem hankelH2_neg_one_half {z : ℂ} (hz : z.arg ≠ π) :
    hankelH2 (-(1 / 2)) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * exp (-I * z) := by
  rw [two_div_pi_mul_cpow_one_half hz, hankelH2_neg_one_half_eq_exp_div, div_eq_mul_one_div,
    mul_comm]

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
