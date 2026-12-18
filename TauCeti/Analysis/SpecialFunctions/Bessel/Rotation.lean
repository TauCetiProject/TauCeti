/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Bessel functions across the cut: rotation of the argument and conjugation

With the principal power, `J_ν(z) = (z / 2)^ν 𝐅(ν + 1, −(z / 2)²)` and
`I_ν(z) = (z / 2)^ν 𝐅(ν + 1, (z / 2)²)`, where the regularized series `𝐅` is entire and depends
on `z` only through `z²`. So a rotation of the argument by a multiple of `π` changes `J_ν` and
`I_ν` only through the power `(z / 2)^ν`:

`J_ν(z e^{mπi}) = e^{mνπi} J_ν(z)`,   `I_ν(z e^{mπi}) = e^{mνπi} I_ν(z)`   (DLMF 10.11.1, 10.34.1),

for an integer `m` and every `z` for which `z e^{mπi}` has the principal argument `arg z + mπ`.
In terms of `−z`, which is the only nontrivial case for principal values: `J_ν(−z) = e^{νπi} J_ν(z)`
for `arg z ≤ 0`, and `J_ν(−z) = e^{−νπi} J_ν(z)` for `0 < arg z`, and likewise for `I_ν`. On the
negative real axis, where `arg z = π`, this gives the values of `J_ν` and `I_ν` on the cut in
terms of those on the positive real axis.

Since `Y_ν = (J_ν cos νπ − J_{−ν}) / sin νπ` off the integers, the rotation of `J_{±ν}` gives that
of `Y_ν`, which picks up a multiple of `J_ν`:

`Y_ν(z e^{mπi}) = e^{−mνπi} Y_ν(z) + 2i sin(mνπ) cot(νπ) J_ν(z)`          (DLMF 10.11.2).

In terms of `−z` this is `Y_ν(−z) = e^{∓νπi} Y_ν(z) ± 2i cos(νπ) J_ν(z)`, with the upper signs for
`arg z ≤ 0` and the lower signs for `0 < arg z`. Both sides of this form are entire in `ν`, so it
holds at the integer orders too, by continuity in the order; at an integer order `n` it gives
`Y_n(z e^{mπi}) = (−1)^{mn} (Y_n(z) + 2im J_n(z))` (DLMF 10.11.6). The Hankel functions
`H⁽¹⁾_ν = J_ν + i Y_ν` and `H⁽²⁾_ν = J_ν − i Y_ν` follow: for instance
`H⁽¹⁾_ν(−z) = −e^{−νπi} H⁽²⁾_ν(z)` for `arg z ≤ 0` and `H⁽²⁾_ν(−z) = −e^{νπi} H⁽¹⁾_ν(z)` for
`0 < arg z` (DLMF 10.11.5). For `z ≠ 0`, the hypothesis that `z e^{mπi}` has the principal argument
`arg z + mπ` allows only `m ∈ {−1, 0, 1}`
(`TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I`), so `z e^{mπi}` is `z` or
`−z`.

Conjugation: `J`, `Y` and `I` at the conjugate order and the conjugate argument are the
conjugates of their values, off the negative real axis; for a real order this is
`J_ν(conj z) = conj J_ν(z)` and likewise for `Y_ν` and `I_ν` (DLMF 10.11.9, 10.34.7). For an integer
order the formulas for `J_n` and `I_n` hold for every `z`. Conjugation exchanges the two Hankel
functions (DLMF 10.11.9).

## Main results

* `Complex.besselJ_mul_exp_int_mul_pi_mul_I`, `Complex.besselI_mul_exp_int_mul_pi_mul_I`:
  DLMF 10.11.1 and 10.34.1.
* `Complex.besselJ_neg_of_arg_nonpos`, `Complex.besselJ_neg_of_arg_pos`,
  `Complex.besselI_neg_of_arg_nonpos`, `Complex.besselI_neg_of_arg_pos`: the same in terms of
  `−z`, for every complex order (for an integer order see `Complex.besselJ_int_neg` in Mathlib
  and `Complex.besselI_int_neg` in `TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI`).
* `Complex.besselY_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.2, off the integer orders;
  `Complex.besselY_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.6, at an integer order.
* `Complex.besselY_neg_of_arg_nonpos`, `Complex.besselY_neg_of_arg_pos`: the same in terms of `−z`,
  for every complex order.
* `Complex.sin_mul_hankelH1_mul_exp_int_mul_pi_mul_I`,
  `Complex.sin_mul_hankelH2_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.3 and 10.11.4, for every order;
  `Complex.hankelH1_intCast_mul_exp_int_mul_pi_mul_I`,
  `Complex.hankelH2_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.11.7 and 10.11.8, at an integer
  order.
* `Complex.hankelH1_neg_of_arg_nonpos`, `Complex.hankelH2_neg_of_arg_pos`: DLMF 10.11.5;
  `Complex.hankelH2_neg_of_arg_nonpos`, `Complex.hankelH1_neg_of_arg_pos`: the other Hankel
  function at `−z`.
* `Complex.besselJ_conj`, `Complex.besselY_conj`, `Complex.besselI_conj`: conjugation of the order
  and the argument together, off the negative real axis; `Complex.besselJ_ofReal_conj`,
  `Complex.besselY_ofReal_conj`, `Complex.besselI_ofReal_conj` for a real order (DLMF 10.11.9,
  10.34.7).
* `Complex.besselJ_intCast_conj`, `Complex.besselI_intCast_conj`: for an integer order, at every
  argument.
* `Complex.hankelH1_conj`, `Complex.hankelH2_conj`: conjugation exchanges `H⁽¹⁾` and `H⁽²⁾`, off
  the negative real axis (DLMF 10.11.9).

## References

* *NIST Digital Library of Mathematical Functions*, 10.11.1–10.11.9, 10.34.1 and 10.34.7,
  <https://dlmf.nist.gov/10.11>, <https://dlmf.nist.gov/10.34>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2, (9.10),
  p. 57, Ch. 7, (4.13)–(4.14), p. 239, Ex. 5.3, p. 244, and Ex. 8.2, p. 253.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.22), p. 232, and (9.27), p. 233.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-! ### Rotation of the argument by a multiple of `π` -/

/-- The power `(z e^{mπi} / 2)^ν` is `e^{mνπi} (z / 2)^ν` when `z e^{mπi}` has the principal
argument `arg z + mπ`. -/
private theorem mul_exp_int_mul_pi_mul_I_div_two_cpow (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    (z * exp (m * π * I) / 2) ^ ν = exp (m * ν * π * I) * (z / 2) ^ ν := by
  have harg : arg (z / 2 * exp ((m * π : ℝ) * I)) = arg (z / 2) + m * π := by
    rw [div_mul_eq_mul_div, arg_div_ofNat, arg_div_ofNat]
    push_cast
    exact h
  have hpow := TauCeti.mul_exp_mul_I_cpow_of_arg_eq harg ν
  push_cast at hpow
  rw [mul_div_right_comm, hpow]
  congr 2
  ring

/-- The square `(z e^{mπi} / 2)²` is `(z / 2)²`. -/
private theorem mul_exp_int_mul_pi_mul_I_div_two_sq (z : ℂ) (m : ℤ) :
    (z * exp (m * π * I) / 2) ^ 2 = (z / 2) ^ 2 := by
  rw [div_pow, mul_pow, ← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (m * π * I) = m * (2 * π * I) by
    push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one, div_pow]

/-- **DLMF 10.11.1**: `J_ν(z e^{mπi}) = e^{mνπi} J_ν(z)` for an integer `m`, whenever `z e^{mπi}`
has the principal argument `arg z + mπ`. -/
theorem besselJ_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselJ ν (z * exp (m * π * I)) = exp (m * ν * π * I) * besselJ ν z := by
  rw [besselJ_def]
  -- Unfold the applications of the function in `besselJ_def`.
  simp only
  rw [mul_exp_int_mul_pi_mul_I_div_two_sq, mul_exp_int_mul_pi_mul_I_div_two_cpow ν h, mul_assoc]

/-- **DLMF 10.34.1**: `I_ν(z e^{mπi}) = e^{mνπi} I_ν(z)` for an integer `m`, whenever `z e^{mπi}`
has the principal argument `arg z + mπ`. -/
theorem besselI_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselI ν (z * exp (m * π * I)) = exp (m * ν * π * I) * besselI ν z := by
  rw [besselI_def, besselI_def, mul_exp_int_mul_pi_mul_I_div_two_sq,
    mul_exp_int_mul_pi_mul_I_div_two_cpow ν h, mul_assoc]

/-- `J_ν(−z) = e^{νπi} J_ν(z)` for `arg z ≤ 0` (DLMF 10.11.1 with `m = 1`). For `z ≠ 0`,
`−z` has the principal argument `arg z + π`. The formula also holds at `z = 0`, and on the
positive real axis, where `−z` is on the cut. -/
theorem besselJ_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz : arg z ≤ 0) :
    besselJ ν (-z) = exp (ν * π * I) * besselJ ν z := by
  simp only [besselJ_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_nonpos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- `J_ν(−z) = e^{−νπi} J_ν(z)` for `0 < arg z`, so that `−z` has the principal argument
`arg z − π` (DLMF 10.11.1 with `m = −1`). This includes the negative real axis. -/
theorem besselJ_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselJ ν (-z) = exp (-(ν * π * I)) * besselJ ν z := by
  simp only [besselJ_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_pos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- `I_ν(−z) = e^{νπi} I_ν(z)` for `arg z ≤ 0` (DLMF 10.34.1 with `m = 1`). For `z ≠ 0`,
`−z` has the principal argument `arg z + π`. The formula also holds at `z = 0`, and on the
positive real axis, where `−z` is on the cut. -/
theorem besselI_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz : arg z ≤ 0) :
    besselI ν (-z) = exp (ν * π * I) * besselI ν z := by
  simp only [besselI_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_nonpos (z := z / 2) (by rwa [arg_div_ofNat])]

/-- `I_ν(−z) = e^{−νπi} I_ν(z)` for `0 < arg z`, so that `−z` has the principal argument
`arg z − π` (DLMF 10.34.1 with `m = −1`). This includes the negative real axis. -/
theorem besselI_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselI ν (-z) = exp (-(ν * π * I)) * besselI ν z := by
  simp only [besselI_def, neg_div, neg_sq, mul_assoc,
    TauCeti.neg_cpow_of_arg_pos (z := z / 2) (by rwa [arg_div_ofNat])]

/-! ### Rotation of `Y_ν` and of the Hankel functions -/

/-- `Y_ν(−z) = e^{−νπi} Y_ν(z) + 2i cos(νπ) J_ν(z)` for `z ≠ 0` with `arg z ≤ 0` (DLMF 10.11.2
with `m = 1`), for every complex order. This includes the positive real axis, where `−z` is on
the cut. -/
theorem besselY_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    besselY ν (-z) = exp (-(ν * π * I)) * besselY ν z + 2 * I * cos (ν * π) * besselJ ν z := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hJ : Continuous fun ν : ℂ => besselJ ν z := (differentiable_besselJ_left hz₀).continuous
  have hY : Continuous fun ν : ℂ => besselY ν z := (differentiable_besselY_left hz₀).continuous
  have hY' : Continuous fun ν : ℂ => besselY ν (-z) :=
    (differentiable_besselY_left (neg_ne_zero.mpr hz₀)).continuous
  have hg : Continuous fun ν : ℂ =>
      exp (-(ν * π * I)) * besselY ν z + 2 * I * cos (ν * π) * besselJ ν z :=
    ((continuous_exp.comp (((continuous_id.mul continuous_const).mul continuous_const).neg)).mul
      hY).add ((continuous_const.mul (continuous_cos.comp
        (continuous_id.mul continuous_const))).mul hJ)
  refine congrFun (Continuous.ext_on dense_integerComplement hY' hg fun ν hν => ?_) ν
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν
  simp only [besselY_eq_div_sin hν, besselJ_neg_of_arg_nonpos _ hz]
  rw [show -ν * π * I = -(ν * π) * I by ring, show -(ν * π * I) = -(ν * π) * I by ring,
    show ν * π * I = (ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  field_simp
  ring

/-- `Y_ν(−z) = e^{νπi} Y_ν(z) − 2i cos(νπ) J_ν(z)` for `0 < arg z` (DLMF 10.11.2 with `m = −1`),
for every complex order. This includes the negative real axis. -/
theorem besselY_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselY ν (-z) = exp (ν * π * I) * besselY ν z - 2 * I * cos (ν * π) * besselJ ν z := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp at hz
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hJ : Continuous fun ν : ℂ => besselJ ν z := (differentiable_besselJ_left hz₀).continuous
  have hY : Continuous fun ν : ℂ => besselY ν z := (differentiable_besselY_left hz₀).continuous
  have hY' : Continuous fun ν : ℂ => besselY ν (-z) :=
    (differentiable_besselY_left (neg_ne_zero.mpr hz₀)).continuous
  have hg : Continuous fun ν : ℂ =>
      exp (ν * π * I) * besselY ν z - 2 * I * cos (ν * π) * besselJ ν z :=
    ((continuous_exp.comp ((continuous_id.mul continuous_const).mul continuous_const)).mul
      hY).sub ((continuous_const.mul (continuous_cos.comp
        (continuous_id.mul continuous_const))).mul hJ)
  refine congrFun (Continuous.ext_on dense_integerComplement hY' hg fun ν hν => ?_) ν
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν
  simp only [besselY_eq_div_sin hν, besselJ_neg_of_arg_pos _ hz]
  rw [show -(-ν * π * I) = (ν * π) * I by ring, show -(ν * π * I) = -(ν * π) * I by ring,
    show ν * π * I = (ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  field_simp
  ring

/-- **DLMF 10.11.2**: off the integer orders,
`Y_ν(z e^{mπi}) = e^{−mνπi} Y_ν(z) + 2i sin(mνπ) cot(νπ) J_ν(z)` for an integer `m`, whenever
`z e^{mπi}` has the principal argument `arg z + mπ`. At an integer order see
`Complex.besselY_intCast_mul_exp_int_mul_pi_mul_I`. -/
theorem besselY_mul_exp_int_mul_pi_mul_I {ν : ℂ} (hν : ν ∈ integerComplement) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselY ν (z * exp (m * π * I)) = exp (-(m * ν * π * I)) * besselY ν z +
      2 * I * sin (m * ν * π) * cot (ν * π) * besselJ ν z := by
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν
  rw [besselY_eq_div_sin hν, besselY_eq_div_sin hν, besselJ_mul_exp_int_mul_pi_mul_I ν h,
    besselJ_mul_exp_int_mul_pi_mul_I (-ν) h, cot_eq_cos_div_sin,
    show (m : ℂ) * -ν * π * I = -(m * ν * π) * I by ring,
    show -((m : ℂ) * ν * π * I) = -(m * ν * π) * I by ring,
    show (m : ℂ) * ν * π * I = (m * ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  field_simp
  ring

/-- **DLMF 10.11.6**: at an integer order `n`, `Y_n(z e^{mπi}) = (−1)^{mn} (Y_n(z) + 2im J_n(z))`
for an integer `m`, whenever `z e^{mπi}` has the principal argument `arg z + mπ`. -/
theorem besselY_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselY n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * (besselY n z + 2 * I * m * besselJ n z) := by
  have hc : cos (n * π) = (-1) ^ n := cos_int_mul_pi n
  have he : exp (n * π * I) = (-1) ^ n := by
    rw [exp_mul_I, hc, sin_int_mul_pi, zero_mul, add_zero]
  have he' : exp (-(n * π * I)) = (-1) ^ n := by
    rw [show -((n : ℂ) * π * I) = -(n * π) * I by ring, exp_mul_I, cos_neg, sin_neg, hc,
      sin_int_mul_pi, neg_zero, zero_mul, add_zero]
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz⟩ | ⟨rfl, hz⟩
  · simp
  · rw [show z * exp (((1 : ℤ) : ℂ) * π * I) = -z by simp, besselY_neg_of_arg_nonpos _ hz₀ hz,
      he', hc]
    simp only [one_mul, Int.cast_one]
    ring
  · rw [show z * exp (((-1 : ℤ) : ℂ) * π * I) = -z by simp [neg_mul, exp_neg],
      besselY_neg_of_arg_pos _ hz, he, hc, zpow_mul, zpow_neg_one, inv_neg_one]
    push_cast
    ring

/-- **DLMF 10.11.5**: `H⁽¹⁾_ν(−z) = −e^{−νπi} H⁽²⁾_ν(z)` for `z ≠ 0` with `arg z ≤ 0`, so that `−z`
is `z e^{πi}` with the principal argument `arg z + π`, for every complex order. -/
theorem hankelH1_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    hankelH1 ν (-z) = -exp (-(ν * π * I)) * hankelH2 ν z := by
  have hc : 2 * cos (ν * π) = exp (ν * π * I) + exp (-(ν * π * I)) := by rw [two_cos, neg_mul]
  rw [hankelH1_def, hankelH2_def, besselJ_neg_of_arg_nonpos ν hz,
    besselY_neg_of_arg_nonpos ν hz₀ hz]
  linear_combination (2 * cos (ν * π) * besselJ ν z) * I_sq - besselJ ν z * hc

/-- `H⁽²⁾_ν(−z) = e^{νπi} H⁽¹⁾_ν(z) + 2 cos(νπ) H⁽²⁾_ν(z)` for `z ≠ 0` with `arg z ≤ 0`
(DLMF 10.11.4 with `m = 1`), for every complex order. -/
theorem hankelH2_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    hankelH2 ν (-z) = exp (ν * π * I) * hankelH1 ν z + 2 * cos (ν * π) * hankelH2 ν z := by
  have hc : 2 * cos (ν * π) = exp (ν * π * I) + exp (-(ν * π * I)) := by rw [two_cos, neg_mul]
  rw [hankelH1_def, hankelH2_def, hankelH2_def, besselJ_neg_of_arg_nonpos ν hz,
    besselY_neg_of_arg_nonpos ν hz₀ hz]
  linear_combination (-2 * cos (ν * π) * besselJ ν z) * I_sq + I * besselY ν z * hc

/-- `H⁽¹⁾_ν(−z) = e^{−νπi} H⁽²⁾_ν(z) + 2 cos(νπ) H⁽¹⁾_ν(z)` for `0 < arg z` (DLMF 10.11.3 with
`m = −1`), for every complex order. -/
theorem hankelH1_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    hankelH1 ν (-z) = exp (-(ν * π * I)) * hankelH2 ν z + 2 * cos (ν * π) * hankelH1 ν z := by
  have hc : 2 * cos (ν * π) = exp (ν * π * I) + exp (-(ν * π * I)) := by rw [two_cos, neg_mul]
  rw [hankelH1_def, hankelH1_def, hankelH2_def, besselJ_neg_of_arg_pos ν hz,
    besselY_neg_of_arg_pos ν hz]
  linear_combination (-2 * cos (ν * π) * besselJ ν z) * I_sq - I * besselY ν z * hc

/-- **DLMF 10.11.5**: `H⁽²⁾_ν(−z) = −e^{νπi} H⁽¹⁾_ν(z)` for `0 < arg z`, so that `−z` is
`z e^{−πi}` with the principal argument `arg z − π`, for every complex order. -/
theorem hankelH2_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    hankelH2 ν (-z) = -exp (ν * π * I) * hankelH1 ν z := by
  have hc : 2 * cos (ν * π) = exp (ν * π * I) + exp (-(ν * π * I)) := by rw [two_cos, neg_mul]
  rw [hankelH1_def, hankelH2_def, besselJ_neg_of_arg_pos ν hz, besselY_neg_of_arg_pos ν hz]
  linear_combination (2 * cos (ν * π) * besselJ ν z) * I_sq - besselJ ν z * hc

/-- **DLMF 10.11.3**: `sin(νπ) H⁽¹⁾_ν(z e^{mπi}) = −sin((m − 1)νπ) H⁽¹⁾_ν(z) −
e^{−νπi} sin(mνπ) H⁽²⁾_ν(z)` for an integer `m`, whenever `z e^{mπi}` has the principal argument
`arg z + mπ`, for every complex order. -/
theorem sin_mul_hankelH1_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    sin (ν * π) * hankelH1 ν (z * exp (m * π * I)) =
      -sin ((m - 1) * ν * π) * hankelH1 ν z -
        exp (-(ν * π * I)) * sin (m * ν * π) * hankelH2 ν z := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz⟩ | ⟨rfl, hz⟩
  · rw [show (((0 : ℤ) : ℂ) - 1) * ν * π = -(ν * π) by push_cast; ring, sin_neg]
    simp
  · rw [show z * exp (((1 : ℤ) : ℂ) * π * I) = -z by simp, hankelH1_neg_of_arg_nonpos ν hz₀ hz,
      show (((1 : ℤ) : ℂ) - 1) * ν * π = 0 by push_cast; ring,
      show ((1 : ℤ) : ℂ) * ν * π = ν * π by push_cast; ring, sin_zero]
    ring
  · rw [show z * exp (((-1 : ℤ) : ℂ) * π * I) = -z by simp [neg_mul, exp_neg],
      hankelH1_neg_of_arg_pos ν hz,
      show (((-1 : ℤ) : ℂ) - 1) * ν * π = -(2 * (ν * π)) by push_cast; ring,
      show ((-1 : ℤ) : ℂ) * ν * π = -(ν * π) by push_cast; ring, sin_neg, sin_neg, sin_two_mul]
    ring

/-- **DLMF 10.11.4**: `sin(νπ) H⁽²⁾_ν(z e^{mπi}) = e^{νπi} sin(mνπ) H⁽¹⁾_ν(z) +
sin((m + 1)νπ) H⁽²⁾_ν(z)` for an integer `m`, whenever `z e^{mπi}` has the principal argument
`arg z + mπ`, for every complex order. -/
theorem sin_mul_hankelH2_mul_exp_int_mul_pi_mul_I (ν : ℂ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    sin (ν * π) * hankelH2 ν (z * exp (m * π * I)) =
      exp (ν * π * I) * sin (m * ν * π) * hankelH1 ν z +
        sin ((m + 1) * ν * π) * hankelH2 ν z := by
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz⟩ | ⟨rfl, hz⟩
  · rw [show (((0 : ℤ) : ℂ) + 1) * ν * π = ν * π by push_cast; ring]
    simp
  · rw [show z * exp (((1 : ℤ) : ℂ) * π * I) = -z by simp, hankelH2_neg_of_arg_nonpos ν hz₀ hz,
      show (((1 : ℤ) : ℂ) + 1) * ν * π = 2 * (ν * π) by push_cast; ring,
      show ((1 : ℤ) : ℂ) * ν * π = ν * π by push_cast; ring, sin_two_mul]
    ring
  · rw [show z * exp (((-1 : ℤ) : ℂ) * π * I) = -z by simp [neg_mul, exp_neg],
      hankelH2_neg_of_arg_pos ν hz,
      show (((-1 : ℤ) : ℂ) + 1) * ν * π = 0 by push_cast; ring,
      show ((-1 : ℤ) : ℂ) * ν * π = -(ν * π) by push_cast; ring, sin_neg, sin_zero]
    ring

/-- `J_n(z e^{mπi}) = (−1)^{mn} J_n(z)` at an integer order, under the hypothesis of
DLMF 10.11.1. -/
private theorem besselJ_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselJ n (z * exp (m * π * I)) = (-1) ^ (m * n) * besselJ n z := by
  rw [besselJ_mul_exp_int_mul_pi_mul_I _ h, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I]
  congr 2
  push_cast
  ring

/-- **DLMF 10.11.7**: at an integer order `n`,
`H⁽¹⁾_n(z e^{mπi}) = (−1)^{mn−1} ((m − 1) H⁽¹⁾_n(z) + m H⁽²⁾_n(z))` for an integer `m`, whenever
`z e^{mπi}` has the principal argument `arg z + mπ`. -/
theorem hankelH1_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    hankelH1 n (z * exp (m * π * I)) =
      (-1) ^ (m * n - 1) * ((m - 1) * hankelH1 n z + m * hankelH2 n z) := by
  rw [hankelH1_def, hankelH1_def, hankelH2_def, besselJ_intCast_mul_exp_int_mul_pi_mul_I n h,
    besselY_intCast_mul_exp_int_mul_pi_mul_I n h, zpow_sub₀ (by norm_num), zpow_one]
  linear_combination (2 * m * besselJ n z * (-1) ^ (m * n)) * I_sq

/-- **DLMF 10.11.8**: at an integer order `n`,
`H⁽²⁾_n(z e^{mπi}) = (−1)^{mn} (m H⁽¹⁾_n(z) + (m + 1) H⁽²⁾_n(z))` for an integer `m`, whenever
`z e^{mπi}` has the principal argument `arg z + mπ`. -/
theorem hankelH2_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    hankelH2 n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * (m * hankelH1 n z + (m + 1) * hankelH2 n z) := by
  rw [hankelH2_def, hankelH1_def, hankelH2_def, besselJ_intCast_mul_exp_int_mul_pi_mul_I n h,
    besselY_intCast_mul_exp_int_mul_pi_mul_I n h]
  linear_combination (-2 * m * besselJ n z * (-1) ^ (m * n)) * I_sq

/-! ### Conjugation -/

/-- The power `(z / 2)^ν` commutes with conjugation of `z` and `ν` together, off the negative
real axis. -/
private theorem conj_div_two_cpow_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    (conj z / 2) ^ conj ν = conj ((z / 2) ^ ν) := by
  have h := conj_cpow (z / 2) (conj ν) (by rwa [arg_div_ofNat])
  rwa [map_div₀, map_ofNat, conj_conj] at h

/-- `J` at the conjugate order and the conjugate argument is the conjugate of `J`, off the
negative real axis: `J_{conj ν}(conj z) = conj J_ν(z)`. -/
theorem besselJ_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselJ (conj ν) (conj z) = conj (besselJ ν z) := by
  have hF := regularizedHGFun_zero_singleton_conj (ν + 1) (-(z / 2) ^ 2)
  simp only [map_add, map_one, map_neg, map_pow, map_div₀, map_ofNat] at hF
  rw [besselJ_def]
  simp only [map_mul, conj_div_two_cpow_conj ν hz, hF]

/-- `I` at the conjugate order and the conjugate argument is the conjugate of `I`, off the
negative real axis: `I_{conj ν}(conj z) = conj I_ν(z)`. -/
theorem besselI_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselI (conj ν) (conj z) = conj (besselI ν z) := by
  have hF := regularizedHGFun_zero_singleton_conj (ν + 1) ((z / 2) ^ 2)
  simp only [map_add, map_one, map_pow, map_div₀, map_ofNat] at hF
  simp only [besselI_def, map_mul, conj_div_two_cpow_conj ν hz, hF]

/-- `Y` at the conjugate order and the conjugate argument is the conjugate of `Y`, off the
negative real axis: `Y_{conj ν}(conj z) = conj Y_ν(z)`. -/
theorem besselY_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselY (conj ν) (conj z) = conj (besselY ν z) := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · -- At an integer order, conjugate the derivatives of `J` in the order.
    obtain ⟨n, rfl⟩ := hν
    have hfun : (fun μ ↦ besselJ μ (conj z)) = conj ∘ (fun μ ↦ besselJ μ z) ∘ conj := by
      funext μ
      simpa using besselJ_conj (conj μ) hz
    rw [map_intCast, besselY_intCast, besselY_intCast, hfun, deriv_conj_conj]
    simp
  · have hν' : ν ∈ integerComplement := mem_integerComplement_iff.mpr hν
    have hν'' : conj ν ∈ integerComplement := mem_integerComplement_iff.mpr
      fun ⟨n, h⟩ ↦ hν ⟨n, by simpa using congrArg conj h⟩
    rw [besselY_eq_div_sin hν'', besselY_eq_div_sin hν', ← map_neg, besselJ_conj ν hz,
      besselJ_conj (-ν) hz]
    simp [← cos_conj, ← sin_conj]

/-- **DLMF 10.11.9 for `J`**: for a real order `ν`, `J_ν(conj z) = conj J_ν(z)` off the negative
real axis. -/
theorem besselJ_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselJ ν (conj z) = conj (besselJ ν z) := by
  simpa using besselJ_conj ν hz

/-- **DLMF 10.11.9 for `Y`**: for a real order `ν`, `Y_ν(conj z) = conj Y_ν(z)` off the negative
real axis. -/
theorem besselY_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselY ν (conj z) = conj (besselY ν z) := by
  simpa using besselY_conj ν hz

/-- **DLMF 10.34.7 for `I`**: for a real order `ν`, `I_ν(conj z) = conj I_ν(z)` off the negative
real axis. -/
theorem besselI_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselI ν (conj z) = conj (besselI ν z) := by
  simpa using besselI_conj ν hz

/-- For an integer order, `J_n(conj z) = conj J_n(z)` at every `z`. -/
theorem besselJ_intCast_conj (n : ℤ) (z : ℂ) : besselJ n (conj z) = conj (besselJ n z) := by
  wlog! hn : 0 ≤ n
  · have h := this (-n) z (by omega)
    rw [Int.cast_neg, besselJ_neg_int, besselJ_neg_int, map_mul, map_zpow₀, map_neg,
      map_one] at h
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) h
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hF := regularizedHGFun_zero_singleton_conj ((k : ℂ) + 1) (-(z / 2) ^ 2)
  simp only [map_add, map_one, map_neg, map_pow, map_div₀, map_ofNat, map_natCast] at hF
  rw [besselJ_def]
  simp only [Int.cast_natCast, cpow_natCast, map_mul, map_pow, map_div₀, map_ofNat, hF]

/-- For an integer order, `I_n(conj z) = conj I_n(z)` at every `z`. -/
theorem besselI_intCast_conj (n : ℤ) (z : ℂ) : besselI n (conj z) = conj (besselI n z) := by
  wlog! hn : 0 ≤ n
  · have h := this (-n) z (by omega)
    rwa [Int.cast_neg, besselI_neg_int, besselI_neg_int] at h
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hF := regularizedHGFun_zero_singleton_conj ((k : ℂ) + 1) ((z / 2) ^ 2)
  simp only [map_add, map_one, map_pow, map_div₀, map_ofNat, map_natCast] at hF
  simp only [besselI_def, Int.cast_natCast, cpow_natCast, map_mul, map_pow, map_div₀, map_ofNat,
    hF]

/-- `H⁽¹⁾` at the conjugate order and the conjugate argument is the conjugate of `H⁽²⁾`, off the
negative real axis: `H⁽¹⁾_{conj ν}(conj z) = conj H⁽²⁾_ν(z)` (DLMF 10.11.9). -/
theorem hankelH1_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    hankelH1 (conj ν) (conj z) = conj (hankelH2 ν z) := by
  rw [hankelH1_def, hankelH2_def, besselJ_conj ν hz, besselY_conj ν hz, map_sub, map_mul, conj_I]
  ring

/-- `H⁽²⁾` at the conjugate order and the conjugate argument is the conjugate of `H⁽¹⁾`, off the
negative real axis: `H⁽²⁾_{conj ν}(conj z) = conj H⁽¹⁾_ν(z)` (DLMF 10.11.9). -/
theorem hankelH2_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    hankelH2 (conj ν) (conj z) = conj (hankelH1 ν z) := by
  rw [hankelH2_def, hankelH1_def, besselJ_conj ν hz, besselY_conj ν hz, map_add, map_mul, conj_I]
  ring

end Complex
