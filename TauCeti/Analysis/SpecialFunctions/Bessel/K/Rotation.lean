/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.IntegerCompl
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# `K_ν` across the cut: rotation of the argument and conjugation

Off the integers, `K_ν = ½π (I_{−ν} − I_ν) / sin νπ`, and a rotation of the argument by a multiple
of `π` multiplies `I_{±ν}` by `e^{±mνπi}` (DLMF 10.34.1,
`Complex.besselI_mul_exp_int_mul_pi_mul_I`). So `K_ν` picks up a multiple of `I_ν`:

`K_ν(z e^{mπi}) = e^{−mνπi} K_ν(z) − πi sin(mνπ) csc(νπ) I_ν(z)`          (DLMF 10.34.2),

for an integer `m` and every `z` for which `z e^{mπi}` has the principal argument `arg z + mπ`.
In terms of `−z`, which is the only nontrivial case for principal values, this is
`K_ν(−z) = e^{∓νπi} K_ν(z) ∓ πi I_ν(z)`, with the upper signs for `arg z ≤ 0` and the lower signs
for `0 < arg z`. Both sides of this form are entire in `ν`, so it holds at the integer orders too,
by continuity in the order; at an integer order `n` it gives

`K_n(z e^{mπi}) = (−1)^{mn} K_n(z) + (−1)^{n(m−1)−1} mπi I_n(z)`          (DLMF 10.34.5).

Conjugation: `K` at the conjugate order and the conjugate argument is the conjugate of `K`, off
the negative real axis; for a real order this is `K_ν(conj z) = conj K_ν(z)` (DLMF 10.34.7). It
follows from the same property of `I_ν` (`Complex.besselI_conj`) off the integers, and by
continuity in the order at the integers.

## Main results

* `Complex.besselK_neg_of_arg_nonpos`, `Complex.besselK_neg_of_arg_pos`: `K_ν(−z)`, for every
  complex order.
* `Complex.besselK_mul_exp_int_mul_pi_mul_I`: DLMF 10.34.2, off the integer orders;
  `Complex.besselK_intCast_mul_exp_int_mul_pi_mul_I`: DLMF 10.34.5, at an integer order.
* `Complex.besselK_conj`, `Complex.besselK_ofReal_conj`: conjugation, off the negative real axis
  (DLMF 10.34.7).

## References

* *NIST Digital Library of Mathematical Functions*, 10.34.2, 10.34.5 and 10.34.7,
  <https://dlmf.nist.gov/10.34>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, Ex. 8.2,
  p. 253.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.32), p. 233.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-! ### Rotation of the argument by a multiple of `π` -/

/-- `K_ν(−z) = e^{−νπi} K_ν(z) − πi I_ν(z)` for `z ≠ 0` with `arg z ≤ 0` (DLMF 10.34.2 with
`m = 1`), for every complex order. This includes the positive real axis, where `−z` is on the
cut. -/
theorem besselK_neg_of_arg_nonpos (ν : ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ 0) :
    besselK ν (-z) = exp (-(ν * π * I)) * besselK ν z - π * I * besselI ν z := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hI : Continuous fun ν : ℂ => besselI ν z := (differentiable_besselI_left hz₀).continuous
  have hK : Continuous fun ν : ℂ => besselK ν z := (differentiable_besselK_left z).continuous
  have hK' : Continuous fun ν : ℂ => besselK ν (-z) :=
    (differentiable_besselK_left (-z)).continuous
  have hg : Continuous fun ν : ℂ => exp (-(ν * π * I)) * besselK ν z - π * I * besselI ν z :=
    ((continuous_exp.comp (((continuous_id.mul continuous_const).mul continuous_const).neg)).mul
      hK).sub (continuous_const.mul hI)
  refine congrFun (Continuous.ext_on dense_integerComplement hK' hg fun ν hν => ?_) ν
  have hν' : ∀ n : ℤ, ν ≠ n := fun n hn => mem_integerComplement_iff.mp hν ⟨n, hn.symm⟩
  have hs : sin (π * ν) ≠ 0 := sin_pi_mul_ne_zero hν
  simp only [besselK_eq_div_sin hν', besselI_neg_of_arg_nonpos _ hz]
  rw [show -ν * π * I = -(ν * π) * I by ring, show -(ν * π * I) = -(ν * π) * I by ring,
    show ν * π * I = (ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg, mul_comm ν]
  field_simp
  ring

/-- `K_ν(−z) = e^{νπi} K_ν(z) + πi I_ν(z)` for `0 < arg z` (DLMF 10.34.2 with `m = −1`), for
every complex order. This includes the negative real axis. -/
theorem besselK_neg_of_arg_pos (ν : ℂ) {z : ℂ} (hz : 0 < arg z) :
    besselK ν (-z) = exp (ν * π * I) * besselK ν z + π * I * besselI ν z := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp at hz
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hI : Continuous fun ν : ℂ => besselI ν z := (differentiable_besselI_left hz₀).continuous
  have hK : Continuous fun ν : ℂ => besselK ν z := (differentiable_besselK_left z).continuous
  have hK' : Continuous fun ν : ℂ => besselK ν (-z) :=
    (differentiable_besselK_left (-z)).continuous
  have hg : Continuous fun ν : ℂ => exp (ν * π * I) * besselK ν z + π * I * besselI ν z :=
    ((continuous_exp.comp ((continuous_id.mul continuous_const).mul continuous_const)).mul
      hK).add (continuous_const.mul hI)
  refine congrFun (Continuous.ext_on dense_integerComplement hK' hg fun ν hν => ?_) ν
  have hν' : ∀ n : ℤ, ν ≠ n := fun n hn => mem_integerComplement_iff.mp hν ⟨n, hn.symm⟩
  have hs : sin (π * ν) ≠ 0 := sin_pi_mul_ne_zero hν
  simp only [besselK_eq_div_sin hν', besselI_neg_of_arg_pos _ hz]
  rw [show -(-ν * π * I) = (ν * π) * I by ring, show -(ν * π * I) = -(ν * π) * I by ring,
    show ν * π * I = (ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg, mul_comm ν]
  field_simp
  ring

/-- **DLMF 10.34.2**: off the integer orders,
`K_ν(z e^{mπi}) = e^{−mνπi} K_ν(z) − πi sin(mνπ) csc(νπ) I_ν(z)` for an integer `m`, whenever
`z e^{mπi}` has the principal argument `arg z + mπ`. At an integer order see
`Complex.besselK_intCast_mul_exp_int_mul_pi_mul_I`. -/
theorem besselK_mul_exp_int_mul_pi_mul_I {ν : ℂ} (hν : ν ∈ integerComplement) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselK ν (z * exp (m * π * I)) = exp (-(m * ν * π * I)) * besselK ν z -
      π * I * sin (m * ν * π) / sin (ν * π) * besselI ν z := by
  have hν' : ∀ n : ℤ, ν ≠ n := fun n hn => mem_integerComplement_iff.mp hν ⟨n, hn.symm⟩
  rw [besselK_eq_div_sin hν', besselK_eq_div_sin hν', besselI_mul_exp_int_mul_pi_mul_I ν h,
    besselI_mul_exp_int_mul_pi_mul_I (-ν) h,
    show (m : ℂ) * -ν * π * I = -(m * ν * π) * I by ring,
    show -((m : ℂ) * ν * π * I) = -(m * ν * π) * I by ring,
    show (m : ℂ) * ν * π * I = (m * ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  field_simp
  ring

/-- **DLMF 10.34.5**: at an integer order `n`,
`K_n(z e^{mπi}) = (−1)^{mn} K_n(z) + (−1)^{n(m−1)−1} mπi I_n(z)` for an integer `m`, whenever
`z e^{mπi}` has the principal argument `arg z + mπ`. -/
theorem besselK_intCast_mul_exp_int_mul_pi_mul_I (n : ℤ) {z : ℂ} {m : ℤ}
    (h : arg (z * exp (m * π * I)) = arg z + m * π) :
    besselK n (z * exp (m * π * I)) =
      (-1) ^ (m * n) * besselK n z + (-1) ^ (n * (m - 1) - 1) * m * π * I * besselI n z := by
  have hc : cos (n * π) = (-1) ^ n := cos_int_mul_pi n
  have he : exp (n * π * I) = (-1) ^ n := by
    rw [exp_mul_I, hc, sin_int_mul_pi, zero_mul, add_zero]
  have he' : exp (-(n * π * I)) = (-1) ^ n := by
    rw [show -((n : ℂ) * π * I) = -(n * π) * I by ring, exp_mul_I, cos_neg, sin_neg, hc,
      sin_int_mul_pi, neg_zero, zero_mul, add_zero]
  rcases TauCeti.eq_zero_or_one_or_neg_one_of_arg_mul_exp_int_mul_pi_mul_I h with
    rfl | ⟨rfl, hz₀, hz⟩ | ⟨rfl, hz⟩
  · simp
  · rw [show z * exp (((1 : ℤ) : ℂ) * π * I) = -z by simp, besselK_neg_of_arg_nonpos _ hz₀ hz, he',
      show n * ((1 : ℤ) - 1) - 1 = -1 by ring, zpow_neg_one, inv_neg_one]
    simp only [one_mul, Int.cast_one]
    ring
  · rw [show z * exp (((-1 : ℤ) : ℂ) * π * I) = -z by simp [neg_mul, exp_neg],
      besselK_neg_of_arg_pos _ hz, he,
      Odd.neg_one_zpow (n := n * ((-1 : ℤ) - 1) - 1) ⟨-n - 1, by ring⟩, zpow_mul, zpow_neg_one,
      inv_neg_one]
    push_cast
    ring

/-! ### Conjugation -/

/-- `K` at the conjugate order and the conjugate argument is the conjugate of `K`, off the
negative real axis: `K_{conj ν}(conj z) = conj K_ν(z)`. -/
theorem besselK_conj (ν : ℂ) {z : ℂ} (hz : arg z ≠ π) :
    besselK (conj ν) (conj z) = conj (besselK ν z) := by
  -- Both sides are continuous in `ν`, so it suffices to check the identity off the integers.
  have hf : Continuous fun ν : ℂ => besselK (conj ν) (conj z) :=
    (differentiable_besselK_left (conj z)).continuous.comp continuous_conj
  have hg : Continuous fun ν : ℂ => conj (besselK ν z) :=
    continuous_conj.comp (differentiable_besselK_left z).continuous
  refine congrFun (Continuous.ext_on dense_integerComplement hf hg fun ν hν => ?_) ν
  have hν' : ∀ n : ℤ, ν ≠ n := fun n hn => mem_integerComplement_iff.mp hν ⟨n, hn.symm⟩
  have hν'' : ∀ n : ℤ, conj ν ≠ n := fun n hn => hν' n (by simpa using congrArg conj hn)
  rw [besselK_eq_div_sin hν'', besselK_eq_div_sin hν', ← map_neg, besselI_conj ν hz,
    besselI_conj (-ν) hz]
  simp only [map_div₀, map_mul, map_sub, conj_ofReal, map_ofNat, ← sin_conj]

/-- **DLMF 10.34.7 for `K`**: for a real order `ν`, `K_ν(conj z) = conj K_ν(z)` off the negative
real axis. -/
theorem besselK_ofReal_conj (ν : ℝ) {z : ℂ} (hz : arg z ≠ π) :
    besselK ν (conj z) = conj (besselK ν z) := by
  simpa using besselK_conj ν hz

end Complex
