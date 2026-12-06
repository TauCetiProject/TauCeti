/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

/-!
# Continuation of Tricomi's function across the sheets of the logarithm

Tricomi's function on the logarithmic plane, `Complex.kummerULog a b w = U(a, b, e^w)`, is entire
in `w`; the principal branch `Complex.kummerU` is its restriction to `-π < Im w ≤ π`. Moving `w`
by `2πi m` gives the analytic continuation of `U` to the other sheets (DLMF 13.2.12): for
`b ∉ ℤ`, every integer `m` and every complex `w`,

`U(a, b, e^{w + 2πim}) = (2πi e^{-πibm} sin(πbm) / (Γ(1 + a - b) sin πb)) 𝐌(a, b, e^w)
  + e^{-2πibm} U(a, b, e^w)`,

and at an integer `b = n` the coefficient of `𝐌` becomes its limit `2πi m (-1)ⁿ / Γ(1 + a - n)`,
while `e^{-2πinm} = 1`.

Both rest on the behaviour of the bracket `F` of `Complex.kummerUBracket` under `w ↦ w + 2πim`:
`𝐌(a, b, e^w)` is `2πi`-periodic in `w` and `e^{(1 - b) w}` gains the factor `e^{-2πibm}`, so
`F(a, b, w + 2πim) = e^{-2πibm} F(a, b, w) + (1 - e^{-2πibm}) 𝐌(a, b, e^w) / Γ(a - b + 1)` for all
parameters. At integer `b` the derivative prescription of `Complex.kummerULog` then gives the
integer case, since `F(a, n, w) = 0`.

## Main results

* `Complex.kummerUBracket_add_two_pi_mul_I` — the bracket under `w ↦ w + 2πim`.
* `Complex.kummerULog_add_two_pi_mul_I` — DLMF 13.2.12 for `b ∉ ℤ`.
* `Complex.kummerULog_intCast_add_two_pi_mul_I` — DLMF 13.2.12 at integer `b`.

## References

* NIST Digital Library of Mathematical Functions, 13.2.12, <https://dlmf.nist.gov/13.2.E12>.

The noninteger case follows `kummerU_analytic_continuation` and `one_sub_exp_neg_two_mul_I` in
`DLMF/Confluent/BasicProperties/IntegerParametersAndLimits.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), adapted to the bracket form of `Complex.kummerULog`.
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- **Tricomi's bracket on the other sheets**: for all complex `a`, `b`, `w` and every integer `m`,
`F(a, b, w + 2πim) = e^{-2πibm} F(a, b, w) + (1 - e^{-2πibm}) 𝐌(a, b, e^w) / Γ(a - b + 1)`. -/
theorem kummerUBracket_add_two_pi_mul_I (a b w : ℂ) (m : ℤ) :
    kummerUBracket a b (w + 2 * π * I * m) =
      exp (-(2 * π * I * b * m)) * kummerUBracket a b w +
        (1 - exp (-(2 * π * I * b * m))) *
          (regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1)) := by
  have h₁ : exp (w + 2 * π * I * m) = exp w := by
    -- put the shift in the form `m * (2πi)` of `exp_int_mul_two_pi_mul_I`
    rw [show w + 2 * π * I * m = w + m * (2 * π * I) by ring, exp_add, exp_int_mul_two_pi_mul_I,
      mul_one]
  have h₂ : exp ((1 - b) * (w + 2 * π * I * m)) =
      exp (-(2 * π * I * b * m)) * exp ((1 - b) * w) := by
    -- split off the period `m * (2πi)` so that `exp_add` and `exp_int_mul_two_pi_mul_I` apply
    rw [show (1 - b) * (w + 2 * π * I * m) =
        -(2 * π * I * b * m) + (1 - b) * w + m * (2 * π * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]
  rw [kummerUBracket_def, kummerUBracket_def, h₁, h₂]
  ring

/-- **DLMF 13.2.12** for `b ∉ ℤ`: for every complex `a` and `w` and every integer `m`,
`U(a, b, e^{w + 2πim}) = (2πi e^{-πibm} sin(πbm) / (Γ(1 + a - b) sin πb)) 𝐌(a, b, e^w)
  + e^{-2πibm} U(a, b, e^w)`, with `1 / Γ` read as `0` at the poles of `Γ`. -/
theorem kummerULog_add_two_pi_mul_I (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (w : ℂ) (m : ℤ) :
    kummerULog a b (w + 2 * π * I * m) =
      2 * π * I * exp (-(π * I * b * m)) * sin (π * b * m) /
          (Gamma (1 + a - b) * sin (π * b)) * regularizedHGFun {a} {b} (exp w) +
        exp (-(2 * π * I * b * m)) * kummerULog a b w := by
  have hs : sin (π * b) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hb n hn.symm)
  -- `1 - e^{-2it} = 2i e^{-it} sin t` at `t = πbm`
  have hinv : exp (-(π * b * m) * I) * exp (π * b * m * I) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hsq : exp (-(2 * π * I * b * m)) = exp (-(π * b * m) * I) * exp (-(π * b * m) * I) := by
    rw [← exp_add]
    ring_nf
  have he : 1 - exp (-(2 * π * I * b * m)) = 2 * I * exp (-(π * I * b * m)) * sin (π * b * m) := by
    -- `Complex.sin` is stated with `exp (x * I)`: move `I` to the right of the exponent
    rw [hsq, sin, show -(π * I * b * m) = -(π * b * m) * I by ring]
    linear_combination -hinv - (exp (-(π * b * m) * I) * (exp (-(π * b * m) * I) -
      exp (π * b * m * I))) * I_sq
  -- `kummerUBracket` writes `Γ(a - b + 1)`; the statement writes `Γ(1 + a - b)`
  rw [kummerULog_eq_div_sin _ hb, kummerULog_eq_div_sin _ hb, kummerUBracket_add_two_pi_mul_I,
    he, show a - b + 1 = 1 + a - b by ring]
  field_simp
  ring

/-- **DLMF 13.2.12** at integer `b = n`: for every complex `a` and `w` and every integer `m`,
`U(a, n, e^{w + 2πim}) = 2πi m (-1)ⁿ Γ(1 + a - n)⁻¹ 𝐌(a, n, e^w) + U(a, n, e^w)`. The coefficient of
`𝐌` is the limit of the noninteger coefficient as `b → n`. -/
theorem kummerULog_intCast_add_two_pi_mul_I (a : ℂ) (n : ℤ) (w : ℂ) (m : ℤ) :
    kummerULog a n (w + 2 * π * I * m) =
      2 * π * I * m * (-1) ^ n * (Gamma (1 + a - n))⁻¹ * regularizedHGFun {a} {(n : ℂ)} (exp w) +
        kummerULog a n w := by
  have hE : HasDerivAt (fun b : ℂ => exp (-(2 * π * I * b * m))) (-(2 * π * I * m)) n := by
    have h := (((hasDerivAt_id (n : ℂ)).const_mul (-(2 * π * I * m))).cexp)
    simp only [id, mul_one] at h
    convert h using 2 with b
    · ring_nf
    · -- the value at `b = n` is `exp` of the integer multiple `-(nm)` of `2πi`
      rw [show -(2 * π * I * m) * n = (-(n * m) : ℤ) * (2 * π * I) by push_cast; ring,
        exp_int_mul_two_pi_mul_I, one_mul]
  have hEn : exp (-(2 * π * I * n * m)) = 1 := by
    -- the exponent is the integer multiple `-(nm)` of `2πi`
    rw [show -(2 * π * I * n * m) = (-(n * m) : ℤ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
  have hF : DifferentiableAt ℂ (fun b => kummerUBracket a b w) n := by fun_prop
  have hG : DifferentiableAt ℂ
      (fun b => regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1)) n := by
    simp only [div_eq_mul_inv]
    exact (DifferentiableAt.regularizedHGFun_singleton (by fun_prop) (by fun_prop)
      (by fun_prop)).mul (differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ
        fun b : ℂ => a - b + 1) _)
  have hsum : HasDerivAt (fun b : ℂ => exp (-(2 * π * I * b * m)) * kummerUBracket a b w +
      (1 - exp (-(2 * π * I * b * m))) *
        (regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1))) _ n :=
    (hE.mul hF.hasDerivAt).add ((hE.const_sub 1).mul hG.hasDerivAt)
  -- `kummerUBracket` writes `Γ(a - n + 1)`; the statement writes `Γ(1 + a - n)`
  rw [kummerULog_intCast, kummerULog_intCast,
    funext fun b => kummerUBracket_add_two_pi_mul_I a b w m, hsum.deriv, hEn,
    kummerUBracket_intCast, show a - n + 1 = 1 + a - n by ring]
  ring

end Complex
