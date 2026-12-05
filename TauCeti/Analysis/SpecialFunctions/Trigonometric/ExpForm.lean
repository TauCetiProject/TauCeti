/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exponential forms of `1 ± e^{iθ}`

This file records the half-angle form `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`, the companion forms
of `1 ± e^{2iθ}`, and the resulting expressions of `sin(a + z) sin(a − z) / sin² a` and
`cos(a + z) cos(a − z) / cos² a` through `e^{2ia}` and `e^{2iz}`.

## Main results

* `Complex.one_sub_exp_mul_I`: `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`.
* `Complex.one_sub_exp_two_mul_I_mul`, `Complex.one_add_exp_two_mul_I_mul`:
  `1 − e^{2iθ} = −2i e^{iθ} sin θ` and `1 + e^{2iθ} = 2 e^{iθ} cos θ`.
* `Complex.sin_add_mul_sin_sub_div_sin_sq`, `Complex.cos_add_mul_cos_sub_div_cos_sq`:
  `sin(a + z) sin(a − z) / sin² a = (1 − u e^{2iz}) (1 − u e^{−2iz}) / (1 − u)²` with `u = e^{2ia}`,
  and its cosine counterpart.

## References

The proof of `Complex.one_sub_exp_mul_I` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/Multiplication.lean`.
-/

@[expose] public section

open scoped Real

namespace Complex

/-- `1 − e^{iθ} = −2i e^{iθ/2} sin(θ/2)`. -/
theorem one_sub_exp_mul_I (θ : ℂ) :
    1 - exp (I * θ) = -2 * I * exp (I * θ / 2) * sin (θ / 2) := by
  convert_to 1 - exp (2 * I * (θ / 2)) = -2 * I * exp (I * (θ / 2)) * sin (θ / 2)
  · congr 1; ring_nf
  · ring_nf
  generalize θ / 2 = ω
  have h0 : exp (I * ω) * exp (-I * ω) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  have h1 : exp (I * ω) * exp (I * ω) = exp (2 * I * ω) := by
    rw [← exp_add]
    congr 1
    ring
  have hL : -2 * I * exp (I * ω) * sin ω = -I * exp (I * ω) * (2 * sin ω) := by ring
  rw [hL, two_sin]
  have hneg : -ω * I = -I * ω := by ring
  have hpos : ω * I = I * ω := mul_comm _ _
  simp_rw [hneg, hpos]
  have hR : -I * exp (I * ω) * ((exp (-I * ω) - exp (I * ω)) * I) =
      -(I * I) * (exp (I * ω) * exp (-I * ω) - exp (I * ω) * exp (I * ω)) := by
    ring
  rw [hR, I_mul_I, h0, h1]
  ring

/-- `1 − e^{2iθ} = −2i e^{iθ} sin θ`: `Complex.one_sub_exp_mul_I` at `2θ`. -/
theorem one_sub_exp_two_mul_I_mul (θ : ℂ) :
    1 - exp (2 * I * θ) = -2 * I * exp (I * θ) * sin θ := by
  rw [show 2 * I * θ = I * (2 * θ) by ring, one_sub_exp_mul_I,
    show I * (2 * θ) / 2 = I * θ by ring, show 2 * θ / 2 = θ by ring]

/-- `1 + e^{2iθ} = 2 e^{iθ} cos θ`, the cosine counterpart of
`Complex.one_sub_exp_two_mul_I_mul`. -/
theorem one_add_exp_two_mul_I_mul (θ : ℂ) :
    1 + exp (2 * I * θ) = 2 * exp (I * θ) * cos θ := by
  have h := one_sub_exp_two_mul_I_mul (θ + π / 2)
  rw [show 2 * I * (θ + π / 2) = 2 * I * θ + π * I by ring, exp_add _ (π * I), exp_pi_mul_I,
    show I * (θ + π / 2) = I * θ + π / 2 * I by ring, exp_add _ (π / 2 * I),
    exp_pi_div_two_mul_I, sin_add_pi_div_two] at h
  linear_combination h - 2 * exp (I * θ) * cos θ * I_sq

/-- The sine factor `sin(a + z) sin(a − z) / sin² a` written through `u = e^{2ia}`:
it is `(1 − u e^{2iz}) (1 − u e^{−2iz}) / (1 − u)²`. Both sides vanish where `sin a = 0`. -/
theorem sin_add_mul_sin_sub_div_sin_sq (a z : ℂ) :
    sin (a + z) * sin (a - z) / sin a ^ 2 =
      (1 - exp (2 * I * a) * exp (2 * I * z)) * (1 - exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 - exp (2 * I * a)) ^ 2 := by
  rw [← exp_add, ← exp_add, show 2 * I * a + 2 * I * z = 2 * I * (a + z) by ring,
    show 2 * I * a + -(2 * I * z) = 2 * I * (a - z) by ring, one_sub_exp_two_mul_I_mul,
    one_sub_exp_two_mul_I_mul, one_sub_exp_two_mul_I_mul]
  have hc : (-2 * I) ^ 2 * exp (2 * I * a) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) I_ne_zero)) (exp_ne_zero _)
  have hnum : -2 * I * exp (I * (a + z)) * sin (a + z) * (-2 * I * exp (I * (a - z)) *
      sin (a - z)) = (-2 * I) ^ 2 * exp (2 * I * a) * (sin (a + z) * sin (a - z)) := by
    rw [show 2 * I * a = I * (a + z) + I * (a - z) by ring, exp_add]
    ring
  have hden : (-2 * I * exp (I * a) * sin a) ^ 2 =
      (-2 * I) ^ 2 * exp (2 * I * a) * sin a ^ 2 := by
    rw [show 2 * I * a = I * a + I * a by ring, exp_add]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- The cosine factor `cos(a + z) cos(a − z) / cos² a` written through `u = e^{2ia}`:
it is `(1 + u e^{2iz}) (1 + u e^{−2iz}) / (1 + u)²`. Both sides vanish where `cos a = 0`. -/
theorem cos_add_mul_cos_sub_div_cos_sq (a z : ℂ) :
    cos (a + z) * cos (a - z) / cos a ^ 2 =
      (1 + exp (2 * I * a) * exp (2 * I * z)) * (1 + exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 + exp (2 * I * a)) ^ 2 := by
  have h := sin_add_mul_sin_sub_div_sin_sq (a + π / 2) z
  rw [show a + π / 2 + z = a + z + π / 2 by ring, show a + π / 2 - z = a - z + π / 2 by ring,
    sin_add_pi_div_two, sin_add_pi_div_two, sin_add_pi_div_two,
    show 2 * I * (a + π / 2) = 2 * I * a + π * I by ring, exp_add _ (π * I), exp_pi_mul_I] at h
  rw [h]
  ring

end Complex
