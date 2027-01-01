/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Complex.Sqrt

/-!
# Values and powers of the complex exponential at rational multiples of `π i`

The values of the complex exponential at `±π i / 6`, `±π i / 3` and `±2 π i / 3` in Cartesian
form, through `√3`, and at `±π i / 4`, through `√2`; and the fact that `ω = exp (2 π i / 3)` and
`ω⁻¹` are cube roots of unity.
The normalized values `exp (±π i / 4) / √2` are `(1 ± i)/2`, and the complex cosine and sine
at `π / 4` are `√2 / 2`.
The squares and fourth powers of `exp (±π i / 4)` give the coefficients in rotations between
Weber's equation and its oscillatory form.

## Main results

* `Complex.cos_pi_div_four`, `Complex.sin_pi_div_four`: `cos (π / 4) = sin (π / 4) = √2 / 2`;
* `Complex.exp_pi_mul_I_div_four`, `Complex.exp_neg_pi_mul_I_div_four`:
  `exp (±π i / 4) = √2/2 ± (√2/2) i`;
* `Complex.exp_pi_mul_I_div_four_sq`, `Complex.exp_neg_pi_mul_I_div_four_sq`:
  `exp (±π i / 4) ^ 2 = ±i`;
* `Complex.exp_pi_mul_I_div_four_pow_four`, `Complex.exp_neg_pi_mul_I_div_four_pow_four`:
  `exp (±π i / 4) ^ 4 = -1`;
* `Complex.exp_neg_pi_mul_I_div_four_mul_exp_pi_mul_I_div_four`:
  `exp (-π i / 4) exp (π i / 4) = 1`;
* `Complex.exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four`:
  `exp (π i / 4) = i exp (-π i / 4)`;
* `Complex.conj_exp_neg_pi_mul_I_div_four`: `conj (exp (-π i / 4)) = exp (π i / 4)`;
* `TauCeti.sign_mul_I_sq`, `TauCeti.abs_sign_mul_pi_div_two`: for a sign `s = ±1`,
  `(s i) ^ 2 = -1` and `|s π / 2| = π / 2`;
* `TauCeti.exp_sign_mul_pi_div_two_mul_I`, `TauCeti.exp_sign_mul_pi_div_four_mul_I`: for a sign
  `s = ±1`, `exp (s (π / 2) i) = s i` and `exp (s (π / 4) i) = (1 + s i) / √2`;
* `Complex.exp_two_pi_mul_I_div_three`, `Complex.exp_neg_two_pi_mul_I_div_three`:
  `exp (±2 π i / 3) = -1/2 ± (√3/2) i`;
* `Complex.exp_pi_mul_I_div_three`, `Complex.exp_neg_pi_mul_I_div_three`:
  `exp (±π i / 3) = 1/2 ± (√3/2) i`;
* `Complex.exp_pi_mul_I_div_six`, `Complex.exp_neg_pi_mul_I_div_six`:
  `exp (±π i / 6) = √3/2 ± i/2`;
* `Complex.exp_pi_mul_I_div_six_pow_four`: `exp (π i / 6) ^ 4 = exp (2 π i / 3)`;
* `Complex.exp_pi_mul_I_div_six_eq_I_mul_exp_neg_pi_mul_I_div_three`:
  `exp (π i / 6) = i exp (-π i / 3)`;
* `Complex.neg_exp_two_pi_mul_I_div_three`, `Complex.neg_exp_neg_two_pi_mul_I_div_three`:
  `-exp (±2 π i / 3) = exp (∓π i / 3)`;
* `Complex.exp_two_pi_mul_I_div_three_pow_three`,
  `Complex.exp_neg_two_pi_mul_I_div_three_pow_three`: `exp (±2 π i / 3) ^ 3 = 1`;
* `Complex.exp_pi_mul_I_div_three_pow_three`, `Complex.exp_neg_pi_mul_I_div_three_pow_three`:
  `exp (±π i / 3) ^ 3 = -1`;
* `Complex.exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three`:
  `exp (2 π i / 3) exp (-2 π i / 3) = 1`;
* `Complex.exp_two_pi_mul_I_div_three_sq`, `Complex.exp_neg_two_pi_mul_I_div_three_sq`:
  `exp (±2 π i / 3) ^ 2 = exp (∓2 π i / 3)`;
* `Nat.half_exp_mul_pow_add_half_exp_mul_pow`:
  `½ exp (π i / 3) exp (-2 π i / 3) ^ k + ½ exp (-π i / 3) exp (2 π i / 3) ^ k
  = cos ((2k − 1) π / 3)`;
* `Complex.half_exp_mul_exp_add_add_half_exp_mul_exp_add`: the same weights combine
  `exp (a + w exp (∓2 π i / 3))` into `−exp (a − w / 2) cos (√3 w / 2 + 2 π / 3)`.
* `Complex.exp_two_pi_mul_I_mul_natCast_div_two`: `exp (2 π i (a / 2)) = (-1) ^ a` for natural
  `a`.
* `Complex.prod_exp_two_pi_mul_I_mul_natCast_div`: the `d`-th roots of unity multiply to
  `∏_{0 ≤ b < d} exp (2 π i b / d) = (-1) ^ (d - 1)`.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-- The complex cosine at `π / 4`: `cos (π / 4) = √2 / 2`. -/
@[simp]
theorem cos_pi_div_four : Complex.cos (π / 4) = √2 / 2 := by
  exact_mod_cast Real.cos_pi_div_four

/-- The complex sine at `π / 4`: `sin (π / 4) = √2 / 2`. -/
@[simp]
theorem sin_pi_div_four : Complex.sin (π / 4) = √2 / 2 := by
  exact_mod_cast Real.sin_pi_div_four

/-- `e^{πi/4} = √2/2 + (√2/2) i`. -/
theorem exp_pi_mul_I_div_four : cexp (π * I / 4) = √2 / 2 + √2 / 2 * I := by
  have h := exp_ofReal_mul_I (π / 4)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  convert h using 2 <;> push_cast <;> ring

/-- `e^{−πi/4} = √2/2 − (√2/2) i`. -/
theorem exp_neg_pi_mul_I_div_four : cexp (-(π * I / 4)) = √2 / 2 - √2 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π / 4))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  convert h using 2 <;> push_cast <;> ring

/-- The normalized positive quarter-phase in Cartesian form: `e^{πi/4}/√2 = (1 + i)/2`. -/
theorem exp_pi_mul_I_div_four_div_sqrt_two :
    cexp (π * I / 4) / (Real.sqrt 2 : ℂ) = (1 + I) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  rw [exp_pi_mul_I_div_four]
  field_simp

/-- The normalized negative quarter-phase in Cartesian form: `e^{−πi/4}/√2 = (1 - i)/2`. -/
theorem exp_neg_pi_mul_I_div_four_div_sqrt_two :
    cexp (-(π * I / 4)) / (Real.sqrt 2 : ℂ) = (1 - I) / 2 := by
  have h := congrArg conj exp_pi_mul_I_div_four_div_sqrt_two
  simpa [← exp_conj, map_ofNat, neg_div, sub_eq_add_neg] using h

/-- `(e^{πi/4})² = i`. -/
theorem exp_pi_mul_I_div_four_sq : cexp (π * I / 4) ^ 2 = I := by
  rw [← exp_natCast_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- `(e^{−πi/4})² = −i`. -/
theorem exp_neg_pi_mul_I_div_four_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
  rw [exp_neg, inv_pow, exp_pi_mul_I_div_four_sq, inv_I]

/-- `(e^{πi/4})⁴ = −1`. -/
theorem exp_pi_mul_I_div_four_pow_four : cexp (π * I / 4) ^ 4 = -1 := by
  calc
    cexp (π * I / 4) ^ 4 = (cexp (π * I / 4) ^ 2) ^ 2 := by ring
    _ = -1 := by rw [exp_pi_mul_I_div_four_sq, I_sq]

/-- `(e^{−πi/4})⁴ = −1`. -/
theorem exp_neg_pi_mul_I_div_four_pow_four : cexp (-(π * I / 4)) ^ 4 = -1 := by
  rw [exp_neg, inv_pow, exp_pi_mul_I_div_four_pow_four, inv_neg_one]

/-- `e^{−πi/4} e^{πi/4} = 1`. -/
theorem exp_neg_pi_mul_I_div_four_mul_exp_pi_mul_I_div_four :
    cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

/-- `e^{πi/4} = i e^{−πi/4}`. -/
theorem exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four :
    cexp (π * I / 4) = I * cexp (-(π * I / 4)) := by
  linear_combination cexp (-(π * I / 4)) * exp_pi_mul_I_div_four_sq -
    cexp (π * I / 4) * exp_neg_pi_mul_I_div_four_mul_exp_pi_mul_I_div_four

/-- `e^{−πi/4}` and `e^{πi/4}` are complex conjugates. -/
theorem conj_exp_neg_pi_mul_I_div_four : conj (cexp (-(π * I / 4))) = cexp (π * I / 4) := by
  simp [← exp_conj, neg_div, map_ofNat]

/-- `ω = e^{2πi/3} = −1/2 + (√3/2) i`. -/
theorem exp_two_pi_mul_I_div_three : cexp (2 * π * I / 3) = -1 / 2 + √3 / 2 * I := by
  have h := exp_ofReal_mul_I (π - π / 3)
  rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- `ω⁻¹ = e^{−2πi/3} = −1/2 − (√3/2) i`. -/
theorem exp_neg_two_pi_mul_I_div_three : cexp (-(2 * π * I / 3)) = -1 / 2 - √3 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π - π / 3))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- `e^{πi/3} = 1/2 + (√3/2) i`. -/
theorem exp_pi_mul_I_div_three : cexp (π * I / 3) = 1 / 2 + √3 / 2 * I := by
  have h := exp_ofReal_mul_I (π / 3)
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- `e^{−πi/3} = 1/2 − (√3/2) i`. -/
theorem exp_neg_pi_mul_I_div_three : cexp (-(π * I / 3)) = 1 / 2 - √3 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π / 3))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- `e^{πi/6} = √3/2 + i/2`. -/
theorem exp_pi_mul_I_div_six : cexp (π * I / 6) = √3 / 2 + 1 / 2 * I := by
  have h := exp_ofReal_mul_I (π / 6)
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  convert h using 2 <;> push_cast <;> ring

/-- `e^{−πi/6} = √3/2 − i/2`. -/
theorem exp_neg_pi_mul_I_div_six : cexp (-(π * I / 6)) = √3 / 2 - 1 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π / 6))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  convert h using 2 <;> push_cast <;> ring

/-- `(e^{πi/6})⁴ = e^{2πi/3}`. -/
theorem exp_pi_mul_I_div_six_pow_four : cexp (π * I / 6) ^ 4 = cexp (2 * π * I / 3) := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `e^{πi/6} = i e^{−πi/3}`. -/
theorem exp_pi_mul_I_div_six_eq_I_mul_exp_neg_pi_mul_I_div_three :
    cexp (π * I / 6) = I * cexp (-(π * I / 3)) := by
  rw [exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three]
  linear_combination ((√3 : ℂ) / 2) * I_sq

/-- `−e^{2πi/3} = e^{−πi/3}`. -/
theorem neg_exp_two_pi_mul_I_div_three : -cexp (2 * π * I / 3) = cexp (-(π * I / 3)) := by
  rw [exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three]
  ring

/-- `−e^{−2πi/3} = e^{πi/3}`. -/
theorem neg_exp_neg_two_pi_mul_I_div_three : -cexp (-(2 * π * I / 3)) = cexp (π * I / 3) := by
  rw [exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_three]
  ring

/-- `ω³ = 1` for `ω = e^{2πi/3}`. -/
theorem exp_two_pi_mul_I_div_three_pow_three : cexp (2 * π * I / 3) ^ 3 = 1 := by
  rw [← exp_natCast_mul]
  convert exp_two_pi_mul_I using 2
  push_cast
  ring

/-- `ω⁻³ = 1` for `ω = e^{2πi/3}`. -/
theorem exp_neg_two_pi_mul_I_div_three_pow_three : cexp (-(2 * π * I / 3)) ^ 3 = 1 := by
  rw [exp_neg, inv_pow, exp_two_pi_mul_I_div_three_pow_three, inv_one]

/-- `(e^{πi/3})³ = −1`. -/
theorem exp_pi_mul_I_div_three_pow_three : cexp (π * I / 3) ^ 3 = -1 := by
  rw [← neg_exp_neg_two_pi_mul_I_div_three, neg_pow, exp_neg_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- `(e^{−πi/3})³ = −1`. -/
theorem exp_neg_pi_mul_I_div_three_pow_three : cexp (-(π * I / 3)) ^ 3 = -1 := by
  rw [← neg_exp_two_pi_mul_I_div_three, neg_pow, exp_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- `ω ω⁻¹ = 1` for `ω = e^{2πi/3}`: `e^{2πi/3} e^{−2πi/3} = 1`. -/
theorem exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three :
    cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

/-- `ω² = ω⁻¹` for `ω = e^{2πi/3}`: `(e^{2πi/3})² = e^{−2πi/3}`. -/
theorem exp_two_pi_mul_I_div_three_sq : cexp (2 * π * I / 3) ^ 2 = cexp (-(2 * π * I / 3)) := by
  linear_combination -cexp (2 * π * I / 3) ^ 2 *
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three +
    cexp (-(2 * π * I / 3)) * exp_two_pi_mul_I_div_three_pow_three

/-- `ω⁻² = ω` for `ω = e^{2πi/3}`: `(e^{−2πi/3})² = e^{2πi/3}`. -/
theorem exp_neg_two_pi_mul_I_div_three_sq :
    cexp (-(2 * π * I / 3)) ^ 2 = cexp (2 * π * I / 3) := by
  linear_combination -cexp (-(2 * π * I / 3)) ^ 2 *
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three +
    cexp (2 * π * I / 3) * exp_neg_two_pi_mul_I_div_three_pow_three

/-- The weights `½ e^{±πi/3}` against the `k`-th powers of `e^{∓2πi/3}` give a cosine:
`½ e^{πi/3} (e^{−2πi/3})^k + ½ e^{−πi/3} (e^{2πi/3})^k = cos((2k − 1)π/3)`. These are the
weights of the connection formula
`Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})` (DLMF 9.12.12) applied to
the `k`-th Maclaurin coefficients. -/
theorem _root_.Nat.half_exp_mul_pow_add_half_exp_mul_pow (k : ℕ) :
    1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) ^ k +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) ^ k =
      (Real.cos ((2 * k - 1) * π / 3) : ℂ) := by
  rw [ofReal_cos, cos, ← exp_natCast_mul, ← exp_natCast_mul]
  simp only [mul_assoc, ← exp_add]
  push_cast
  ring_nf

/-- The weights `½ e^{±πi/3}` combine the exponentials at the rotations `w e^{∓2πi/3}` into a
cosine: for all `a w : ℂ`,
`½ e^{πi/3} e^{a + w e^{−2πi/3}} + ½ e^{−πi/3} e^{a + w e^{2πi/3}}
  = −e^{a − w/2} cos(√3 w/2 + 2π/3)`. -/
theorem half_exp_mul_exp_add_add_half_exp_mul_exp_add (a w : ℂ) :
    1 / 2 * cexp (π * I / 3) * cexp (a + w * cexp (-(2 * π * I / 3))) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (a + w * cexp (2 * π * I / 3)) =
      -(cexp (a - w / 2) * cos (√3 * w / 2 + 2 * π / 3)) := by
  -- The weighted exponentials carry the phases `∓y` with `y = √3 w/2 − π/3`, and `y` differs by
  -- `π` from the phase of the cosine on the right.
  have hcos : cos (√3 * w / 2 - π / 3) = -cos (√3 * w / 2 + 2 * π / 3) := by
    rw [← cos_sub_pi]
    ring_nf
  calc _ = 1 / 2 * cexp (a - w / 2 + -(√3 * w / 2 - π / 3) * I) +
        1 / 2 * cexp (a - w / 2 + (√3 * w / 2 - π / 3) * I) := by
        rw [exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three]
        simp only [mul_assoc, ← exp_add]
        ring_nf
    _ = cexp (a - w / 2) * cos (√3 * w / 2 - π / 3) := by
        rw [cos, exp_add, exp_add]
        ring
    _ = _ := by rw [hcos, mul_neg]

/-- At half-integer multiples of `2 π i` the exponential is a sign:
`exp (2 π i (a / 2)) = (-1) ^ a` for a natural number `a`. -/
theorem exp_two_pi_mul_I_mul_natCast_div_two (a : ℕ) :
    cexp (2 * π * I * (a / 2)) = (-1) ^ a := by
  rw [← exp_pi_mul_I, ← exp_natCast_mul]
  congr 1
  ring

/-- **The product of the `d`-th roots of unity**:
`∏_{0 ≤ b < d} exp (2 π i b / d) = exp (π i (d - 1)) = (-1) ^ (d - 1)`. -/
theorem prod_exp_two_pi_mul_I_mul_natCast_div (d : ℕ) :
    ∏ b : Fin d, cexp (2 * π * I * (((b : ℕ) : ℂ) / d)) = (-1) ^ (d - 1) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have h2 : ((∑ i ∈ Finset.range d, i : ℕ) : ℂ) * 2 = d * (d - 1 : ℕ) := by
    exact_mod_cast Finset.sum_range_id_mul_two d
  rw [← exp_sum, ← Finset.mul_sum, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℂ)) d,
    ← exp_two_pi_mul_I_mul_natCast_div_two]
  push_cast at h2
  congr 2
  field_simp
  linear_combination h2

end Complex

namespace TauCeti

open Complex

/-- For a sign `s = ±1`, `(s i)² = −1`. -/
theorem sign_mul_I_sq {s : ℂ} (hs : s = 1 ∨ s = -1) : (s * I) ^ 2 = -1 := by
  rcases hs with rfl | rfl <;> simp

/-- For a sign `s = ±1`, `|s π/2| = π/2`. -/
theorem abs_sign_mul_pi_div_two {s : ℝ} (hs : s = 1 ∨ s = -1) : |s * π / 2| = π / 2 := by
  rcases hs with rfl | rfl <;> norm_num [abs_div, abs_of_pos Real.pi_pos]

/-- For a sign `s = ±1`, `e^{s(π/2)i} = s i`. -/
theorem exp_sign_mul_pi_div_two_mul_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    cexp (s * (π / 2) * I) = s * I := by
  rcases hs with rfl | rfl
  · simp [exp_pi_div_two_mul_I]
  · simp [exp_neg, exp_pi_div_two_mul_I]

/-- For a sign `s = ±1`, `e^{s(π/4)i} = (1 + s i)/√2`. -/
theorem exp_sign_mul_pi_div_four_mul_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    cexp (s * (π / 4) * I) = (1 + s * I) / √2 := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  rw [eq_div_iff h2]
  rcases hs with rfl | rfl
  · have h := exp_pi_mul_I_div_four
    rw [mul_div_right_comm] at h
    simp only [ofReal_one, one_mul, h]
    linear_combination (1 + I) / 2 * sq_ofReal_sqrt_two
  · have h := exp_neg_pi_mul_I_div_four
    rw [mul_div_right_comm] at h
    simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, h]
    linear_combination (1 - I) / 2 * sq_ofReal_sqrt_two

end TauCeti
