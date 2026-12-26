/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Principal logarithms and powers after a quarter turn

The principal logarithm of `±iz` is `log z ± πi/2` as long as the quarter turn does not cross the
cut: `log (iz) = log z + πi/2` for `arg z ≤ π/2`, and `log (−iz) = log z − πi/2` for
`−π/2 < arg z`. Conversely `e^{log z ± πi/2} = ±iz` for every `z ≠ 0`. Two principal powers whose
bases have logarithms differing by `t` differ by the factor `e^{ta}`.

## Main results

* `Complex.log_I_mul`, `Complex.log_neg_I_mul`: the principal logarithm of `±iz`.
* `Complex.exp_log_add_pi_div_two_mul_I`, `Complex.exp_log_sub_pi_div_two_mul_I`:
  `e^{log z ± πi/2} = ±iz` for `z ≠ 0`.
* `Complex.cpow_eq_exp_mul_cpow_of_log_eq`: `w^a = e^{ta} z^a` when `log w = log z + t`, for
  `w, z ≠ 0`.
-/

public section

open scoped Real

namespace Complex

/-- The principal logarithm of `iz` is `log z + πi/2` for `z ≠ 0` with `arg z ≤ π/2`. -/
theorem log_I_mul {z : ℂ} (hz : z ≠ 0) (harg : arg z ≤ π / 2) :
    log (I * z) = log z + π / 2 * I := by
  rw [log_mul I_ne_zero hz ⟨by rw [arg_I]; linarith [neg_pi_lt_arg z], by rw [arg_I]; linarith⟩,
    log_I, add_comm]

/-- The principal logarithm of `−iz` is `log z − πi/2` for `z ≠ 0` with `−π/2 < arg z`. -/
theorem log_neg_I_mul {z : ℂ} (hz : z ≠ 0) (harg : -(π / 2) < arg z) :
    log (-I * z) = log z - π / 2 * I := by
  rw [log_mul (neg_ne_zero.2 I_ne_zero) hz
    ⟨by rw [arg_neg_I]; linarith, by rw [arg_neg_I]; linarith [arg_le_pi z, Real.pi_pos]⟩,
    log_neg_I]
  ring

/-- `e^{log z + πi/2} = iz` for `z ≠ 0`. -/
theorem exp_log_add_pi_div_two_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (log z + π / 2 * I) = I * z := by
  rw [exp_add, exp_log hz, exp_pi_div_two_mul_I, mul_comm]

/-- `e^{log z − πi/2} = −iz` for `z ≠ 0`. -/
theorem exp_log_sub_pi_div_two_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (log z - π / 2 * I) = -I * z := by
  rw [exp_sub, exp_log hz, exp_pi_div_two_mul_I, div_I]
  ring

/-- Principal powers of bases whose logarithms differ by `t`: `w^a = e^{ta} z^a` when
`log w = log z + t`, for `w ≠ 0` and `z ≠ 0`. -/
theorem cpow_eq_exp_mul_cpow_of_log_eq {w z t : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (hlog : log w = log z + t) (a : ℂ) :
    w ^ a = exp (t * a) * z ^ a := by
  rw [cpow_def_of_ne_zero hw, cpow_def_of_ne_zero hz, hlog, ← exp_add]
  ring_nf

end Complex
