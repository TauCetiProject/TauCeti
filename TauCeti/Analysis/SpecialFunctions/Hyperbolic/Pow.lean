/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Complex powers of `1 ± tanh t`

For real `t`, `1 ± tanh t = exp (± t) / cosh t` is positive (`Real.one_add_tanh`,
`Real.one_sub_tanh`), so its complex powers are computed through the real logarithm:
`(1 ± tanh t) ^ q = (cosh t) ^ (-q) e^{± q t}`, with `(cosh t) ^ (-q)` written as
`exp (-(q * log (cosh t)))`. These powers appear when closed forms of Gauss functions at
`z = tanh t`, such as DLMF 15.4.7 and 15.4.9, are rewritten in terms of `cosh t` and `e^{± t}`.

## Main results

* `Complex.one_add_ofReal_tanh_cpow`:
  `(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`.
* `Complex.one_sub_ofReal_tanh_cpow`:
  `(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`.
-/

public section

namespace Complex

/-- A complex power of `1 + tanh t = exp t / cosh t` for real `t`:
`(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`, that is, `(cosh t) ^ (-q) e^{qt}`. -/
theorem one_add_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 + (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (q * t) := by
  rw [← ofReal_one, ← ofReal_add, Real.one_add_tanh,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
    Real.log_div (Real.exp_pos t).ne' (Real.cosh_pos t).ne', Real.log_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- A complex power of `1 - tanh t = exp (-t) / cosh t` for real `t`:
`(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`, that is,
`(cosh t) ^ (-q) e^{-qt}`. -/
theorem one_sub_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 - (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (-(q * t)) := by
  have h := one_add_ofReal_tanh_cpow q (-t)
  rwa [Real.cosh_neg, Real.tanh_neg, ofReal_neg, ← sub_eq_add_neg, ofReal_neg, mul_neg] at h

end Complex
