/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discriminant of `v m² + (x - a) m + 1` beyond `a ± 2√v`

The quadratic `v m² + (x - a) m + 1` in `m` has discriminant `discrim v (x - a) 1`, that is
`(x - a)² - 4 v`. It is positive when `x` lies above `a + 2√v` or below `a - 2√v`, for every real
`v`. For the semicircle law with centre `a` and variance `v`, these are the real points outside its
support, where its resolvent transform solves this quadratic.

The positivity is stated in the unfolded form `0 < (x - a)² - 4 v`, the radicand of
`√((x - a)² - 4 v)`, which is the form every caller needs.

These facts sit in a leaf next to `TauCeti.Algebra.QuadraticDiscriminant` rather than in it: that
file is about general ordered rings and does not import the real square root.

## Main results

* `TauCeti.sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt`,
  `TauCeti.sub_sq_sub_four_mul_pos_of_lt_sub_two_mul_sqrt`: the discriminant `(x - a)² - 4 v` is
  positive above `a + 2√v` and below `a - 2√v`.
-/

public section

namespace TauCeti

variable {a v x : ℝ}

/-- Above `a + 2√v`, the discriminant `(x - a)² - 4 v` of `v m² + (x - a) m + 1` is positive. -/
theorem sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt (hx : a + 2 * √v < x) :
    0 < (x - a) ^ 2 - 4 * v := by
  have h : (2 * √v) ^ 2 < (x - a) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt'] at h
  linarith [le_max_left v 0]

/-- Below `a - 2√v`, the discriminant `(x - a)² - 4 v` of `v m² + (x - a) m + 1` is positive. -/
theorem sub_sq_sub_four_mul_pos_of_lt_sub_two_mul_sqrt (hx : x < a - 2 * √v) :
    0 < (x - a) ^ 2 - 4 * v := by
  have h := sub_sq_sub_four_mul_pos_of_add_two_mul_sqrt_lt (a := -a) (v := v) (x := -x)
    (by linarith)
  have hsq : (-x - -a) ^ 2 = (x - a) ^ 2 := by ring
  rwa [hsq] at h

end TauCeti
