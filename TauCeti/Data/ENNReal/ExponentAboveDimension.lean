/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Inv

/-!
# Exponents above the dimension in `ℝ≥0∞`

Estimates for elliptic equations with a datum in `L^q` in dimension `d` often assume `q > d`. This
file records two consequences of this inequality in `ℝ≥0∞`.

## Main declarations

* `ENNReal.two_mul_lt_mul_add_two_of_lt`: if `n < r`, then `2 n < r (n + 2)`. In dimension `n` this
  is the condition under which `L^r` acts on `W^{1,2}_0` of a set of finite measure.
* `ENNReal.eq_zero_of_natCast_add_one_lt_of_lt_two`: if `n + 1 < q < 2`, then `n = 0`. So an
  exponent above the dimension is less than `2` only on the line.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- If `n < r`, then `2 n < r (n + 2)`. For `n` the dimension, this is the hypothesis of
`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`. -/
theorem two_mul_lt_mul_add_two_of_lt {n r : ℝ≥0∞} (hnr : n < r) : 2 * n < r * (n + 2) := by
  rw [mul_comm 2]
  exact (ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top hnr).trans_le
    (mul_le_mul_right le_add_self r)

/-- If an exponent `q < 2` exceeds the dimension `n + 1`, then the dimension is one. -/
theorem eq_zero_of_natCast_add_one_lt_of_lt_two {n : ℕ} {q : ℝ≥0∞} (hnq : (n : ℝ≥0∞) + 1 < q)
    (hq : q < 2) : n = 0 := by
  have h : ((n + 1 : ℕ) : ℝ≥0∞) < (2 : ℕ) := by exact_mod_cast hnq.trans hq
  have := Nat.cast_lt.1 h
  omega

end ENNReal
