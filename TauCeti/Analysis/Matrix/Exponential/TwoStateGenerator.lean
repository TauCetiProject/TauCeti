/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.TwoStateGenerator

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.ScaledIdempotent
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# The transition matrices of the two-state chain

For real rates `a` and `b` with `a + b ≠ 0` and `Q = twoStateGenerator a b`, the exponential of
`t • Q` is `1 + ((1 - e^(-(a + b) t)) / (a + b)) • Q` for every real `t`
(`TauCeti.exp_smul_twoStateGenerator`). The square of `Q` is `-(a + b) • Q`, so `Q` is a scalar
multiple of an idempotent and its exponential has this closed form. When `a + b = 0` the square
of `Q` vanishes and `exp (t • Q) = 1 + t • Q` (`TauCeti.exp_smul_twoStateGenerator_of_add_eq_zero`).

When `a + b ≠ 0`, the entry `(0, 0)` of `exp (t • Q)` is
`b / (a + b) + (a / (a + b)) e^(-(a + b) t)`, and the other three entries have the analogous
closed forms (`TauCeti.exp_smul_twoStateGenerator_apply_zero_zero` and the three lemmas that
follow it). For nonnegative rates these entries are the transition probabilities of the
two-state chain of the reference below. The rates in this file are arbitrary reals.

## Main statements

* `TauCeti.exp_smul_twoStateGenerator`: the closed form of `exp (t • Q)` when `a + b ≠ 0`.
* `TauCeti.exp_smul_twoStateGenerator_of_add_eq_zero`: `exp (t • Q) = 1 + t • Q` when
  `a + b = 0`.
* `TauCeti.exp_smul_twoStateGenerator_apply_zero_zero`,
  `TauCeti.exp_smul_twoStateGenerator_apply_zero_one`,
  `TauCeti.exp_smul_twoStateGenerator_apply_one_zero`,
  `TauCeti.exp_smul_twoStateGenerator_apply_one_one`: the entries of `exp (t • Q)`.

## References

* Rick Durrett, *Essentials of Stochastic Processes*, version 3.9 (May 2021), author's page,
  https://sites.math.duke.edu/~rtd/EOSP/EOSP2021.pdf, Section 4.2, Example 4.8 (two-state
  chains), p. 132, for nonnegative rates.
-/

public section

open NormedSpace

namespace TauCeti

open scoped Matrix.Norms.Operator in
/-- For real `a`, `b` with `a + b ≠ 0` and every real `t`,
`exp (t • Q) = 1 + ((1 - e^(-(a + b) t)) / (a + b)) • Q` with `Q = twoStateGenerator a b`. -/
theorem exp_smul_twoStateGenerator (a b t : ℝ) (hab : a + b ≠ 0) :
    exp (t • twoStateGenerator a b) =
      1 + ((1 - Real.exp (-((a + b) * t))) / (a + b)) • twoStateGenerator a b := by
  refine (exp_smul_of_mul_self_eq_smul (neg_ne_zero.mpr hab) (twoStateGenerator_mul_self a b)
    t).trans ?_
  rw [← Real.exp_eq_exp_ℝ, neg_mul, div_neg, ← neg_div, neg_sub]

/-- For real `a`, `b` with `a + b = 0` and every real `t`, `exp (t • Q) = 1 + t • Q` with
`Q = twoStateGenerator a b`. -/
theorem exp_smul_twoStateGenerator_of_add_eq_zero {a b : ℝ} (hab : a + b = 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) = 1 + t • twoStateGenerator a b := by
  refine exp_eq_one_add_of_sq_eq_zero ℝ ?_
  rw [smul_pow, sq (twoStateGenerator a b), twoStateGenerator_mul_self, hab, neg_zero, zero_smul,
    smul_zero]

/-- The entry `(0, 0)` of `exp (t • twoStateGenerator a b)` is
`b / (a + b) + (a / (a + b)) e^(-(a + b) t)` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_zero_zero {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 0 0 =
      b / (a + b) + a / (a + b) * Real.exp (-((a + b) * t)) := by
  rw [exp_smul_twoStateGenerator a b t hab]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    twoStateGenerator_apply_zero_zero, smul_eq_mul, mul_neg]
  field_simp
  ring

/-- The entry `(0, 1)` of `exp (t • twoStateGenerator a b)` is
`(a / (a + b)) (1 - e^(-(a + b) t))` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_zero_one {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 0 1 = a / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  rw [exp_smul_twoStateGenerator a b t hab]
  simp only [Matrix.add_apply, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    Matrix.smul_apply, twoStateGenerator_apply_zero_one, smul_eq_mul, zero_add]
  field_simp

/-- The entry `(1, 0)` of `exp (t • twoStateGenerator a b)` is
`(b / (a + b)) (1 - e^(-(a + b) t))` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_one_zero {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 1 0 = b / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  rw [exp_smul_twoStateGenerator a b t hab]
  simp only [Matrix.add_apply, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
    Matrix.smul_apply, twoStateGenerator_apply_one_zero, smul_eq_mul, zero_add]
  field_simp

/-- The entry `(1, 1)` of `exp (t • twoStateGenerator a b)` is
`a / (a + b) + (b / (a + b)) e^(-(a + b) t)` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_one_one {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 1 1 =
      a / (a + b) + b / (a + b) * Real.exp (-((a + b) * t)) := by
  rw [exp_smul_twoStateGenerator a b t hab]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    twoStateGenerator_apply_one_one, smul_eq_mul, mul_neg]
  field_simp
  ring

end TauCeti
