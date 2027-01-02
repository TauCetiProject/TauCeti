/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.TwoStateGenerator

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic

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
follow it). For nonnegative rates and `t ≥ 0` these entries are the transition probabilities of
the two-state chain of the reference below. The rates in this file are arbitrary reals, and the
algebraic formulas hold for every real `t`.

When `0 < a + b`, the matrices `exp (t • Q)` converge as `t → ∞` to a matrix with both rows
equal to `(b / (a + b), a / (a + b))`.

## Main statements

* `TauCeti.exp_smul_twoStateGenerator`: the closed form of `exp (t • Q)` when `a + b ≠ 0`.
* `TauCeti.exp_smul_twoStateGenerator_of_add_eq_zero`: `exp (t • Q) = 1 + t • Q` when
  `a + b = 0`.
* `TauCeti.exp_smul_twoStateGenerator_apply_zero_zero`,
  `TauCeti.exp_smul_twoStateGenerator_apply_zero_one`,
  `TauCeti.exp_smul_twoStateGenerator_apply_one_zero`,
  `TauCeti.exp_smul_twoStateGenerator_apply_one_one`: the entries of `exp (t • Q)`.
* `TauCeti.exp_smul_twoStateGenerator_apply`: the entry `(i, j)` of `exp (t • Q)` when
  `a + b ≠ 0`, for variable indices.
* `TauCeti.tendsto_exp_smul_twoStateGenerator`: when `0 < a + b`, the limit of `exp (t • Q)`
  is `1 + (a + b)⁻¹ • Q`.
* `TauCeti.tendsto_exp_smul_twoStateGenerator_apply`: when `0 < a + b`, the limit of entry
  `(i, j)` is the corresponding entry of `1 + (a + b)⁻¹ • Q`.
* `TauCeti.tendsto_exp_smul_twoStateGenerator_apply_zero_zero`,
  `TauCeti.tendsto_exp_smul_twoStateGenerator_apply_zero_one`,
  `TauCeti.tendsto_exp_smul_twoStateGenerator_apply_one_zero`,
  `TauCeti.tendsto_exp_smul_twoStateGenerator_apply_one_one`: when `0 < a + b`, both entries
  in column `0` tend to `b / (a + b)` and both in column `1` tend to `a / (a + b)`.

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
  rw [← Real.exp_eq_exp_ℝ, neg_mul]
  congr 2
  field

/-- For real `a`, `b` with `a + b = 0` and every real `t`, `exp (t • Q) = 1 + t • Q` with
`Q = twoStateGenerator a b`. -/
theorem exp_smul_twoStateGenerator_of_add_eq_zero {a b : ℝ} (hab : a + b = 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) = 1 + t • twoStateGenerator a b := by
  refine exp_eq_one_add_of_sq_eq_zero ℝ ?_
  rw [smul_pow, sq (twoStateGenerator a b), twoStateGenerator_mul_self]
  simp [hab]

/-- The entry `(i, j)` of `exp (t • twoStateGenerator a b)` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ)
    (i j : Fin 2) :
    exp (t • twoStateGenerator a b) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
      (1 - Real.exp (-((a + b) * t))) / (a + b) * twoStateGenerator a b i j := by
  rw [exp_smul_twoStateGenerator a b t hab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The entry `(0, 0)` of `exp (t • twoStateGenerator a b)` is
`b / (a + b) + (a / (a + b)) e^(-(a + b) t)` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_zero_zero {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 0 0 =
      b / (a + b) + a / (a + b) * Real.exp (-((a + b) * t)) := by
  rw [exp_smul_twoStateGenerator_apply hab, Matrix.one_apply_eq, twoStateGenerator_apply_zero_zero]
  field

/-- The entry `(0, 1)` of `exp (t • twoStateGenerator a b)` is
`(a / (a + b)) (1 - e^(-(a + b) t))` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_zero_one {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 0 1 = a / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  rw [exp_smul_twoStateGenerator_apply hab, Matrix.one_apply_ne zero_ne_one,
    twoStateGenerator_apply_zero_one]
  field

/-- The entry `(1, 0)` of `exp (t • twoStateGenerator a b)` is
`(b / (a + b)) (1 - e^(-(a + b) t))` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_one_zero {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 1 0 = b / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  rw [exp_smul_twoStateGenerator_apply hab, Matrix.one_apply_ne one_ne_zero,
    twoStateGenerator_apply_one_zero]
  field

/-- The entry `(1, 1)` of `exp (t • twoStateGenerator a b)` is
`a / (a + b) + (b / (a + b)) e^(-(a + b) t)` when `a + b ≠ 0`. -/
theorem exp_smul_twoStateGenerator_apply_one_one {a b : ℝ} (hab : a + b ≠ 0) (t : ℝ) :
    exp (t • twoStateGenerator a b) 1 1 =
      a / (a + b) + b / (a + b) * Real.exp (-((a + b) * t)) := by
  rw [exp_smul_twoStateGenerator_apply hab, Matrix.one_apply_eq, twoStateGenerator_apply_one_one]
  field

open Filter Topology

/-- When `0 < a + b`, each row of the limiting matrix is `(b / (a + b), a / (a + b))`.
For nonnegative rates this is the stationary law of the chain. If one rate is zero, the
chain has an absorbing state and the convergence theorem for irreducible chains does not
apply. -/
theorem tendsto_exp_smul_twoStateGenerator {a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b)) atTop
      (𝓝 (1 + (a + b)⁻¹ • twoStateGenerator a b)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hab)
  simpa only [exp_smul_twoStateGenerator a b _ hab.ne', Function.comp_apply, id_eq,
    sub_zero, one_div] using
    (((h.const_sub 1).div_const (a + b)).smul_const (twoStateGenerator a b)).const_add 1

/-- When `0 < a + b`, the entry `(i, j)` of the two-state exponential tends to the corresponding
entry of `1 + (a + b)⁻¹ • twoStateGenerator a b` as time tends to infinity. -/
theorem tendsto_exp_smul_twoStateGenerator_apply {a b : ℝ} (hab : 0 < a + b) (i j : Fin 2) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b) i j) atTop
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + (a + b)⁻¹ * twoStateGenerator a b i j)) := by
  simpa only [Function.comp_def, id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    ((continuous_id.matrix_elem i j).tendsto _).comp (tendsto_exp_smul_twoStateGenerator hab)

/-- When `0 < a + b`, the entry `(0, 0)` of the two-state exponential tends to `b / (a + b)`
as time tends to infinity. -/
theorem tendsto_exp_smul_twoStateGenerator_apply_zero_zero {a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b) 0 0) atTop (𝓝 (b / (a + b))) := by
  convert tendsto_exp_smul_twoStateGenerator_apply hab 0 0 using 2
  rw [Matrix.one_apply_eq, twoStateGenerator_apply_zero_zero]
  field

/-- When `0 < a + b`, the entry `(0, 1)` of the two-state exponential tends to `a / (a + b)`
as time tends to infinity. -/
theorem tendsto_exp_smul_twoStateGenerator_apply_zero_one {a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b) 0 1) atTop (𝓝 (a / (a + b))) := by
  convert tendsto_exp_smul_twoStateGenerator_apply hab 0 1 using 2
  rw [Matrix.one_apply_ne zero_ne_one, twoStateGenerator_apply_zero_one]
  field

/-- When `0 < a + b`, the entry `(1, 0)` of the two-state exponential tends to `b / (a + b)`
as time tends to infinity. -/
theorem tendsto_exp_smul_twoStateGenerator_apply_one_zero {a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b) 1 0) atTop (𝓝 (b / (a + b))) := by
  convert tendsto_exp_smul_twoStateGenerator_apply hab 1 0 using 2
  rw [Matrix.one_apply_ne one_ne_zero, twoStateGenerator_apply_one_zero]
  field

/-- When `0 < a + b`, the entry `(1, 1)` of the two-state exponential tends to `a / (a + b)`
as time tends to infinity. -/
theorem tendsto_exp_smul_twoStateGenerator_apply_one_one {a b : ℝ} (hab : 0 < a + b) :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator a b) 1 1) atTop (𝓝 (a / (a + b))) := by
  convert tendsto_exp_smul_twoStateGenerator_apply hab 1 1 using 2
  rw [Matrix.one_apply_eq, twoStateGenerator_apply_one_one]
  field

section Examples

/-! ### Examples

For the chain that jumps from `0` to `1` at rate `1` and back at rate `2`, the probability
of being in state `1` at time `t` when starting in state `0` tends to `1 / 3` as `t → ∞`. -/

example :
    Tendsto (fun t : ℝ ↦ exp (t • twoStateGenerator 1 2) 0 1) atTop (𝓝 (1 / 3)) := by
  have hsum : (1 : ℝ) + 2 = 3 := by norm_num
  simpa only [hsum] using
    tendsto_exp_smul_twoStateGenerator_apply_zero_one (a := 1) (b := 2) (by norm_num)

end Examples

end TauCeti
