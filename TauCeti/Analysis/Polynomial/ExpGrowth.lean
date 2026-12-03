/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Polynomial.Eval.Monotone

/-!
# Polynomials with natural coefficients grow slower than exponentials

A polynomial `p` with natural coefficients is eventually smaller than `b ^ n` for every base
`b > 1`. Bounds `p.eval n` by such a polynomial, as for polynomial-time or polynomial-size
computations, are therefore exceeded by exponential growth.
-/

public section

open Filter Topology

namespace Polynomial

/-- A polynomial with natural coefficients is eventually smaller than `b ^ n` for any `b > 1`. -/
theorem eventually_eval_lt_pow (p : ℕ[X]) {b : ℕ} (hb : 1 < b) :
    ∀ᶠ n in atTop, p.eval n < b ^ n := by
  -- For `n ≥ 1`, `p.eval n ≤ p.eval 1 * n ^ p.natDegree`, and `n ^ d / b ^ n` tends to `0`.
  have hc : (0 : ℝ) < 1 / (p.eval 1 + 1) := by positivity
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt p.natDegree hb').eventually
    (gt_mem_nhds hc), eventually_ge_atTop 1] with n hn h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
  have key : (p.eval 1 + 1) * n ^ p.natDegree < b ^ n := by
    rw [mul_comm]
    exact_mod_cast hn
  exact (eval_le_eval_one_mul_pow_natDegree p h1).trans_lt
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt key)

end Polynomial
