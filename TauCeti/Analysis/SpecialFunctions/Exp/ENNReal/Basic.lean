/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.ENNReal.BigOperators

/-!
# The real exponential in `ℝ≥0∞`

Read in `ℝ≥0∞` through `ENNReal.ofReal`, the exponential still turns sums into products. In
particular the factors `exp (-a)` and `exp a` are mutually inverse, so an exponential weight can be
removed from an estimate between `ℝ≥0∞`-valued quantities.

## Main results

* `ENNReal.ofReal_exp_add`: `exp (a + b) = exp a * exp b` in `ℝ≥0∞`.
* `ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul`: `exp (-a) * (exp a * b) = b` for `b : ℝ≥0∞`, which
  may be infinite.
* `ENNReal.tendsto_ofReal_exp_mul_nhdsGT`: the weight `exp (L s)` tends to `1` as `s ↓ 0`, so it
  drops out of the limits at `0⁺` of weighted quantities.
* `ENNReal.prod_ofReal_exp_le_pow_mul_of_sum_le`: converting an additive upper bound on a finite
  sum of exponents into a multiplicative bound on the product of `ENNReal.ofReal (Real.exp _)`.
-/

public section

open Filter Real

open scoped ENNReal Topology

namespace ENNReal

/-- The exponential of a sum is the product of the exponentials, in `ℝ≥0∞`. -/
theorem ofReal_exp_add (a b : ℝ) :
    ENNReal.ofReal (exp (a + b)) = ENNReal.ofReal (exp a) * ENNReal.ofReal (exp b) := by
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]

/-- The factors `exp (-a)` and `exp a` cancel in `ℝ≥0∞`. -/
theorem ofReal_exp_neg_mul_ofReal_exp_mul (a : ℝ) (b : ℝ≥0∞) :
    ENNReal.ofReal (exp (-a)) * (ENNReal.ofReal (exp a) * b) = b := by
  rw [← mul_assoc, ← ofReal_exp_add, neg_add_cancel, exp_zero, ENNReal.ofReal_one, one_mul]

/-- The weight `exp (L s)` tends to `1` in `ℝ≥0∞` as `s ↓ 0`. -/
theorem tendsto_ofReal_exp_mul_nhdsGT (L : ℝ) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (exp (L * s))) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (exp (L * s)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- An additive bound `∑ i ∈ s, a i ≤ s.card * c + b` converts into a product bound on
`ENNReal.ofReal (Real.exp (a i))`. -/
theorem prod_ofReal_exp_le_pow_mul_of_sum_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {b c : ℝ}
    (h : ∑ i ∈ s, a i ≤ s.card * c + b) :
    ∏ i ∈ s, ENNReal.ofReal (Real.exp (a i)) ≤
      ENNReal.ofReal (Real.exp c) ^ s.card * ENNReal.ofReal (Real.exp b) := by
  calc ∏ i ∈ s, ENNReal.ofReal (Real.exp (a i))
      = ENNReal.ofReal (Real.exp (∑ i ∈ s, a i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (s.card * c + b)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
    _ = ENNReal.ofReal (Real.exp c) ^ s.card * ENNReal.ofReal (Real.exp b) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_natCast_mul,
          ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- A Gaussian weight with nonnegative denominator is at most one, including at zero
where Lean defines division by zero to be zero. -/
theorem ofReal_exp_neg_sq_div_le_one (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (exp (-(x ^ 2) / s)) ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs))

end ENNReal
