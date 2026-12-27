/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues

/-!
# The Bernoulli functions of orders three and four, and unit steps

Mathlib evaluates the real Bernoulli functions `bernoulliFun k` explicitly for `k ≤ 2`; this file
adds `B₃` and `B₄`, the two that enter Balazard's smoothing of MacLeod's functions.

Mathlib's `Polynomial.bernoulli_comp_one_add_X` is the polynomial identity
`Bₖ(1 + X) = Bₖ(X) + k X^{k-1}`. Evaluated at a real number it says that the real Bernoulli
function `bernoulliFun k` has unit steps `Bₖ(x + 1) - Bₖ(x) = k x^{k-1}`. Telescoping these steps
gives Faulhaber's formula at a real base point:
`∑_{n=1}^N k (x - n)^{k-1} = Bₖ(x) - Bₖ(x - N)`.

With `N = ⌊x⌋` and `x - ⌊x⌋ = {x}` the fractional part, the right side is
`Bₖ(x) - Bₖ({x})`, the numerator of MacLeod's functions, through which smooth sums
`∑_{n ≤ x} k (1 - n / x)^{k-1}` are written in closed form.

## Main results

* `TauCeti.bernoulliFun_three`, `TauCeti.bernoulliFun_four`: `B₃(x) = x³ - (3/2) x² + x/2` and
  `B₄(x) = x⁴ - 2x³ + x² - 1/30`.
* `TauCeti.bernoulliFun_eval_add_one`: `Bₖ(x + 1) = Bₖ(x) + k x^{k-1}`.
* `TauCeti.sum_Icc_mul_sub_pow_eq_bernoulliFun_sub`:
  `∑_{n=1}^N k (x - n)^{k-1} = Bₖ(x) - Bₖ(x - N)`.
-/

public section

open Finset

namespace TauCeti

/-- The third Bernoulli function is `B₃(x) = x³ - (3/2) x² + x/2`. -/
@[simp]
theorem bernoulliFun_three (x : ℝ) : bernoulliFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  simp [bernoulliFun, Polynomial.bernoulli_def, sum_range_succ]
  norm_num [Nat.choose]
  ring

/-- The fourth Bernoulli function is `B₄(x) = x⁴ - 2x³ + x² - 1/30`. -/
@[simp]
theorem bernoulliFun_four (x : ℝ) : bernoulliFun 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 30⁻¹ := by
  simp [bernoulliFun, Polynomial.bernoulli_def, sum_range_succ]
  norm_num [Nat.choose]
  ring

/-- The real Bernoulli function has unit steps `Bₖ(x + 1) = Bₖ(x) + k x^{k-1}`. -/
theorem bernoulliFun_eval_add_one (k : ℕ) (x : ℝ) :
    bernoulliFun k (x + 1) = bernoulliFun k x + k * x ^ (k - 1) := by
  have h := congrArg (fun p ↦ (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X k)
  simpa [bernoulliFun, Polynomial.map_comp, add_comm x 1] using h

/-- Faulhaber's formula at a real base point: telescoping the unit steps of the Bernoulli function,
`∑_{n=1}^N k (x - n)^{k-1} = Bₖ(x) - Bₖ(x - N)`. -/
theorem sum_Icc_mul_sub_pow_eq_bernoulliFun_sub (k N : ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 N, (k : ℝ) * (x - n) ^ (k - 1) = bernoulliFun k x - bernoulliFun k (x - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    have h := bernoulliFun_eval_add_one k (x - (N + 1))
    rw [show x - (N + 1) + 1 = x - N by ring] at h
    linarith

end TauCeti
