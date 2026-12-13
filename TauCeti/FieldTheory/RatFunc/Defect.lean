/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The defect of a rational function

For `m n : ℕ`, a rational function `r ≠ 0` whose normalized numerator and denominator have
degrees `μ` and `ν` (its *exact type*) has *defect* `min (m - μ) (n - ν)` in the set `R_{mn}` of
rational functions of type `(m, n)`; the defect of `r = 0` is `n`. Subtraction is truncated, so
the defect is `0` when `r` is not of type `(m, n)`.

## Main definitions

* `RatFunc.rationalDefect m n r`: the defect of `r` in `R_{mn}`.

## Main results

* `RatFunc.rationalDefect_zero`, `RatFunc.rationalDefect_of_ne_zero`: the two cases of the
  definition.
* `RatFunc.rationalDefect_le`: the defect is at most `n`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24,
  before Theorem 24.1.
-/

public section

noncomputable section

namespace RatFunc

variable {K : Type*} [Field K]

open Classical in
/-- The defect of a rational function `r` in `R_{mn}`: `min (m - μ) (n - ν)` for `r ≠ 0` with
normalized numerator and denominator of degrees `μ` and `ν`, and `n` for `r = 0`. -/
def rationalDefect (m n : ℕ) (r : RatFunc K) : ℕ :=
  if r = 0 then n else min (m - r.num.natDegree) (n - r.denom.natDegree)

open Classical in
/-- The defining formula of `rationalDefect`. -/
theorem rationalDefect_def (m n : ℕ) (r : RatFunc K) : rationalDefect m n r =
    if r = 0 then n else min (m - r.num.natDegree) (n - r.denom.natDegree) := (rfl)

/-- The defect of `0` in `R_{mn}` is `n`. -/
@[simp]
theorem rationalDefect_zero (m n : ℕ) : rationalDefect m n (0 : RatFunc K) = n := by
  simp [rationalDefect_def]

/-- The defect of `r ≠ 0` in `R_{mn}` is `min (m - μ) (n - ν)` for its exact type `(μ, ν)`. -/
theorem rationalDefect_of_ne_zero (m n : ℕ) {r : RatFunc K} (hr : r ≠ 0) :
    rationalDefect m n r = min (m - r.num.natDegree) (n - r.denom.natDegree) := by
  simp [rationalDefect_def, hr]

/-- The defect in `R_{mn}` is at most `n`. -/
theorem rationalDefect_le (m n : ℕ) (r : RatFunc K) : rationalDefect m n r ≤ n := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [rationalDefect_of_ne_zero m n hr]
    omega

end RatFunc
