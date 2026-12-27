/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Principal powers of real bases

For a real base `x ≤ 0` and a real exponent `r`, the principal power `x ^ r` is
`e^{iπr} |x| ^ r`, a constant multiple of the real power of `|x|`. For a natural base `n`, the
`k`-th power of `n ^ (-s)` is the inverse of `(n ^ k) ^ s`, the form of the term at `n ^ k` of a
Dirichlet series.

## Main results

* `TauCeti.ofReal_cpow_ofReal_of_nonpos`: `x ^ r = e^{iπr} |x| ^ r` for real `x ≤ 0` and real `r`.
* `TauCeti.natCast_cpow_neg_pow`: `(n ^ (-s)) ^ k = ((n ^ k) ^ s)⁻¹` for natural `n` and `k`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The principal power of a real base `x ≤ 0` to a real exponent `r` is `e^{iπr} |x| ^ r`. -/
theorem ofReal_cpow_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (r : ℝ) :
    (x : ℂ) ^ (r : ℂ) = cexp (π * I * r) * ((|x| ^ r : ℝ) : ℂ) := by
  rw [ofReal_cpow_of_nonpos hx, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 hx), abs_of_nonpos hx,
    mul_comm]

/-- For natural numbers `n` and `k`, the `k`-th power of `n ^ (-s)` is `((n ^ k) ^ s)⁻¹`. -/
theorem natCast_cpow_neg_pow (n k : ℕ) (s : ℂ) :
    ((n : ℂ) ^ (-s)) ^ k = (((n ^ k : ℕ) : ℂ) ^ s)⁻¹ := by
  rw [← cpow_nat_mul, Nat.cast_pow, ← natCast_cpow_natCast_mul, mul_neg, cpow_neg]

end TauCeti
