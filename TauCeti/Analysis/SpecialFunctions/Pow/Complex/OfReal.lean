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
`e^{iπr} |x| ^ r`, a constant multiple of the real power of `|x|`.

## Main results

* `TauCeti.ofReal_cpow_ofReal_of_nonpos`: `x ^ r = e^{iπr} |x| ^ r` for real `x ≤ 0` and real `r`.
-/

public section

open Complex
open scoped Real

/-- For a positive real base, a common imaginary part of two exponents contributes only
a unit phase to the difference of the corresponding scalar actions. -/
theorem Complex.norm_ofReal_cpow_smul_sub_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {x : ℝ} (hx : 0 < x) (a b τ : ℝ) (y : E) :
    ‖(x : ℂ) ^ ((a : ℂ) + τ * I) • y - (x : ℂ) ^ ((b : ℂ) + τ * I) • y‖ =
      |x ^ a - x ^ b| * ‖y‖ := by
  have hx' := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_add _ _ hx', cpow_add _ _ hx', ← sub_smul, ← sub_mul, norm_smul, norm_mul]
  simp [← ofReal_cpow hx.le, ← ofReal_sub, norm_cpow_eq_rpow_re_of_pos hx]

namespace TauCeti

/-- The principal power of a real base `x ≤ 0` to a real exponent `r` is `e^{iπr} |x| ^ r`. -/
theorem ofReal_cpow_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (r : ℝ) :
    (x : ℂ) ^ (r : ℂ) = cexp (π * I * r) * ((|x| ^ r : ℝ) : ℂ) := by
  rw [ofReal_cpow_of_nonpos hx, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 hx), abs_of_nonpos hx,
    mul_comm]

end TauCeti
