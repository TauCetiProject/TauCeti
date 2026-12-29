/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Principal powers of real bases

For a real base `x ≤ 0` and a real exponent `r`, the principal power `x ^ r` is
`e^{iπr} |x| ^ r`, a constant multiple of the real power of `|x|`. For a natural base `n`, the
`k`-th power of `n ^ (-s)` is the inverse of `(n ^ k) ^ s`, the form of the term at `n ^ k` of a
Dirichlet series.

On a ray, `x ≥ 0` and `-π < θ ≤ π` give `(x e^{iθ}) ^ s = x ^ s e^{iθs}`.

For `x > 0`, two exponents with the same imaginary part give scalar actions whose
difference has norm independent of that imaginary part.

As a function of the real variable `x ≠ 0`, the power `x ^ r` has derivative `r x ^ (r - 1)` for
every complex `r`, also on the negative axis, which is the branch cut.

## Main results

* `Complex.norm_ofReal_cpow_smul_sub_cpow_smul` computes this norm for `x > 0`.
* `Complex.hasDerivAt_ofReal_cpow_const_of_ne_zero`: derivative of `y ↦ (y : ℂ) ^ r` for any
  `r : ℂ`, including `r = 0`, and real `x ≠ 0`.
* `TauCeti.ofReal_cpow_ofReal_of_nonpos`: `x ^ r = e^{iπr} |x| ^ r` for real `x ≤ 0` and real `r`.
* `TauCeti.ofReal_mul_exp_mul_I_cpow`: `(x e^{iθ}) ^ s = x ^ s e^{iθs}` for `x ≥ 0` and
  `-π < θ ≤ π`.
* `TauCeti.natCast_cpow_neg_pow`: `(n ^ (-s)) ^ k = ((n ^ k) ^ s)⁻¹` for natural `n` and `k`.
-/

public section

open Complex
open scoped Real

/-- For `x > 0`, the norm `‖x^{a+iτ} • y - x^{b+iτ} • y‖` equals `|x^a - x^b| ‖y‖`,
independently of `τ`. -/
theorem Complex.norm_ofReal_cpow_smul_sub_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {x : ℝ} (hx : 0 < x) (a b τ : ℝ) (y : E) :
    ‖(x : ℂ) ^ ((a : ℂ) + τ * I) • y - (x : ℂ) ^ ((b : ℂ) + τ * I) • y‖ =
      |x ^ a - x ^ b| * ‖y‖ := by
  have hx' := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_add _ _ hx', cpow_add _ _ hx', ← sub_smul, ← sub_mul, norm_smul, norm_mul]
  simp [← ofReal_cpow hx.le, ← ofReal_sub, norm_cpow_eq_rpow_re_of_pos hx]

/-- For any complex exponent `r` and nonzero `x : ℝ`, the derivative of `y ↦ (y : ℂ) ^ r` at `x` is
`r * (x : ℂ) ^ (r - 1)`. Unlike `hasDerivAt_ofReal_cpow_const`, this includes `r = 0`. -/
theorem Complex.hasDerivAt_ofReal_cpow_const_of_ne_zero {x : ℝ} (hx : x ≠ 0) (r : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa only [cpow_zero, zero_mul] using hasDerivAt_const x (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hx hr

namespace TauCeti

/-- The principal power of a real base `x ≤ 0` to a real exponent `r` is `e^{iπr} |x| ^ r`. -/
theorem ofReal_cpow_ofReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (r : ℝ) :
    (x : ℂ) ^ (r : ℂ) = cexp (π * I * r) * ((|x| ^ r : ℝ) : ℂ) := by
  rw [ofReal_cpow_of_nonpos hx, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 hx), abs_of_nonpos hx,
    mul_comm]

/-- Principal powers along a ray: `(x e^{iθ}) ^ s = x ^ s e^{iθs}` for `x ≥ 0` and
`-π < θ ≤ π`. -/
theorem ofReal_mul_exp_mul_I_cpow {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Set.Ioc (-π) π) (s : ℂ) :
    ((x : ℂ) * cexp (θ * I)) ^ s = (x : ℂ) ^ s * cexp (θ * I * s) := by
  rw [ofReal_mul_cpow hx, cpow_def_of_ne_zero (exp_ne_zero _),
    log_exp (by simpa using hθ.1) (by simpa using hθ.2)]

/-- For natural numbers `n` and `k`, the `k`-th power of `n ^ (-s)` is `((n ^ k) ^ s)⁻¹`. -/
theorem natCast_cpow_neg_pow (n k : ℕ) (s : ℂ) :
    ((n : ℂ) ^ (-s)) ^ k = (((n ^ k : ℕ) : ℂ) ^ s)⁻¹ := by
  rw [← cpow_nat_mul, Nat.cast_pow, ← natCast_cpow_natCast_mul, mul_neg, cpow_neg]

end TauCeti
