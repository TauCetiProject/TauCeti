/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.InfinitelyManyZeros
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat

/-!
# The completed Riemann zeta function has infinitely many zeros

The zero multiset `TauCeti.LFunctions.zetaZeroMult` of the completed Riemann zeta function `Λ`
has infinite support (`TauCeti.LFunctions.infinite_support_zetaZeroMult`). Sums over the zeros
whose terms are nonnegative, such as the Li coefficients under the Riemann hypothesis, are then
positive as soon as the terms vanish at only finitely many zeros.

## Proof outline

Two growth rates of the entire function `E = zetaEntireCompletion`, equal to `s (s - 1) Λ(s)`
for `s ≠ 0, 1` (twice Riemann's ξ-function `TauCeti.LFunctions.riemannXi`), are compared along
the even integers. On the one hand `E(2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` with
`ζ(2n + 2) ≥ 1`, so `‖E(2n + 2)‖ ≥ n! / π^(n + 1)`
by specializing the number-field lower bound to `ℚ`. On the other hand
`E` has order at most one, so with finitely many zeros it would be `P(s) exp(a + b s)` for a
polynomial `P`, and `‖E(2n + 2)‖` would grow at most exponentially in `n`
(`TauCeti.exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one`).
Since `n!` outgrows every exponential (`TauCeti.not_isBigO_exp_mul_norm_of_factorial_le`), there
are infinitely many zeros.

## References

* E. C. Titchmarsh, rev. D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*, 2nd ed.,
  §2.12.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 12.
-/

public section

open NumberField.InfinitePlace
open scoped Nat

namespace TauCeti.LFunctions

/-- Along the even integers,
`zetaEntireCompletion (2n + 2) = (2n + 2) (2n + 1) π^(-(n + 1)) n! ζ(2n + 2)` is at least
`n! / π^(n + 1)` in norm. -/
theorem factorial_div_pi_pow_le_norm_zetaEntireCompletion (n : ℕ) :
    (n ! : ℝ) / Real.pi ^ (n + 1) ≤ ‖zetaEntireCompletion (2 * n + 2)‖ := by
  have h := factorial_div_pow_le_norm_toMeromorphicNFOn_mul_completedDedekindZeta ℚ n
  have h₀ : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  have h₁ : (2 * n + 2 : ℂ) ≠ 1 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 1)
  rw [nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ), pow_one, pow_zero,
    mul_one, toMeromorphicNFOn_mul_completedDedekindZeta_eq ℚ h₀ h₁,
    completedDedekindZeta_rat_eq_completedRiemannZeta h₀ h₁] at h
  rwa [zetaEntireCompletion_eq_mul h₀ h₁]

/-- **The zeros of the completed Riemann zeta function are infinite in number.** The zero
multiset `zetaZeroMult` has infinite support. -/
theorem infinite_support_zetaZeroMult : (Function.support zetaZeroMult).Infinite := by
  refine (orderLE_zetaEntireCompletion.infinite_setOf_eq_zero_of_factorial_le
    (K := Real.pi) (by norm_num) differentiable_zetaEntireCompletion ?_).mono
    (fun z hz ↦ zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hz)
  intro n _
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  exact factorial_div_pi_pow_le_norm_zetaEntireCompletion n

end TauCeti.LFunctions
