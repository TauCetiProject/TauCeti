/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import TauCeti.NumberTheory.LSeries.HurwitzZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat

/-!
# Growth order of the entire completion of the Riemann zeta function

Because `zetaEntireCompletion s = s * (s - 1) * completedRiemannZeta₀ s + 1`, combining the
split-Mellin bound `orderLE_completedRiemannZeta₀` for `completedRiemannZeta₀` with polynomial
growth of `s * (s - 1)` shows that `zetaEntireCompletion` has growth order at most `1`
(`orderLE_zetaEntireCompletion`), and hence `riemannZetaData` has finite order
(`riemannZetaData_isFiniteOrder`).

The lower bound at the even integers specializes the general factorial estimate for number fields
to the rationals.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §12.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Chapter 5.
-/

public section

open Polynomial

namespace TauCeti.LFunctions

/-- **Order at most one.** Twice Riemann's ξ-function `zetaEntireCompletion` has growth order at
most `1`. -/
theorem orderLE_zetaEntireCompletion : OrderLE zetaEntireCompletion 1 := by
  rw [funext zetaEntireCompletion_def]
  have hpoly : OrderLE (fun s : ℂ ↦ s * (s - 1)) 1 := by
    have hp := ((X : Polynomial ℂ) * (X - 1)).orderLE_eval.mono zero_le_one
    simpa only [eval_mul, eval_sub, eval_X, eval_one] using hp
  exact (hpoly.mul orderLE_completedRiemannZeta₀).add (orderLE_const 1 1)

/-- The Riemann zeta record has finite order. -/
theorem riemannZetaData_isFiniteOrder : riemannZetaData.IsFiniteOrder := by
  rw [AnalyticLFunctionData.IsFiniteOrder, riemannZetaData_entireCompletion]
  exact orderLE_zetaEntireCompletion.isFiniteOrder

open NumberField.InfinitePlace
open scoped _root_.Nat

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

end TauCeti.LFunctions
