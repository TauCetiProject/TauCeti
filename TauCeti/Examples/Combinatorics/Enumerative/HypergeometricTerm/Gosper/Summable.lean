/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Gosper.Summable

/-!
# Checks for Gosper-summable sequences

The instances below, over `ℚ`, exercise `IsGosperSummable` and the rationality of
hypergeometric antidifferences (Petkovšek–Wilf–Zeilberger, *A = B*, Sections 5.1–5.2).
The sequence `k · k!` is Gosper-summable with the antidifference `z(k) = k!`. The indicator `t`
of `{0}`, with its hypergeometric antidifference `z = 1_{k ≥ 1}`, shows that the rationality
theorem `IsHypergeometricTerm.exists_eval_mul_eq_eval_mul` needs `t` to have infinitely many
nonzero values: every `v` with `v(k) z(k) = u(k) t(k)` for all `k` vanishes at every `k ≥ 1`,
hence is `0`.
-/

open Filter Polynomial
open scoped fwdDiff

namespace TauCeti.GosperSummableChecks

/-- `k · k!` is Gosper-summable, with the antidifference `k!`. -/
example : IsGosperSummable fun k : ℕ ↦ (k * k.factorial : ℚ) :=
  isGosperSummable_iff.2 ⟨_, isHypergeometricTerm_factorial, funext fun k ↦ by
    simp only [fwdDiff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring⟩

/-- `z = 1_{k ≥ 1}` is a hypergeometric term, with `k z(k + 1) = k z(k)`. -/
example : IsHypergeometricTerm fun k : ℕ ↦ if k = 0 then (0 : ℚ) else 1 :=
  isHypergeometricTerm_iff.2 ⟨X, X, X_ne_zero, fun k ↦ by rcases k with _ | k <;> simp⟩

/-- `z = 1_{k ≥ 1}` is an antidifference of the indicator of `{0}`. -/
example : (Δ_[1] fun k : ℕ ↦ if k = 0 then (0 : ℚ) else 1) =
    fun k ↦ if k = 0 then 1 else 0 := by
  funext k
  rcases k with _ | k <;> simp [fwdDiff]

/-- Without infinitely many nonzero values of `t` there is no rational multiplier: for the
indicator `t` of `{0}` and `z = 1_{k ≥ 1}`, every `v` with `v(k) z(k) = u(k) t(k)` for all `k` is
`0`. -/
example (u v : ℚ[X])
    (h : ∀ k : ℕ, v.eval (k : ℚ) * (if k = 0 then 0 else 1) = u.eval (k : ℚ) *
      (if k = 0 then 1 else 0)) :
    v = 0 :=
  eq_zero_of_eventually_eval_natCast_mul_eq_zero (t := fun _ ↦ (1 : ℚ))
    (.of_forall fun _ ↦ one_ne_zero) (by
      filter_upwards [eventually_ne_atTop 0] with k hk
      simpa [hk] using h k)

end TauCeti.GosperSummableChecks
