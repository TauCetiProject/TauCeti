/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.GosperSummable

/-!
# Checks for Gosper-summable sequences

The instances below, over `ℚ`, exercise `IsGosperSummable` and the rationality of
hypergeometric antidifferences (Petkovšek–Wilf–Zeilberger, *A = B*, Sections 5.1–5.2).
The sequence `k · k!` is Gosper-summable with the antidifference `z(k) = k!`. The indicator `t`
of `{0}`, with its hypergeometric antidifference `z = 1_{k ≥ 1}`, shows that the rationality
theorem `IsHypergeometricTerm.exists_eval_mul_eq_eval_mul` needs `t` to have infinitely many
nonzero values: every `v` with `v(k) z(k) = u(k) t(k)` for all `k` vanishes at every `k ≥ 1`,
hence is `0`.

Gosper's theorem `IsGosperForm.isGosperSummable_iff` and its soundness half
`IsGosperForm.isGosperSummable_of_gosperOp_eq` are exercised
(Petkovšek–Wilf–Zeilberger, Examples 5.5.1 and 5.5.2, pp. 88–89). For `t(k) = k!`, with the Gosper
form `a = X + 1`, `b = c = 1` of `q / p = (X + 1) / 1`, Gosper's equation
`(X + 1) x(X + 1) - x = 1` has no polynomial solution, since the leading terms of `a` and `b`
cannot cancel; so `k!` is not Gosper-summable. For `t(k) = k · k!`, with the Gosper form
`a = X + 1`, `b = 1`, `c = X` of `q / p = (X + 1)² / X`, the solution `x = 1` shows that `k · k!`
is Gosper-summable.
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

/-- `(X + 1, 1, 1)` is a Gosper form of `(X + 1) / 1`, the shift quotient of `k!`. -/
example : IsGosperForm (1 : ℚ[X]) (X + 1) (X + 1) 1 1 :=
  isGosperForm_iff.2 ⟨one_ne_zero, by simp, fun _ ↦ by simpa using isCoprime_one_right⟩

/-- `k!` is not Gosper-summable (Petkovšek–Wilf–Zeilberger, Example 5.5.1): Gosper's equation
`(X + 1) x(X + 1) - x = 1` has no polynomial solution. -/
example : ¬IsGosperSummable fun k : ℕ ↦ (k.factorial : ℚ) := by
  rw [IsGosperForm.isGosperSummable_iff (q := X + 1) (a := X + 1) (b := 1) (c := 1) one_ne_zero
    (isGosperForm_iff.2 ⟨one_ne_zero, by simp, fun _ ↦ by simpa using isCoprime_one_right⟩)
    (fun k ↦ by simp [Nat.factorial_succ]) (.of_forall fun k ↦ by positivity)]
  rintro ⟨x, hx⟩
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp at hx
  -- the leading terms of `a = X + 1` and `b = 1` do not cancel
  have := (natDegree_add_max_of_gosperOp_eq hx₀ (Or.inl (by simp)) hx).1
  simp at this

/-- `k · k!` is Gosper-summable by the soundness half of Gosper's theorem
(Petkovšek–Wilf–Zeilberger, Example 5.5.2): `(X + 1, 1, X)` is a Gosper form of `(X + 1)² / X`,
and `x = 1` solves Gosper's equation. -/
example : IsGosperSummable fun k : ℕ ↦ (k * k.factorial : ℚ) := by
  refine IsGosperForm.isGosperSummable_of_gosperOp_eq (p := X) (q := (X + 1) ^ 2) (a := X + 1)
    (b := 1) (x := 1) X_ne_zero (isGosperForm_iff.2 ⟨X_ne_zero, by simp; ring, fun _ ↦ by
      simpa using isCoprime_one_right⟩) (fun k ↦ ?_) (by simp)
  simp only [eval_X, eval_pow, eval_add, eval_one, Nat.factorial_succ]
  push_cast
  ring

end TauCeti.GosperSummableChecks
