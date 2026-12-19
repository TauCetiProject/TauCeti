/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Gosper.Basic

/-!
# Checks for Gosper's theorem

The instances below, over `ℚ`, exercise the soundness of Gosper's algorithm and Gosper's theorem
(Petkovšek–Wilf–Zeilberger, *A = B*, Section 5.2 and Examples 5.2.1, 5.5.2).

* `t(k) = k · k!` satisfies `k t(k + 1) = (k + 1)² t(k)`; `(X + 1, 1, X)` is a Gosper form of
  `(X + 1)² / X`, and `x = 1` solves Gosper's equation, so `t` is Gosper-summable.
* `t(k) = (4k + 1) k! / (2k + 1)!` satisfies the relation with `p = 2 (4X + 1)(2X + 3)` and
  `q = 4X + 5`, which has the Gosper form `(1, 2 (2X + 3), 4X + 1)`; Gosper's equation has the
  solution `x = -1`.
* The hypothesis `c(k + 1) ≠ 0` of the soundness statement cannot be dropped: for `t(k) = k - 5`,
  the Gosper form `(1, 1, X - 5)` of `(X - 4) / (X - 5)` and `x = (X² - 11 X) / 2`, at `k = 4`
  the junk value `z(5) = x(5) t(5) / 0 = 0` gives `z(5) - z(4) = 14 ≠ t(4) = -1`.
-/

open Polynomial

namespace TauCeti.GosperChecks

/-- `(X + 1, 1, X)` is a Gosper form of `(X + 1)² / X`. -/
example : IsGosperForm (X : ℚ[X]) ((X + 1) ^ 2) (X + 1) 1 X :=
  isGosperForm_iff.2 ⟨X_ne_zero, by simp only [X_comp, mul_one]; ring,
    fun _ ↦ by simpa using isCoprime_one_right⟩

/-- `x = 1` solves Gosper's equation for `(X + 1, 1, X)`. -/
example : gosperOp (X + 1 : ℚ[X]) 1 1 = X := by
  simp [gosperOp_apply]

/-- `k · k!` is Gosper-summable, by Gosper's theorem. -/
example : IsGosperSummable fun k : ℕ ↦ (k * k.factorial : ℚ) := by
  refine IsGosperForm.isGosperSummable_of_gosperOp_eq (p := X) (q := (X + 1) ^ 2)
    (a := X + 1) (b := 1) (c := X) (x := 1) X_ne_zero
    (isGosperForm_iff.2 ⟨X_ne_zero, by simp only [X_comp, mul_one]; ring,
      fun _ ↦ by simpa using isCoprime_one_right⟩) (fun k ↦ ?_) (by simp [gosperOp_apply])
  simp only [eval_X, eval_pow, eval_add, eval_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  ring

/-- `∑_{k<6} k · k! = 6! - 1`. -/
example : ∑ k ∈ Finset.range 6, (k * k.factorial : ℚ) = (6 : ℕ).factorial - 1 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Example 5.2.1: `(1, 2 (2X + 3), 4X + 1)` is a Gosper form of
`(4X + 5) / (2 (4X + 1)(2X + 3))`. -/
example : IsGosperForm (2 * (4 * X + 1) * (2 * X + 3) : ℚ[X]) (4 * X + 5) 1 (2 * (2 * X + 3))
    (4 * X + 1) :=
  isGosperForm_iff.2 ⟨fun h ↦ by simpa using congrArg (eval 0) h,
    by simp only [add_comp, mul_comp, X_comp, ofNat_comp, one_comp]; ring,
    fun _ ↦ isCoprime_one_left⟩

/-- Example 5.2.1: `x = -1` solves Gosper's equation `gosperOp 1 (2 (2X + 3)) x = 4X + 1`. -/
example : gosperOp (1 : ℚ[X]) (2 * (2 * X + 3)) (-1) = 4 * X + 1 := by
  simp only [gosperOp_apply, mul_comp, add_comp, X_comp, ofNat_comp, neg_comp, one_comp]
  ring

/-- `x = (X² - 11 X) / 2` solves Gosper's equation `x(X + 1) - x(X) = X - 5` for the Gosper form
`(1, 1, X - 5)` of `(X - 4) / (X - 5)`. -/
example : gosperOp (1 : ℚ[X]) 1 (C 2⁻¹ * (X ^ 2 - 11 * X)) = X - 5 := by
  simp only [gosperOp_apply, mul_comp, sub_comp, pow_comp, X_comp, C_comp, ofNat_comp, one_comp]
  have h2 : C (2⁻¹ : ℚ) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  linear_combination (X - 5) * h2

/-- Without `c(k + 1) ≠ 0` the soundness identity fails: here `z(5) - z(4) = 14 ≠ t(4) = -1`. -/
example :
    let x : ℚ → ℚ := fun k ↦ (k ^ 2 - 11 * k) / 2
    let z : ℚ → ℚ := fun k ↦ x k * (k - 5) / (k - 5)
    z 5 - z 4 = 14 ∧ (4 : ℚ) - 5 = -1 := by
  norm_num

end TauCeti.GosperChecks
