/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Sylvester's sequence

*Sylvester's sequence* is defined by `s 0 = 2` and `s (k + 1) = s k ^ 2 - s k + 1`. Its terms are
`2, 3, 7, 43, 1807, 3263443, …`. Equivalently, each term is one more than the product of all the
earlier ones, `s k = s 0 * s 1 * ⋯ * s (k - 1) + 1`, the empty product giving `s 0 = 2`.

The sequence is strictly increasing, its terms are pairwise coprime, and it grows doubly
exponentially: `s (k + 1) ≥ 2 ^ 2 ^ k + 1`. As mathematical background, not proved in this file:
the reciprocals of its terms sum to `1`, and starting from `1`, each reciprocal `1 / s k` is the
largest unit fraction strictly below the current remainder `1 - ∑_{j < k} 1 / s j` (allowing
equality with the remainder would give `1 / 1` at the first step and stop). The sequence is
indexed here from `0`.

## Main definitions

* `Nat.sylvester k`: the `k`-th term of Sylvester's sequence.

## Main results

* `Nat.sylvester_eq_prod_add_one`: `sylvester k = ∏ j ∈ Finset.range k, sylvester j + 1`.
* `TauCeti.sylvester_strictMono`: the sequence is strictly increasing.
* `TauCeti.coprime_sylvester_sylvester_iff`: two terms are coprime exactly when their indices
  differ.
* `Nat.two_pow_two_pow_add_one_le_sylvester_succ`: `2 ^ 2 ^ k + 1 ≤ sylvester (k + 1)`.

## References

* M. B. Nathanson, *Underapproximation by Egyptian fractions*, §1, equation (4).
* Ji Hoon Chun, *Egyptian fractions, Sylvester's sequence, and the Erdős–Straus conjecture*,
  §1.5.2, p. 5, for the quadratic recursion indexed from `0`.
-/

public section

open Finset

namespace Nat

/-- Sylvester's sequence `2, 3, 7, 43, 1807, …`: `s 0 = 2` and `s (k + 1) = s k ^ 2 - s k + 1`. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | k + 1 => sylvester k ^ 2 - sylvester k + 1

end Nat

namespace TauCeti

open Nat

/-- The first term of Sylvester's sequence is `2`. -/
@[simp]
theorem sylvester_zero : sylvester 0 = 2 := by
  rw [sylvester]

end TauCeti

namespace Nat

/-- The quadratic recursion of Sylvester's sequence. -/
theorem sylvester_succ (k : ℕ) : sylvester (k + 1) = sylvester k ^ 2 - sylvester k + 1 := by
  rw [sylvester]

/-- A term that is at least `2` is smaller than the next term. -/
private theorem sylvester_lt_sylvester_succ_of_two_le {k : ℕ} (h : 2 ≤ sylvester k) :
    sylvester k < sylvester (k + 1) := by
  have h2 : 2 * sylvester k ≤ sylvester k ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ h
  rw [sylvester_succ]
  omega

/-- Every term of Sylvester's sequence is at least `2`. -/
theorem two_le_sylvester (k : ℕ) : 2 ≤ sylvester k := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (sylvester_lt_sylvester_succ_of_two_le ih).le

grind_pattern two_le_sylvester => sylvester k

/-- The recursion without subtraction: `s (k + 1) + s k = s k ^ 2 + 1`. -/
theorem sylvester_succ_add_sylvester (k : ℕ) :
    sylvester (k + 1) + sylvester k = sylvester k ^ 2 + 1 := by
  have h : sylvester k ≤ sylvester k ^ 2 := Nat.le_self_pow two_ne_zero _
  rw [sylvester_succ]
  omega

/-- The recursion in product form: `s (k + 1) = s k * (s k - 1) + 1`. -/
theorem sylvester_succ_eq_mul_sub_one_add_one (k : ℕ) :
    sylvester (k + 1) = sylvester k * (sylvester k - 1) + 1 := by
  rw [sylvester_succ, Nat.mul_sub_one, sq]

/-- **Each term is one more than the product of the earlier terms**:
`s k = s 0 * s 1 * ⋯ * s (k - 1) + 1`. For `k = 0` the product is empty and `s 0 = 2`. -/
theorem sylvester_eq_prod_add_one (k : ℕ) :
    sylvester k = ∏ j ∈ range k, sylvester j + 1 := by
  -- The product of the first `k` terms is `s k - 1`, by induction along the range.
  have hprod : ∏ j ∈ range k, sylvester j = sylvester k - 1 :=
    prod_range_induction sylvester (fun j ↦ sylvester j - 1) (by simp) k fun j _ ↦ by
      rw [sylvester_succ_eq_mul_sub_one_add_one, Nat.add_sub_cancel, mul_comm]
  rw [hprod, Nat.sub_add_cancel (Nat.le_of_succ_le (two_le_sylvester k))]

/-- **Doubly exponential growth**: `2 ^ 2 ^ k + 1 ≤ s (k + 1)`. -/
theorem two_pow_two_pow_add_one_le_sylvester_succ (k : ℕ) :
    2 ^ 2 ^ k + 1 ≤ sylvester (k + 1) := by
  induction k with
  | zero => simp [sylvester_succ]
  | succ k ih =>
    have h1 : 2 ^ 2 ^ k ≤ sylvester (k + 1) - 1 := Nat.le_sub_one_of_lt ih
    have h2 : 2 ^ 2 ^ k ≤ sylvester (k + 1) := h1.trans (Nat.sub_le _ _)
    rw [sylvester_succ_eq_mul_sub_one_add_one (k + 1), pow_succ, pow_mul, sq]
    exact Nat.add_le_add_right (Nat.mul_le_mul h2 h1) 1

end Nat

namespace TauCeti

open Nat

/-- Sylvester's sequence is strictly increasing. -/
theorem sylvester_strictMono : StrictMono sylvester :=
  strictMono_nat_of_lt_succ fun k ↦ sylvester_lt_sylvester_succ_of_two_le (two_le_sylvester k)

/-- An earlier term divides the predecessor of a later one. -/
theorem sylvester_dvd_sylvester_sub_one {i j : ℕ} (h : i < j) :
    sylvester i ∣ sylvester j - 1 := by
  rw [sylvester_eq_prod_add_one j, Nat.add_sub_cancel]
  exact dvd_prod_of_mem _ (mem_range.2 h)

/-- **Distinct terms of Sylvester's sequence are coprime**: two terms are coprime exactly when
their indices differ. -/
@[simp]
theorem coprime_sylvester_sylvester_iff {i j : ℕ} :
    (sylvester i).Coprime (sylvester j) ↔ i ≠ j := by
  -- For `i < j` the earlier term divides the predecessor of the later one, which is coprime to
  -- the later one.
  have hp : Pairwise (Function.onFun Nat.Coprime sylvester) :=
    (Std.Symm.pairwise_on sylvester).2 fun i j hij ↦
      Nat.Coprime.of_dvd_left (sylvester_dvd_sylvester_sub_one hij)
        ((Nat.coprime_self_sub_right (Nat.le_of_succ_le (two_le_sylvester j))).2
          (by simp)).symm
  refine ⟨fun h hij ↦ ?_, fun h ↦ hp h⟩
  rw [hij, Nat.coprime_self] at h
  have := two_le_sylvester j
  omega

/-! ### Examples -/

/-- The term `sylvester k` is an E-matching trigger for the lower bound `2 ≤ sylvester k`; here
`grind` uses it. -/
example (k : ℕ) : 0 < sylvester k - 1 := by
  grind

/-- The first five terms are `2, 3, 7, 43, 1807`. -/
example : sylvester 0 = 2 ∧ sylvester 1 = 3 ∧ sylvester 2 = 7 ∧ sylvester 3 = 43 ∧
    sylvester 4 = 1807 := by
  decide

/-- `s 4 = s 0 * s 1 * s 2 * s 3 + 1 = 2 * 3 * 7 * 43 + 1`. -/
example : sylvester 4 = sylvester 0 * sylvester 1 * sylvester 2 * sylvester 3 + 1 := by
  decide

/-- The step is `s ↦ s ^ 2 - s + 1`, not the affine map `s ↦ 2 s + 1`: `s 3 = 43 ≠ 2 * 7 + 1`. -/
example : sylvester 3 ≠ 2 * sylvester 2 + 1 := by
  decide

end TauCeti
