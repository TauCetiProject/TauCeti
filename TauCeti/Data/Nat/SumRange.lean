/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sums and products over an initial segment of the natural numbers, for evaluation by the kernel

A statement about closed natural numbers that is checked by `decide +kernel` is evaluated by the
kernel, and the cost of a loop is the number of reduction steps it takes per iteration. The sum
`∑ k ∈ Finset.range n, f k` is expensive in this respect: the kernel has to unfold the finite set,
its underlying multiset and list, and the fold over that list.

`Nat.sumRange f n` is the same sum written as the recursor of `ℕ` applied to `n`, with the binary
operation `Nat.add` itself, which the kernel evaluates on binary representations in one step. Each
term then costs one unfolding of the recursor and one addition. Use `Nat.sumRange` in terms that
the kernel evaluates; `Nat.sumRange_eq_sum_range` is a simp lemma that rewrites it to the sum over
`Finset.range n`, which is the form to reason with. `Nat.prodRange` is the product in the same
form, with `Nat.mul` in the step.

## Main definitions

* `Nat.sumRange`: the sum `f 0 + ⋯ + f (n - 1)` of natural numbers, by recursion on `n`.
* `Nat.prodRange`: the product `f 0 * ⋯ * f (n - 1)` of natural numbers, by recursion on `n`.

## Main results

* `Nat.sumRange_eq_sum_range`: `Nat.sumRange f n = ∑ k ∈ Finset.range n, f k`.
* `Nat.sumRange_bif_eq_zero_iff`: a Boolean test holds at every number below `n` exactly when the
  sum `Nat.sumRange` that counts its failures is zero.
* `Nat.prodRange_eq_prod_range`: `Nat.prodRange f n = ∏ k ∈ Finset.range n, f k`.
-/

public section

namespace Nat

/-- **The sum `f 0 + ⋯ + f (n - 1)`**, as the recursor of `ℕ` applied to `n` with `Nat.add` in the
step. This is `∑ k ∈ Finset.range n, f k` (`Nat.sumRange_eq_sum_range`) in a form that costs the
kernel few reduction steps; use it in terms the kernel evaluates, and the sum over `Finset.range n`
everywhere else. -/
@[expose]
def sumRange (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc ↦ Nat.add acc (f k)) n

/-- The empty sum is zero. -/
theorem sumRange_zero (f : ℕ → ℕ) : sumRange f 0 = 0 :=
  (rfl)

/-- The sum of `n + 1` terms is the sum of the first `n` terms plus the term `f n`. -/
theorem sumRange_succ (f : ℕ → ℕ) (n : ℕ) : sumRange f (n + 1) = sumRange f n + f n :=
  (rfl)

/-- `Nat.sumRange f n` is the sum of `f` over `Finset.range n`. -/
@[simp]
theorem sumRange_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rw [sumRange_zero, Finset.sum_range_zero]
  | succ n ih => rw [sumRange_succ, ih, Finset.sum_range_succ]

/-- **A test that holds at every number below `n`.** The sum counts the numbers below `n` at which
`p` fails, so it is zero exactly when there are none. When `n` is a numeral and the kernel reduces
`p k` to `true` or `false` for every `k < n`, `decide +kernel` checks the left-hand side in one pass
over the numbers below `n`. -/
theorem sumRange_bif_eq_zero_iff {p : ℕ → Bool} {n : ℕ} :
    sumRange (fun k ↦ bif p k then 0 else 1) n = 0 ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumRange_succ, Nat.add_eq_zero_iff, ih, Nat.forall_lt_succ_right]
    cases p n <;> simp

/-- **The product `f 0 * ⋯ * f (n - 1)`**, as the recursor of `ℕ` applied to `n` with `Nat.mul` in
the step. This is `∏ k ∈ Finset.range n, f k` (`Nat.prodRange_eq_prod_range`) in a form that costs
the kernel few reduction steps; use it in terms the kernel evaluates, and the product over
`Finset.range n` everywhere else. -/
@[expose]
def prodRange (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 1 (fun k acc ↦ Nat.mul acc (f k)) n

/-- The empty product is one. -/
theorem prodRange_zero (f : ℕ → ℕ) : prodRange f 0 = 1 :=
  (rfl)

/-- The product of `n + 1` factors is the product of the first `n` factors times `f n`. -/
theorem prodRange_succ (f : ℕ → ℕ) (n : ℕ) : prodRange f (n + 1) = prodRange f n * f n :=
  (rfl)

/-- `Nat.prodRange f n` is the product of `f` over `Finset.range n`. -/
@[simp]
theorem prodRange_eq_prod_range (f : ℕ → ℕ) (n : ℕ) :
    prodRange f n = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rw [prodRange_zero, Finset.prod_range_zero]
  | succ n ih => rw [prodRange_succ, ih, Finset.prod_range_succ]

end Nat
