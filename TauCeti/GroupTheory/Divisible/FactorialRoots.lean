/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Divisible

/-!
# Compatible systems of factorial roots

A *compatible system of factorial roots* in a monoid `M` is a sequence `y : ℕ → M` with
`y (n + 1) ^ (n + 1) = y n` for every `n`, so that `y n` plays the role of an `n!`-th root of `y 0`.
In an `ℕ`-rootable monoid every element `x` starts one, obtained by taking roots one after the
other.

## Main definitions

* `TauCeti.factorialRoots x`: the compatible system of factorial roots of `x` in an `ℕ`-rootable
  monoid, obtained by taking roots one after the other.

## Main results

* `TauCeti.pow_factorial_div_factorial_eq`: in a compatible system, `y m ^ (m! / n!) = y n` for
  `n ≤ m`.
* `TauCeti.factorialRoots_succ_pow`: `factorialRoots x` is a compatible system.
-/

public section

open Nat

variable {M : Type*} [Monoid M]

namespace TauCeti

/-- In a compatible system of factorial roots `y (n + 1) ^ (n + 1) = y n` in a monoid, `y n` is
the `(m! / n!)`-th power of `y m` for `n ≤ m`. -/
theorem pow_factorial_div_factorial_eq {y : ℕ → M} (hy : ∀ n, y (n + 1) ^ (n + 1) = y n)
    {n m : ℕ} (hnm : n ≤ m) : y m ^ (m ! / n !) = y n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Nat.div_self (factorial_pos n), pow_one]
  | succ m hnm ih =>
    rw [factorial_succ, Nat.mul_div_assoc _ (factorial_dvd_factorial hnm), pow_mul, hy, ih]

/-- The compatible system of factorial roots of `x` in an `ℕ`-rootable monoid, obtained by taking
roots one after the other: `factorialRoots x 0 = x`, and `factorialRoots x (n + 1)` is the chosen
`(n + 1)`-th root `RootableBy.root` of `factorialRoots x n`. -/
noncomputable def factorialRoots [RootableBy M ℕ] (x : M) : ℕ → M
  | 0 => x
  | n + 1 => RootableBy.root (factorialRoots x n) (n + 1)

@[simp]
theorem factorialRoots_zero [RootableBy M ℕ] (x : M) : factorialRoots x 0 = x := by
  rw [factorialRoots]

/-- The term of `factorialRoots x` at level `n + 1` is the root chosen by `RootableBy.root`. -/
theorem factorialRoots_succ [RootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) = RootableBy.root (factorialRoots x n) (n + 1) := by
  rw [factorialRoots]

@[simp]
theorem factorialRoots_succ_pow [RootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) ^ (n + 1) = factorialRoots x n := by
  rw [factorialRoots, RootableBy.root_cancel _ n.succ_ne_zero]

end TauCeti
