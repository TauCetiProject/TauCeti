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
* `TauCeti.pow_succ_factorial_div_succ_factorial_eq`, `TauCeti.pow_succ_factorial_eq`: the same
  for systems shifted by one, with `y (n + 1) ^ (n + 2) = y n`, so that `y n ^ (n + 1)! = y 0`.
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

/-- The shifted form of `TauCeti.pow_factorial_div_factorial_eq`: in a system with
`y (n + 1) ^ (n + 2) = y n` in a monoid, so that `y n` plays the role of an `(n + 1)!`-th root of
`y 0`, `y n` is the `((m + 1)! / (n + 1)!)`-th power of `y m` for `n ≤ m`. -/
theorem pow_succ_factorial_div_succ_factorial_eq {y : ℕ → M}
    (hy : ∀ n, y (n + 1) ^ (n + 2) = y n) {n m : ℕ} (hnm : n ≤ m) :
    y m ^ ((m + 1)! / (n + 1)!) = y n :=
  pow_factorial_div_factorial_eq (y := fun k => y (k - 1))
    (fun k => by cases k with | zero => simp | succ k => simpa using hy k) (Nat.succ_le_succ hnm)

/-- In a system with `y 0 = x` and `y (n + 1) ^ (n + 2) = y n` in a monoid, every `y n` is an
`(n + 1)!`-th root of `x`. -/
theorem pow_succ_factorial_eq {y : ℕ → M} {x : M} (h0 : y 0 = x)
    (hy : ∀ n, y (n + 1) ^ (n + 2) = y n) (n : ℕ) : y n ^ (n + 1)! = x := by
  simpa [h0] using pow_succ_factorial_div_succ_factorial_eq hy (Nat.zero_le n)

/-- The compatible system of factorial roots of `x` in an `ℕ`-rootable monoid, obtained by taking
roots one after the other: `factorialRoots x 0 = x`, and `factorialRoots x (n + 1)` is an
`(n + 1)`-th root of `factorialRoots x n`, chosen with `Classical.choose`. -/
noncomputable def factorialRoots [IsRootableBy M ℕ] (x : M) : ℕ → M
  | 0 => x
  | n + 1 => Classical.choose (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero)

@[simp]
theorem factorialRoots_zero [IsRootableBy M ℕ] (x : M) : factorialRoots x 0 = x := by
  rw [factorialRoots]

/-- The term of `factorialRoots x` at level `n + 1` is the root chosen by `Classical.choose`. -/
theorem factorialRoots_succ [IsRootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) =
      Classical.choose (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero) := by
  rw [factorialRoots]

@[simp]
theorem factorialRoots_succ_pow [IsRootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) ^ (n + 1) = factorialRoots x n := by
  rw [factorialRoots_succ]
  exact Classical.choose_spec (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero)

end TauCeti
