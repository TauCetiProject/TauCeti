/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Coprimality in the progression `1 + Q! k`

The numbers `1 + Q ! * k` have no prime divisor up to `Q`, and two of them whose indices differ by
at most `Q` are coprime. So they supply arbitrarily many pairwise coprime moduli in arithmetic
progression, all of whose prime divisors are large. Such moduli are used with the Chinese remainder
theorem to code finite sequences of numbers.

## Main results

* `Nat.Prime.lt_of_dvd_one_add_factorial_mul`: a prime divisor of `1 + Q ! * k` exceeds `Q`.
* `Nat.coprime_one_add_factorial_mul`: `1 + Q ! * i` and `1 + Q ! * j` are coprime if `i ≠ j`
  differ by at most `Q`.
-/

public section

namespace Nat

open scoped Nat

/-- A prime divisor of `1 + Q ! * k` is greater than `Q`. -/
theorem Prime.lt_of_dvd_one_add_factorial_mul {p Q k : ℕ} (hp : p.Prime) (h : p ∣ 1 + Q ! * k) :
    Q < p :=
  not_le.1 fun hle ↦ hp.one_lt.ne' <| Nat.dvd_one.1 <|
    (Nat.dvd_add_left ((hp.dvd_factorial.2 hle).mul_right k)).1 h

/-- The numbers `1 + Q ! * i` and `1 + Q ! * j` are coprime if `i ≠ j` differ by at most `Q`. -/
theorem coprime_one_add_factorial_mul {i j Q : ℕ} (hij : i ≠ j) (hi : i ≤ j + Q)
    (hj : j ≤ i + Q) : Coprime (1 + Q ! * i) (1 + Q ! * j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm hj hi (by omega)).symm
  simpa only [mul_comm, add_comm] using
    coprime_mul_succ (n := i) (m := j) (a := Q !) (dvd_factorial (by omega) (by omega))

end Nat
