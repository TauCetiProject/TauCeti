/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.LinearAlgebra.Matrix.BirthDeath

import Mathlib.Tactic.FinCases

/-!
# The generator of the two-state chain

`TauCeti.twoStateGenerator a b` is the matrix `!![-a, a; b, -b]` on `Fin 2`. For nonnegative
real rates `a` and `b`, it is the rate matrix of the continuous-time chain that jumps from state
`0` to state `1` at rate `a` and from `1` to `0` at rate `b`. Rows index the starting state. The
rates are arbitrary elements of the entry ring; no sign condition is built in.

The square of the matrix is `-(a + b)` times itself
(`TauCeti.twoStateGenerator_mul_self`). It is the birth-death generator on `Fin (1 + 1)` with
the constant birth rate `a` and the constant death rate `b`
(`TauCeti.twoStateGenerator_eq_birthDeathGenerator`), so the results on birth-death generators
apply to it.

## Main definitions

* `TauCeti.twoStateGenerator a b`: the matrix `!![-a, a; b, -b]`.

## Main statements

* `TauCeti.twoStateGenerator_mul_self`: `Q * Q = -(a + b) • Q` for `Q = twoStateGenerator a b`.
* `TauCeti.twoStateGenerator_eq_birthDeathGenerator`: the two-state generator is a birth-death
  generator.

## References

* Rick Durrett, *Essentials of Stochastic Processes*, version 3.9 (May 2021), author's page,
  https://sites.math.duke.edu/~rtd/EOSP/EOSP2021.pdf, Section 4.2, Example 4.8 (two-state
  chains), p. 132.
-/

public section

namespace TauCeti

variable {R : Type*}

/-- The matrix `!![-a, a; b, -b]` on `Fin 2`. For nonnegative real rates `a` and `b`, it is the
generator of the chain that jumps from `0` to `1` at rate `a` and from `1` to `0` at rate `b`. -/
def twoStateGenerator [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-a, a; b, -b]

section Neg

variable [Neg R] (a b : R)

/-- The two-state generator as a matrix literal. -/
theorem twoStateGenerator_def : twoStateGenerator a b = !![-a, a; b, -b] :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_zero_zero : twoStateGenerator a b 0 0 = -a :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_zero_one : twoStateGenerator a b 0 1 = a :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_one_zero : twoStateGenerator a b 1 0 = b :=
  (rfl)

@[simp]
theorem twoStateGenerator_apply_one_one : twoStateGenerator a b 1 1 = -b :=
  (rfl)

end Neg

/-- The two-state generator is the birth-death generator on `Fin (1 + 1)` with the constant birth
rate `a` and the constant death rate `b`. -/
theorem twoStateGenerator_eq_birthDeathGenerator [AddGroup R] (a b : R) :
    twoStateGenerator a b = birthDeathGenerator 1 (fun _ ↦ a) (fun _ ↦ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [birthDeathGenerator_apply]

/-- The square of the two-state generator is `-(a + b)` times the generator. -/
theorem twoStateGenerator_mul_self [NonUnitalCommRing R] (a b : R) :
    twoStateGenerator a b * twoStateGenerator a b = -(a + b) • twoStateGenerator a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_comm b a, add_comm]

end TauCeti
