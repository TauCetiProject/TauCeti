/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic

/-!
# The OR and the AND functions

This file defines the OR and the AND functions on `n` Boolean variables.

## Main definitions

* `orFn n`: the OR function on `n` variables.
* `andFn n`: the AND function on `n` variables.

## Main statements

* `orFn_eq_true_iff`: the value of `orFn n` is `true` if and only if some variable is `true`.
* `andFn_eq_true_iff`: the value of `andFn n` is `true` if and only if each variable is `true`.
-/

public section

namespace TauCeti

variable {n : ℕ} {x : Fin n → Bool}

variable (n) in
/-- The OR function on `n` variables: its value is `true` if and only if some variable is
`true`. -/
def orFn (x : Fin n → Bool) : Bool :=
  decide (∃ i, x i = true)

/-- The value of `orFn n` at `x` is `true` if and only if some variable is `true`. -/
@[simp]
theorem orFn_eq_true_iff : orFn n x = true ↔ ∃ i, x i = true :=
  decide_eq_true_iff

/-- The value of `orFn n` at `x` is `false` if and only if each variable is `false`. -/
@[simp]
theorem orFn_eq_false_iff : orFn n x = false ↔ ∀ i, x i = false := by
  simp only [← Bool.not_eq_true, orFn_eq_true_iff, not_exists]

variable (n) in
/-- The AND function on `n` variables: its value is `true` if and only if each variable is
`true`. -/
def andFn (x : Fin n → Bool) : Bool :=
  decide (∀ i, x i = true)

/-- The value of `andFn n` at `x` is `true` if and only if each variable is `true`. -/
@[simp]
theorem andFn_eq_true_iff : andFn n x = true ↔ ∀ i, x i = true :=
  decide_eq_true_iff

/-- The value of `andFn n` at `x` is `false` if and only if some variable is `false`. -/
@[simp]
theorem andFn_eq_false_iff : andFn n x = false ↔ ∃ i, x i = false := by
  simp only [← Bool.not_eq_true, andFn_eq_true_iff, not_forall]

end TauCeti
