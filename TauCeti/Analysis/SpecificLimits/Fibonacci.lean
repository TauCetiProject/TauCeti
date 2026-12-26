/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The Fibonacci numbers tend to infinity

Mathlib's `Mathlib.Analysis.SpecificLimits.Fibonacci` computes the limit of the ratio of
consecutive Fibonacci numbers. This file records the cruder fact that the Fibonacci numbers
themselves tend to infinity, which follows from `n ≤ fib n + 1`.

## Main statements

* `Nat.tendsto_fib_atTop`: `fib n → ∞` as `n → ∞`.
-/

public section

open Filter

namespace Nat

/-- The Fibonacci numbers tend to infinity. -/
theorem tendsto_fib_atTop : Tendsto fib atTop atTop :=
  tendsto_atTop_mono (fun n => by have := le_fib_add_one n; omega) (tendsto_sub_atTop_nat 1)

end Nat
