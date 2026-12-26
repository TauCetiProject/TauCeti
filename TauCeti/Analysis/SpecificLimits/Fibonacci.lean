/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Fibonacci numbers tend to infinity

Mathlib's `Mathlib.Analysis.SpecificLimits.Fibonacci` computes the limit of the ratio of
consecutive Fibonacci numbers. This file records the cruder fact that the Fibonacci numbers
themselves tend to infinity, which follows from `n ≤ fib n + 1`, and the consequence that
`1 / fib (n + 1) ^ 2 → 0`, the rate at which the cylinders of the Gauss map shrink.

## Main statements

* `Nat.tendsto_fib_atTop`: `fib n → ∞` as `n → ∞`.
* `Nat.tendsto_inv_fib_add_one_sq_atTop_nhds_zero`: `1 / fib (n + 1) ^ 2 → 0` as `n → ∞`.
-/

public section

open Filter
open scoped Topology

namespace Nat

/-- The Fibonacci numbers tend to infinity. -/
theorem tendsto_fib_atTop : Tendsto fib atTop atTop :=
  tendsto_atTop_mono (fun n => by have := le_fib_add_one n; omega) (tendsto_sub_atTop_nat 1)

/-- The reciprocal squares `1 / fib (n + 1) ^ 2` of the Fibonacci numbers tend to zero. -/
theorem tendsto_inv_fib_add_one_sq_atTop_nhds_zero :
    Tendsto (fun n : ℕ => ((fib (n + 1) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_fib_atTop.comp (tendsto_add_atTop_nat 1))))

end Nat
