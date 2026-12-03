/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partial sums of a sequence of random variables

For a sequence of random variables `X i : Ω → β`, the partial sum `partialSum X n ω` is
`X 0 ω + ⋯ + X (n - 1) ω`, the sum over `Finset.range n`; in particular the empty partial sum is
`0`. A random series `∑ X i` converges at `ω` when `n ↦ partialSum X n ω` has a limit, and the
criteria for the convergence of series of independent random variables (the two- and three-series
theorems, Lévy's equivalence theorem) and the maximal inequalities behind them are statements
about these partial sums.

## Main declarations

* `TauCeti.Probability.partialSum`: the `n`-th partial sum of a sequence of random variables.
* `TauCeti.Probability.partialSum_apply`, `TauCeti.Probability.partialSum_zero`,
  `TauCeti.Probability.partialSum_succ`: its value as a `Finset.range` sum, at `0`, and the
  recursion adding the next term.
-/

public section

open Finset

namespace TauCeti.Probability

variable {Ω β : Type*} [AddCommMonoid β]

/-- The `n`-th partial sum `X 0 ω + ⋯ + X (n - 1) ω` of a sequence of random variables, the sum
over `Finset.range n`; it is `0` for `n = 0`. -/
def partialSum (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) : β :=
  ∑ i ∈ range n, X i ω

/-- The `n`-th partial sum is the sum of the first `n` terms. -/
theorem partialSum_apply (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ i ∈ range n, X i ω := (rfl)

/-- The empty partial sum is `0`. -/
@[simp]
theorem partialSum_zero (X : ℕ → Ω → β) : partialSum X 0 = 0 := by
  funext ω
  simp [partialSum_apply]

/-- The next partial sum adds the next term. -/
theorem partialSum_succ (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω := by
  simp [partialSum_apply, sum_range_succ]

end TauCeti.Probability
