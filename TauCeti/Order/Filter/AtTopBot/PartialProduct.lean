/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Limits of the partial products of a sequence

The partial products of a sequence `g : ℕ → M` can be taken over `i < n` or over `i ≤ n`. The
first ones are usual in statements on series and products, the second ones for processes, whose
value at time `n` may depend on the time `n` itself. Both sequences have the same limits.

## Main results

* `TauCeti.tendsto_prod_Iic_iff_tendsto_prod_range`,
  `TauCeti.tendsto_sum_Iic_iff_tendsto_sum_range`: the products (sums) over `i ≤ n` tend to a filter
  if and only if those over `i < n` do.
-/

public section

open Filter Finset

namespace TauCeti

/-- The products of a sequence over `i ≤ n` tend to a filter if and only if those over `i < n`
do. -/
@[to_additive /-- The sums of a sequence over `i ≤ n` tend to a filter if and only if those over
`i < n` do. -/]
theorem tendsto_prod_Iic_iff_tendsto_prod_range {M : Type*} [CommMonoid M] {g : ℕ → M}
    {l : Filter M} :
    Tendsto (fun n ↦ ∏ i ∈ Iic n, g i) atTop l ↔ Tendsto (fun n ↦ ∏ i ∈ range n, g i) atTop l := by
  simp only [← Nat.range_succ_eq_Iic]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ ∏ i ∈ range n, g i) 1

end TauCeti
