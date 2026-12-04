/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Translates of finite sets eventually leave every finite set

Translating a finite set `J` of natural numbers or integers by `n` moves it off any given finite
set `I` once `n` is large: every element of `I` and of `J` has absolute value at most some bound
`M`, and a translate by more than `2 M` lies above all of `I`. These are the escape conditions
behind mixing of the one- and two-sided Bernoulli shifts.

## Main results

* `TauCeti.eventually_forall_add_notMem_nat`: for finite `I, J ⊆ ℕ`, eventually `J + n` misses `I`.
* `TauCeti.eventually_forall_add_notMem_int`: for finite `I, J ⊆ ℤ`, eventually `n + J` misses
  `I`.
-/

public section

open Filter

namespace TauCeti

/-- Translation by `n` eventually moves every finite set of natural numbers off every finite
set. -/
theorem eventually_forall_add_notMem_nat (I J : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ j ∈ J, j + n ∉ I := by
  filter_upwards [eventually_gt_atTop (I.sup id)] with n hn j _ hjI
  have := Finset.le_sup (f := id) hjI
  simp only [id] at this
  omega

/-- Translation by a natural number `n` eventually moves every finite set of integers off every
finite set. -/
theorem eventually_forall_add_notMem_int (I J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ J, (n : ℤ) + j ∉ I := by
  filter_upwards [eventually_gt_atTop (I.sup Int.natAbs + J.sup Int.natAbs)] with n hn j hj hjI
  have h₁ := Finset.le_sup (f := Int.natAbs) hj
  have h₂ := Finset.le_sup (f := Int.natAbs) hjI
  omega

end TauCeti
