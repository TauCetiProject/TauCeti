/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The order of `℘'` at the lattice points

Mathlib shows that the Weierstrass function `℘` has a pole of order `2` at every lattice point
(`PeriodPair.order_weierstrassP`). As `℘'` is the derivative of `℘`
(`PeriodPair.deriv_weierstrassP`), `meromorphicOrderAt_deriv_eq_sub_one` gives `℘'` a pole of
order `3` there, so `℘'` has no zeros on a punctured neighbourhood of a lattice point.

## Main results

* `PeriodPair.meromorphicOrderAt_derivWeierstrassP`: `℘'` has order `-3` at every lattice point.
* `PeriodPair.eventually_derivWeierstrassP_ne_zero`: `℘'` has no zeros on a punctured
  neighbourhood of a lattice point.
-/

public section

open Filter
open scoped Topology

namespace PeriodPair

variable (L : PeriodPair) {l₀ : ℂ}

/-- The derivative `℘'` of the Weierstrass function has a pole of order `3` at every lattice
point. -/
theorem meromorphicOrderAt_derivWeierstrassP (hl₀ : l₀ ∈ L.lattice) :
    meromorphicOrderAt ℘'[L] l₀ = -3 := by
  rw [← L.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num)
    ((L.order_weierstrassP l₀ hl₀).trans (by decide))]
  decide

/-- `℘'` has no zeros in a punctured neighbourhood of a lattice point. -/
theorem eventually_derivWeierstrassP_ne_zero (hl₀ : l₀ ∈ L.lattice) :
    ∀ᶠ z in 𝓝[≠] l₀, ℘'[L] z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (L.meromorphic_derivWeierstrassP l₀)).1 <| by
    rw [L.meromorphicOrderAt_derivWeierstrassP hl₀]
    decide

end PeriodPair
