/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Zeros of locally uniform limits of holomorphic functions

Let holomorphic functions `F i` converge to `f` locally uniformly on an open set `U ⊆ ℂ`. By
Weierstrass's theorem all derivatives converge as well, so if `F i` frequently vanishes to order
at least `n` at a fixed point of `U` along the convergence filter, then so does `f`.

## Main results

* `TendstoLocallyUniformlyOn.natCast_le_analyticOrderAt`: a zero of order at least `n` at a fixed
  point passes to the limit.
-/

public section

open Filter

/-- **The order of vanishing at a point passes to locally uniform limits.** If functions `F i`,
eventually holomorphic on an open set `U ⊆ ℂ`, converge to `f` locally uniformly on `U`, and if
frequently `F i` vanishes to order at least `n` at a point `z` of `U`, then `f` vanishes to order at
least `n` at `z`. -/
theorem TendstoLocallyUniformlyOn.natCast_le_analyticOrderAt {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {l : Filter ι} {F : ι → ℂ → E} {f : ℂ → E} {U : Set ℂ}
    (hf : TendstoLocallyUniformlyOn F f l U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) {n : ℕ} (hn : ∃ᶠ i in l, n ≤ analyticOrderAt (F i) z) :
    n ≤ analyticOrderAt f z := by
  have hnhds := hU.mem_nhds hz
  have : l.NeBot := hn.neBot
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((hf.differentiableOn hF hU).analyticAt hnhds)]
  intro k hk
  refine isClosed_singleton.mem_of_frequently_of_tendsto ?_
    ((hf.iteratedDeriv hF hU k).tendsto_at hz)
  refine (hn.and_eventually hF).mono fun i hi ↦ ?_
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hi.2.analyticAt hnhds)).1 hi.1 k hk
