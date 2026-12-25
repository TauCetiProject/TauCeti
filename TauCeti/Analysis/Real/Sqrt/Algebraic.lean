/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Square roots of algebraic real numbers

The square root `√x` of a real number `x` algebraic over a commutative ring `R` is algebraic over
`R`: for `x ≥ 0` it is a root of `X ^ 2 - x`, and for `x < 0` it is `0`. For instance `√2` is
algebraic over `ℚ`.
-/

public section

namespace IsAlgebraic

/-- The square root of an algebraic real number is algebraic. -/
theorem sqrt {R : Type*} [CommRing R] [Algebra R ℝ] {x : ℝ} (hx : IsAlgebraic R x) :
    IsAlgebraic R √x := by
  rcases le_total 0 x with h | h
  · exact .of_pow two_pos <| by rwa [Real.sq_sqrt h]
  · have := (algebraMap R ℝ).domain_nontrivial
    rw [Real.sqrt_eq_zero_of_nonpos h]
    exact isAlgebraic_zero

end IsAlgebraic
