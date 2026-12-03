/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import TauCeti.Algebra.Order.Interval.Floor
public import TauCeti.NumberTheory.Enclosure.Archimedean

/-!
# Recovering an integer from a real enclosure

`NonemptyInterval.uniqueInteger` returns the unique integer in a closed interval, if there is
exactly one. Validated numerics uses it to read off an integer from a rational enclosure of a
real number. This needs the enclosed real number to be known in advance to be an integer:
`uniqueInteger` only says which integer the interval contains, not that the enclosed number is
one. In particular an enclosure around `0` does not prove that an arbitrary real number
vanishes.

## Main results

* `TauCeti.RealEnclosure.eq_of_uniqueInteger_eq_some`: if an integer `z` has a real enclosure on
  which `uniqueInteger` returns `w`, then `z = w`.

The file ends with computed checks: `[3/4, 5/4]` returns `1`; `[0, 1]` and the singleton `1/2`
return `none`.

## References

* F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*,
  arXiv:1611.02831, §2.3, pp. 3–4.
-/

public section

namespace TauCeti.RealEnclosure

/-- If an integer `z` has a real enclosure on whose interval `uniqueInteger` returns `w`, then
`z = w`. -/
theorem eq_of_uniqueInteger_eq_some {z w : ℤ} (E : RealEnclosure (z : ℝ))
    (h : E.interval.uniqueInteger = some w) : z = w :=
  (NonemptyInterval.uniqueInteger_eq_some_iff.1 h).2 z <| E.ratCast_mem_Icc_iff.1 <| by
    rw [Rat.cast_intCast]
    exact E.mem_Icc

end TauCeti.RealEnclosure

example : (⟨(3 / 4, 5 / 4), by norm_num⟩ : NonemptyInterval ℚ).uniqueInteger = some 1 := by
  norm_num [NonemptyInterval.uniqueInteger_def]

example : (⟨(0, 1), by norm_num⟩ : NonemptyInterval ℚ).uniqueInteger = none := by
  norm_num [NonemptyInterval.uniqueInteger_def]

example : (NonemptyInterval.pure (1 / 2 : ℚ)).uniqueInteger = none := by
  norm_num [NonemptyInterval.uniqueInteger_def]
