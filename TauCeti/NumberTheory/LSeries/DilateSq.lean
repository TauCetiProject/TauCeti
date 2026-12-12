/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq

/-!
# The L-series of an arithmetic function dilated by squares

The dilation `f_□` of an arithmetic function `f` by squares (`ArithmeticFunction.dilateSq`) has
the value `f(m)` at `m²` and vanishes off the perfect squares, so its L-series at `s` is the
L-series of `f` at `2 s`: `LSeries f_□ s = ∑ f(m) (m²)^(-s) = ∑ f(m) m^(-2s) = LSeries f (2 s)`,
for every `s`, and either series converges absolutely exactly when the other does. For instance,
for a Dirichlet character `χ` of nonzero modulus, viewed as an arithmetic function,
`LSeries χ_□ s = LSeries χ (2 s)` for every `s`, and this is the Dirichlet L-function
`LFunction χ (2 s)` when `1 < (2 * s).re` (`DirichletCharacter.LFunction_eq_LSeries`).

## Main results

* `ArithmeticFunction.term_dilateSq_sq`, `ArithmeticFunction.term_dilateSq_eq_zero`: the term of
  the L-series of `f_□` at `m²` is the term of the L-series of `f` at `m`, taken at `2 s`, and
  the terms off the squares vanish.
* `ArithmeticFunction.LSeries_dilateSq`: `LSeries f_□ s = LSeries f (2 s)`.
* `ArithmeticFunction.LSeriesSummable_dilateSq_iff`,
  `ArithmeticFunction.LSeriesHasSum_dilateSq_iff`: the L-series of `f_□` converges absolutely at
  `s`, respectively has sum `a` there, exactly when that of `f` does at `2 s`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series.
-/

public section

open scoped LSeries.notation

namespace ArithmeticFunction

variable (f : ArithmeticFunction ℂ) (s : ℂ)

/-- The term of the L-series of `f_□` at `m²` is the term of the L-series of `f` at `m`, taken at
`2 s`. -/
@[simp]
theorem term_dilateSq_sq (m : ℕ) :
    LSeries.term ↗f.dilateSq s (m ^ 2) = LSeries.term ↗f (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [LSeries.term_of_ne_zero (pow_ne_zero 2 hm), LSeries.term_of_ne_zero hm, dilateSq_apply_sq,
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Nat.cast_ofNat]

/-- The terms of the L-series of `f_□` vanish off the perfect squares. -/
theorem term_dilateSq_eq_zero {n : ℕ} (hn : n ∉ Set.range fun m : ℕ ↦ m ^ 2) :
    LSeries.term ↗f.dilateSq s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, dilateSq_apply_of_not_isSquare _ fun ⟨m, hm⟩ ↦
    hn ⟨m, by rw [hm, ← sq]⟩, zero_div]

/-- The L-series of `f_□` converges absolutely at `s` if and only if the L-series of `f`
converges absolutely at `2 s`. -/
theorem LSeriesSummable_dilateSq_iff :
    LSeriesSummable ↗f.dilateSq s ↔ LSeriesSummable ↗f (2 * s) := by
  rw [LSeriesSummable, LSeriesSummable, ← (Nat.pow_left_injective two_ne_zero).summable_iff
    fun n hn ↦ term_dilateSq_eq_zero f s hn]
  exact Iff.of_eq (congrArg Summable (funext (term_dilateSq_sq f s)))

/-- **The L-series of a function dilated by squares.** `LSeries f_□ s = LSeries f (2 s)`. -/
theorem LSeries_dilateSq : LSeries ↗f.dilateSq s = LSeries ↗f (2 * s) := by
  rw [LSeries, LSeries, ← (Nat.pow_left_injective two_ne_zero).tsum_eq fun n hn ↦
    by_contra fun h ↦ hn (term_dilateSq_eq_zero f s h)]
  exact tsum_congr (term_dilateSq_sq f s)

/-- The L-series of `f_□` has sum `a` at `s` if and only if the L-series of `f` has sum `a` at
`2 s`. -/
theorem LSeriesHasSum_dilateSq_iff {a : ℂ} :
    LSeriesHasSum ↗f.dilateSq s a ↔ LSeriesHasSum ↗f (2 * s) a := by
  simp only [LSeriesHasSum_iff, LSeriesSummable_dilateSq_iff, LSeries_dilateSq]

end ArithmeticFunction
