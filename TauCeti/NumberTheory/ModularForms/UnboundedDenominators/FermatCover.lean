/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.OneSubRoot
public import TauCeti.RingTheory.HahnSeries.BoundedDenominators

/-!
# Bounded denominators of the branches of the Fermat cover of the `λ`-line

For `n ≥ 1` the Fermat curve `uⁿ + vⁿ = 1` is a cover of the `λ`-line through `λ = uⁿ`. Near the
cusp `∞` its two coordinates have the normalized branches `u = 16 ^ (1 / n) x_n(t)`, where `x_n` is
the Kummer coordinate `TauCeti.ModularForm.modularLambdaKummerCoordinate n`, and
`v = (1 - 16 x) ^ (1 / n)`, the series `TauCeti.ModularForm.oneSubModularLambdaRoot n` in
`q = exp (π i τ)`, where `x = λ / 16`.

This file proves that the branch `v` and the Kummer coordinate `x_n` each have bounded
denominators exactly when `n ∣ 8`
(`TauCeti.ModularForm.hasBoundedDenominators_oneSubModularLambdaRoot_iff`,
`TauCeti.ModularForm.hasBoundedDenominators_modularLambdaKummerCoordinate_iff`), the same
exponents `1, 2, 4, 8` for both. The statement is about `x_n = 16 ^ (-1 / n) u`, not about `u`
itself: `u` agrees with `x_n` up to the constant factor `16 ^ (1 / n)`, which is irrational unless
`n ∣ 4`, so for `n = 8` the coefficients of `u = √2 x_8` are not even rational. Calegari, Dimitrov
and Tang observe that `1, 2, 4, 8` are exactly the `n` for which the Fermat cover corresponds to a
congruence subgroup, in accordance with their unbounded denominators theorem; this file proves
the statement about denominators only.

In both cases a power of the series is integral, so by the root property of bounded denominators
(`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map`) the series has
bounded denominators exactly when it is integral, which happens exactly when `n ∣ 8`
(`TauCeti.ModularForm.forall_coeff_oneSubModularLambdaRoot_mem_range_iff`,
`TauCeti.ModularForm.forall_coeff_modularLambdaKummerCoordinate_mem_range_iff`).

## Main results

* `TauCeti.ModularForm.hasBoundedDenominators_oneSubModularLambdaRoot_iff`: the branch `v` has
  bounded denominators exactly when `n ∣ 8`.
* `TauCeti.ModularForm.hasBoundedDenominators_modularLambdaKummerCoordinate_iff`: the Kummer
  coordinate `x_n` has bounded denominators exactly when `n ∣ 8`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, p. 628 and §1.1.3, p. 631.
-/

public section

open PowerSeries

namespace TauCeti.ModularForm

/-- **Bounded denominators of the branch `v`**: for `n ≥ 1`, the branch
`v = (1 - 16 x) ^ (1 / n)` of `(1 - λ) ^ (1 / n)` has bounded denominators exactly when `n ∣ 8`.
Since `vⁿ` is integral, bounded denominators force `v` to be integral. -/
theorem hasBoundedDenominators_oneSubModularLambdaRoot_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (oneSubModularLambdaRoot n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    (oneSubModularLambdaRoot_pow n), forall_coeff_oneSubModularLambdaRoot_mem_range_iff]

/-- **Bounded denominators of the Kummer coordinate `x_n`**: for `n ≥ 1`, the Kummer coordinate
`x_n`, with `x_n(t) ^ n = x(t ^ n)`, has bounded denominators exactly when `n ∣ 8`. Since `x_n ^ n`
is integral, bounded denominators force `x_n` to be integral. The branch `u = 16 ^ (1 / n) x_n` of
the Fermat cover is `x_n` up to the constant factor `16 ^ (1 / n)`, which is irrational unless
`n ∣ 4`; this theorem is about `x_n`. -/
theorem hasBoundedDenominators_modularLambdaKummerCoordinate_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (modularLambdaKummerCoordinate n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    ((modularLambdaKummerCoordinate_pow n).trans (map_expand _ _ _ _).symm),
    forall_coeff_modularLambdaKummerCoordinate_mem_range_iff]

end TauCeti.ModularForm
