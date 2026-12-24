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

This file proves that each branch has bounded denominators exactly when `n ∣ 8`
(`TauCeti.ModularForm.hasBoundedDenominators_oneSubModularLambdaRoot_iff`,
`TauCeti.ModularForm.hasBoundedDenominators_modularLambdaKummerCoordinate_iff`), the same
exponents `1, 2, 4, 8` for both. Calegari, Dimitrov and Tang observe that these are exactly the
`n` for which the Fermat cover corresponds to a congruence subgroup, in accordance with their
unbounded denominators theorem; this file proves the statement about denominators only.

In both cases a power of the branch is integral, so by the root property of bounded denominators
(`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow`) the branch has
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

/-- The root property over `ℤ ⊆ ℚ`, stated with `Int.castRingHom`: a rational power series `f`
some power `f ^ n`, `n ≠ 0`, of which has integer coefficients has bounded denominators exactly
when it has integer coefficients. -/
private theorem hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map {f : ℚ⟦X⟧} {g : ℤ⟦X⟧}
    {n : ℕ} (hn : n ≠ 0) (hfg : f ^ n = map (Int.castRingHom ℚ) g) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).HasBoundedDenominators ℤ ↔
      ∀ k, coeff k f ∈ (Int.castRingHom ℚ).range := by
  -- `IsInteger ℤ x` is membership in the range of `algebraMap ℤ ℚ = Int.castRingHom ℚ`
  have hint (x : ℚ) : IsLocalization.IsInteger ℤ x ↔ x ∈ (Int.castRingHom ℚ).range := by
    rw [IsLocalization.IsInteger, algebraMap_int_eq, RingHom.mem_rangeS, RingHom.mem_range]
  refine (HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow hn
    fun k ↦ ?_).trans (forall_congr' fun k ↦ hint _)
  rw [hint, hfg, coeff_map]
  exact RingHom.mem_range_self _ _

/-- **Bounded denominators of the branch `v`**: for `n ≥ 1`, the branch
`v = (1 - 16 x) ^ (1 / n)` of `(1 - λ) ^ (1 / n)` has bounded denominators exactly when `n ∣ 8`.
Since `vⁿ` is integral, bounded denominators force `v` to be integral. -/
theorem hasBoundedDenominators_oneSubModularLambdaRoot_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (oneSubModularLambdaRoot n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  rw [hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    (oneSubModularLambdaRoot_pow n), forall_coeff_oneSubModularLambdaRoot_mem_range_iff]

/-- **Bounded denominators of the branch `u`**: for `n ≥ 1`, the Kummer coordinate `x_n`, with
`x_n(t) ^ n = x(t ^ n)`, has bounded denominators exactly when `n ∣ 8`. Since `x_n ^ n` is
integral, bounded denominators force `x_n` to be integral. -/
theorem hasBoundedDenominators_modularLambdaKummerCoordinate_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (modularLambdaKummerCoordinate n)).HasBoundedDenominators ℤ ↔
      n ∣ 8 := by
  rw [hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    ((modularLambdaKummerCoordinate_pow n).trans (map_expand _ _ _ _).symm),
    forall_coeff_modularLambdaKummerCoordinate_mem_range_iff]

end TauCeti.ModularForm
