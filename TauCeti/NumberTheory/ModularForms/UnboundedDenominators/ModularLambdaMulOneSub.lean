/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.MulOneSubRoot
public import TauCeti.RingTheory.HahnSeries.BoundedDenominators

/-!
# Bounded denominators of the roots of `λ (1 - λ) / 16`

The modular function `h = λ (1 - λ) / 16 = q ∏_{m odd} (1 + q^m)⁻²⁴` in the nome
`q = exp (π i τ)` is a nowhere-vanishing weak modular function on the theta group `⟨Γ(2), S⟩`
(`TauCeti.ModularForm.isWeakForm_modularLambda_mul_one_sub_div_sixteen`). Calegari, Dimitrov and
Tang use its roots to illustrate the unbounded denominators theorem: for `n ≥ 1`, the branch
`h ^ (1 / n)` with leading term `q ^ (1 / n)` has bounded denominators exactly when `n ∣ 24`,
and these are exactly the `n` for which the branch is a modular function on a congruence
subgroup.

This file proves the statement about denominators, for the branch
`y_n(t) = t w_n(t ^ n)` in `t = q ^ (1 / n)`
(`TauCeti.ModularForm.hasBoundedDenominators_modularLambdaMulOneSubCoordinate_iff`) and for the root
`w_n = (h / q) ^ (1 / n)`
(`TauCeti.ModularForm.hasBoundedDenominators_modularLambdaMulOneSubUnit_iff`).
In both cases a power of the series is integral, so by the root property of bounded denominators
(`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map`) the series has bounded
denominators exactly when it is integral, which happens exactly when `n ∣ 24`
(`TauCeti.ModularForm.forall_coeff_modularLambdaMulOneSubCoordinate_mem_range_iff`). The statement
that the branch is congruence exactly when `n ∣ 24` is not proved here.

## Main results

* `TauCeti.ModularForm.hasBoundedDenominators_modularLambdaMulOneSubUnit_iff`: the root
  `w_n = (h / q) ^ (1 / n)` has bounded denominators exactly when `n ∣ 24`.
* `TauCeti.ModularForm.hasBoundedDenominators_modularLambdaMulOneSubCoordinate_iff`: the branch
  `y_n` of `h ^ (1 / n)` has bounded denominators exactly when `n ∣ 24`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, (1.0.4) and the following discussion, p. 629.
-/

public section

open PowerSeries

namespace TauCeti.ModularForm

/-- **Bounded denominators of the root `w_n`**: for `n ≥ 1`, the root `w_n = (h / q) ^ (1 / n)` of
the unit `h / q = ∏_{m odd} (1 + q^m)⁻²⁴`, where `h = λ (1 - λ) / 16`, has bounded denominators
exactly when `n ∣ 24`. Since `w_n ^ n` is integral, bounded denominators force `w_n` to be
integral. -/
theorem hasBoundedDenominators_modularLambdaMulOneSubUnit_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (modularLambdaMulOneSubUnit n)).HasBoundedDenominators ℤ ↔
      n ∣ 24 := by
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    (modularLambdaMulOneSubUnit_pow n), forall_coeff_modularLambdaMulOneSubUnit_mem_range_iff]

/-- **Bounded denominators of the branch of `h ^ (1 / n)`**: for `n ≥ 1`, the branch `y_n` with
leading term `t = q ^ (1 / n)`, where `h = λ (1 - λ) / 16`, has bounded denominators exactly when
`n ∣ 24`. Since `y_n ^ n = h(t ^ n)` is integral, bounded denominators force `y_n` to be
integral. -/
theorem hasBoundedDenominators_modularLambdaMulOneSubCoordinate_iff (n : ℕ) [NeZero n] :
    (HahnSeries.ofPowerSeries ℤ ℚ (modularLambdaMulOneSubCoordinate n)).HasBoundedDenominators ℤ ↔
      n ∣ 24 := by
  rw [HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_pow_eq_map (NeZero.ne n)
    ((modularLambdaMulOneSubCoordinate_pow n).trans (map_expand _ _ _ _).symm),
    forall_coeff_modularLambdaMulOneSubCoordinate_mem_range_iff]

end TauCeti.ModularForm
