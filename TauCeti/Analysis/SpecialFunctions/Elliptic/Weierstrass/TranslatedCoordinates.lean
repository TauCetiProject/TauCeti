/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Translated Weierstrass coordinates

For a lattice `Λ` (`PeriodPair`) and complex parameters `t` and `a₁`, this file defines the
translated Weierstrass coordinates

  `x(z) = ℘(z + t) - ℘(t)` (`PeriodPair.translatedX`),
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` (`PeriodPair.translatedY`),

and proves the differential relation `x'(z) = 2 y(z) + a₁ x(z)` off `z + t ∈ Λ`.

## Main definitions

* `PeriodPair.translatedX`: `x(z) = ℘(z + t) - ℘(t)`.
* `PeriodPair.translatedY`: `y(z) = (℘'(z + t) - a₁ x(z)) / 2`.

## Main results

* `PeriodPair.analyticAt_translatedX`: `x` is analytic at every `z` with `z + t ∉ Λ`.
* `PeriodPair.hasDerivAt_translatedX`, `PeriodPair.deriv_translatedX`: `x'(z) = 2 y(z) + a₁ x(z)`
  for `z + t ∉ Λ`.
-/

public section

namespace PeriodPair

/-- The translated `x`-coordinate `x(z) = ℘(z + t) - ℘(t)` of a pointed lattice. -/
noncomputable def translatedX (L : PeriodPair) (t z : ℂ) : ℂ :=
  ℘[L] (z + t) - ℘[L] t

/-- Entry formula for `PeriodPair.translatedX`. -/
@[simp]
theorem translatedX_apply (L : PeriodPair) (t z : ℂ) :
    L.translatedX t z = ℘[L] (z + t) - ℘[L] t := by
  rfl

/-- The translated `y`-coordinate `y(z) = (℘'(z + t) - a₁ x(z)) / 2` of a pointed lattice. -/
noncomputable def translatedY (L : PeriodPair) (t a₁ z : ℂ) : ℂ :=
  (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2

/-- Entry formula for `PeriodPair.translatedY`. -/
@[simp]
theorem translatedY_apply (L : PeriodPair) (t a₁ z : ℂ) :
    L.translatedY t a₁ z = (℘'[L] (z + t) - a₁ * L.translatedX t z) / 2 := by
  rfl

/-- For `z + t ∉ Λ`, `x = L.translatedX t` is analytic at `z`. -/
theorem analyticAt_translatedX (L : PeriodPair) {t z : ℂ} (hzt : z + t ∉ L.lattice) :
    AnalyticAt ℂ (L.translatedX t) z :=
  ((L.analyticOnNhd_weierstrassP _ hzt).comp (f := fun w ↦ w + t) (by fun_prop)).sub
    analyticAt_const

/-- For `z + t ∉ Λ`, `x = L.translatedX t` has derivative `2 y + a₁ x` at `z`. -/
theorem hasDerivAt_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedX t) (2 * L.translatedY t a₁ z + a₁ * L.translatedX t z) z := by
  have hderiv : HasDerivAt (L.translatedX t) (℘'[L] (z + t)) z :=
    L.hasDerivAt_weierstrassP_add_sub hzt
  convert hderiv using 1
  simp only [translatedY_apply]
  ring

/-- For `z + t ∉ Λ`, `x = L.translatedX t` satisfies `x' = 2 y + a₁ x`. -/
theorem deriv_translatedX (L : PeriodPair) {t z : ℂ} (a₁ : ℂ) (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedX t) z = 2 * L.translatedY t a₁ z + a₁ * L.translatedX t z :=
  (L.hasDerivAt_translatedX a₁ hzt).deriv

end PeriodPair
