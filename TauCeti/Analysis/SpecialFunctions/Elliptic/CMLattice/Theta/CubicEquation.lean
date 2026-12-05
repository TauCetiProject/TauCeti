/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# Cubic and differential equations for the translated Weierstrass coordinates

For a normalised pointed lattice `(Λ, t, a₁)` (`PeriodPair.IsNormalizedPointed`), the translated
coordinates `x(z) = ℘(z + t) - ℘(t)` and `y(z) = (℘'(z + t) - a₁ x(z)) / 2` satisfy the
differential and cubic equations `x'² = x (4 x² + a₁² x + 4)`, `y² + a₁ x y = x³ + x`, and
`y' = 1 + 3 x² - a₁ y` away from `t + Λ`.

## Provenance

Adapted from `New.CMLattice.deriv_translatedX_sq`, `New.CMLattice.weierstrass_equation`, and
`New.CMLattice.deriv_translatedY_eq` in `grh/src/Lib/CM/Sigma/ThetaSections.lean` in `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `CMLattice d` to any `PeriodPair.IsNormalizedPointed`.
-/

public section

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- Off `t + Λ`, `x(z) = ℘(z + t) - ℘(t)` satisfies `x'² = x (4 x² + a₁² x + 4)`. -/
theorem deriv_weierstrassP_add_sub_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    deriv (fun w ↦ ℘[L] (w + t) - ℘[L] t) z ^ 2 =
      (℘[L] (z + t) - ℘[L] t) *
        (4 * (℘[L] (z + t) - ℘[L] t) ^ 2 + a₁ ^ 2 * (℘[L] (z + t) - ℘[L] t) + 4) := by
  have hd : HasDerivAt (fun w ↦ ℘[L] (w + t) - ℘[L] t) (℘'[L] (z + t)) z :=
    ((L.hasDerivAt_weierstrassP hzt).comp_add_const z t).sub_const (℘[L] t)
  rw [hd.deriv, L.derivWeierstrassP_sq (z + t) hzt]
  have hg₃ := L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem
  linear_combination hg₃ - (℘[L] (z + t) - ℘[L] t) * h.g₂_eq -
    (℘[L] (z + t) - ℘[L] t) ^ 2 * h.a₁_sq

/-- Off `t + Λ`, `x(z) = ℘(z + t) - ℘(t)` and `y(z) = (℘'(z + t) - a₁ x(z)) / 2` satisfy
`y² + a₁ x y = x³ + x`. -/
theorem weierstrass_cubic_eq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    ((℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) ^ 2 +
      a₁ * (℘[L] (z + t) - ℘[L] t) *
        ((℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) =
      (℘[L] (z + t) - ℘[L] t) ^ 3 + (℘[L] (z + t) - ℘[L] t) := by
  have hd : HasDerivAt (fun w ↦ ℘[L] (w + t) - ℘[L] t) (℘'[L] (z + t)) z :=
    ((L.hasDerivAt_weierstrassP hzt).comp_add_const z t).sub_const (℘[L] t)
  have hsq := h.deriv_weierstrassP_add_sub_sq hzt
  rw [hd.deriv] at hsq
  linear_combination hsq / 4

/-- Off `t + Λ`, `y(z) = (℘'(z + t) - a₁ x(z)) / 2` satisfies `y' = 1 + 3 x² - a₁ y`. -/
theorem deriv_half_derivWeierstrassP_sub_eq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    deriv (fun w ↦ (℘'[L] (w + t) - a₁ * (℘[L] (w + t) - ℘[L] t)) / 2) z =
      1 + 3 * (℘[L] (z + t) - ℘[L] t) ^ 2 -
        a₁ * ((℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) := by
  have h1 : HasDerivAt (fun w ↦ ℘'[L] (w + t)) (6 * ℘[L] (z + t) ^ 2 - L.g₂ / 2) z :=
    (L.hasDerivAt_derivWeierstrassP hzt).comp_add_const z t
  have h2 : HasDerivAt (fun w ↦ ℘[L] (w + t) - ℘[L] t) (℘'[L] (z + t)) z :=
    ((L.hasDerivAt_weierstrassP hzt).comp_add_const z t).sub_const (℘[L] t)
  rw [((h1.fun_sub (h2.const_mul a₁)).div_const 2).deriv]
  linear_combination -h.g₂_eq / 4 - (℘[L] (z + t) - ℘[L] t) * h.a₁_sq / 2

end PeriodPair.IsNormalizedPointed
