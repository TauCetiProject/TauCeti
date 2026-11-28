/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import Mathlib.Tactic.LinearCombination

/-!
# Translation of Weierstrass coordinates at a half-period

The addition formula at a half-period exchanges the two values of `℘ - ℘(t)` by scaled
reciprocation. The multiplier is `℘''(t) / 2`, so this is ordinary reciprocation for a
normalised pointed lattice. Recentring the differential equation at `℘(t)` also gives the
model `y² + a₁xy = x³ + x` and the derivatives of its coordinates near `(0, 0)`.

The translation and differential identities are the algebraic part of the identities
`translatedX_mul_translatedX_add_t`, `deriv_translatedX_sq`, `weierstrass_equation` and
`deriv_translatedY_eq` in `grh/src/Lib/CM/Sigma/ThetaSections.lean` of lsernau/grh-lean
(revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

namespace PeriodPair

variable (L : PeriodPair) {t z a₁ : ℂ}

/-- Recentring the Weierstrass cubic at a root `℘(t)` removes the constant term. -/
theorem derivWeierstrassP_sq_eq_sub_mul (ht : t ∉ L.lattice) (h₂t : 2 * t ∈ L.lattice)
    (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = (℘[L] z - ℘[L] t) *
      (4 * (℘[L] z - ℘[L] t) ^ 2 + 12 * ℘[L] t * (℘[L] z - ℘[L] t) +
        (12 * ℘[L] t ^ 2 - L.g₂)) := by
  linear_combination L.derivWeierstrassP_sq z hz + L.weierstrassP_cubic_eq_zero ht h₂t

/-- At a half-period `t`, translation by `t` exchanges the two values of `℘ - ℘(t)` by
reciprocation scaled by `℘''(t) / 2`. Both arguments `z` and `z + t` must be off the lattice. -/
theorem weierstrassP_sub_mul_weierstrassP_add_sub (ht : t ∉ L.lattice)
    (h₂t : 2 * t ∈ L.lattice) (hz : z ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    (℘[L] z - ℘[L] t) * (℘[L] (z + t) - ℘[L] t) = deriv ℘'[L] t / 2 := by
  have hsub : z - t ∉ L.lattice := fun h ↦ hzt <| by
    simpa only [two_mul, ← add_assoc, sub_add_cancel] using add_mem h h₂t
  have hne := L.weierstrassP_ne_of_sub_notMem hz ht h₂t hsub
  rw [L.weierstrassP_add hz ht hne]
  simp only [(L.derivWeierstrassP_eq_zero_iff t).mpr h₂t, sub_zero, div_pow,
    L.derivWeierstrassP_sq_eq_sub_mul ht h₂t hz, L.deriv_derivWeierstrassP ht]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- For `x(z) = ℘(z+t) - ℘(t)` and `y(z) = (℘'(z+t) - a₁x(z))/2`, the derivative of `y`
is `1 + 3x² - a₁y` away from the translated lattice. The two normalization equations
suffice, even when `t` is not a half-period. -/
theorem hasDerivAt_weierstrassY (hg₂ : L.g₂ = 12 * ℘[L] t ^ 2 - 4)
    (ha₁ : a₁ ^ 2 = 12 * ℘[L] t) (hz : z + t ∉ L.lattice) :
    let x : ℂ → ℂ := fun w ↦ ℘[L] (w + t) - ℘[L] t
    let y : ℂ → ℂ := fun w ↦ (℘'[L] (w + t) - a₁ * x w) / 2
    HasDerivAt y (1 + 3 * x z ^ 2 - a₁ * y z) z := by
  dsimp only
  have hx := ((L.hasDerivAt_weierstrassP hz).comp_add_const z t).sub_const (℘[L] t)
  have hy := (((L.hasDerivAt_derivWeierstrassP hz).comp_add_const z t).sub
    (hx.const_mul a₁)).div_const 2
  convert hy using 1
  rw [hg₂, sub_eq_iff_eq_add]
  linear_combination (℘[L] (z + t) - ℘[L] t) * ha₁ / 2

variable {L}

namespace IsNormalizedPointed

/-- The second derivative at the marked point is `2`; in particular the half-period
translation of the centred `℘`-coordinate is ordinary reciprocation. -/
theorem deriv_derivWeierstrassP_eq_two (h : L.IsNormalizedPointed t a₁) :
    deriv ℘'[L] t = 2 := by
  rw [L.deriv_derivWeierstrassP h.notMem, h.g₂_eq]
  ring

/-- The squared derivative of the centred `℘`-coordinate on a normalised pointed lattice. -/
theorem derivWeierstrassP_sq_eq (h : L.IsNormalizedPointed t a₁) (hz : z ∉ L.lattice) :
    let x := ℘[L] z - ℘[L] t
    ℘'[L] z ^ 2 = x * (4 * x ^ 2 + a₁ ^ 2 * x + 4) := by
  dsimp only
  rw [L.derivWeierstrassP_sq_eq_sub_mul h.notMem h.two_mul_mem hz, h.a₁_sq, h.g₂_eq]
  ring

/-- The coordinates at the marked half-period satisfy `y² + a₁xy = x³ + x`. -/
theorem weierstrass_equation (h : L.IsNormalizedPointed t a₁) (hz : z + t ∉ L.lattice) :
    let x := ℘[L] (z + t) - ℘[L] t
    let y := (℘'[L] (z + t) - a₁ * x) / 2
    y ^ 2 + a₁ * x * y = x ^ 3 + x := by
  dsimp only
  linear_combination h.derivWeierstrassP_sq_eq hz / 4

/-- The centred `y`-coordinate has derivative `1` at the marked affine point. -/
theorem hasDerivAt_weierstrassY_zero (h : L.IsNormalizedPointed t a₁) :
    HasDerivAt (fun z ↦ (℘'[L] (z + t) - a₁ * (℘[L] (z + t) - ℘[L] t)) / 2) 1 0 := by
  simpa [(L.derivWeierstrassP_eq_zero_iff t).mpr h.two_mul_mem] using
    L.hasDerivAt_weierstrassY (z := 0) h.g₂_eq h.a₁_sq (by simpa using h.notMem)

end IsNormalizedPointed

end PeriodPair
