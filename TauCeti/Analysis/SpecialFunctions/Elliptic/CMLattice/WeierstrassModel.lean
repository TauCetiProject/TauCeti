/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.RingTheory.PowerSeries.Cubic.Parametrization
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The Weierstrass model `y² + a₁xy = x³ + x` of a normalised pointed lattice

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`): `t` is a
point of order two of `Λ`, `g₂(Λ) = 12 ℘(t)² - 4` and `a₁² = 12 ℘(t)`. Write `e = ℘(t)`. As
`℘'(t) = 0`, the value `e` is a root of `4 X³ - g₂ X - g₃`, so `g₃ = 4 e³ - g₂ e`, and the change of
variables

  `X = x + e`, `Y = y + a₁ x / 2`

carries the Weierstrass curve `Y² = X³ - (g₂ / 4) X - g₃ / 4` of `Λ` (`PeriodPair.weierstrassCurve`)
to the curve `W_C : y² + a₁xy = x³ + x` (`WeierstrassCurve.orderTwoForm a₁`). The point
`P_C = (0, 0)` of `W_C` corresponds to the point `(e, 0)` of order two, the image of `t`. So `W_C`
is the complex elliptic curve `ℂ / Λ` with origin `0` and with the marked point `t` placed at
`(0, 0)`, and its discriminant `a₁⁴ - 64` is the discriminant `g₂³ - 27 g₃²` of `Λ`.

## Main definitions

* `PeriodPair.IsNormalizedPointed.pointAddEquiv`: the isomorphism `W_C(ℂ) ≃+ E_Λ(ℂ)`,
  `(x, y) ↦ (x + e, y + a₁ x / 2)`.
* `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv`: the uniformization
  `φ_C : ℂ / Λ ≃+ W_C(ℂ)`, the complex uniformization `PeriodPair.weierstrassPointEquiv` of `Λ`
  followed by the inverse of `pointAddEquiv`.

## Main results

* `PeriodPair.IsNormalizedPointed.twelve_mul_g₂`: `12 g₂ = a₁⁴ - 48`, and
  `PeriodPair.IsNormalizedPointed.two_hundred_sixteen_mul_g₃`: `216 g₃ = 72 a₁² - a₁⁶`.
* `PeriodPair.IsNormalizedPointed.weierstrassCurve_Δ`: `g₂³ - 27 g₃² = a₁⁴ - 64`.
* `PeriodPair.IsNormalizedPointed.variableChange_weierstrassCurve`: the change of variables
  `(u, r, s, t) = (1, e, a₁ / 2, 0)` carries the Weierstrass curve of `Λ` to `W_C`.
* `PeriodPair.IsNormalizedPointed.isElliptic_orderTwoForm`: `W_C` is an elliptic curve, and
  `PeriodPair.IsNormalizedPointed.orderTwoForm_j_eq`: its `j`-invariant is that of `Λ`, which is
  `1728 g₂³ / (g₂³ - 27 g₃²)` (`PeriodPair.weierstrassCurve_j`).
* `PeriodPair.IsNormalizedPointed.pointAddEquiv_some` and
  `PeriodPair.IsNormalizedPointed.pointAddEquiv_symm_some`: the coordinate formulas of
  `pointAddEquiv` and of its inverse.
* `PeriodPair.IsNormalizedPointed.pointAddEquiv_orderTwoFormPoint`: `P_C` is sent to the point
  `(e, 0)` of `t`.
* `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_self`: `φ_C(t) = P_C`, and
  `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_of_notMem`: for `z ∉ Λ`,
  `φ_C(z) = (℘(z) - e, ℘'(z) / 2 - a₁ (℘(z) - e) / 2)`.
* `PeriodPair.translatedX`, `PeriodPair.translatedY`: the translated coordinates
  `x(z) = ℘(z + t) - ℘(t)` and `y(z) = (℘'(z + t) - a₁ x(z)) / 2`.
* `PeriodPair.IsNormalizedPointed.derivWeierstrassP_sq_eq`,
  `PeriodPair.IsNormalizedPointed.equation_orderTwoForm`: for any `w ∉ Λ`,
  `℘'(w)² = (℘(w) - ℘(t)) (4 (℘(w) - ℘(t))² + a₁² (℘(w) - ℘(t)) + 4)` and
  `(℘(w) - ℘(t), (℘'(w) - a₁ (℘(w) - ℘(t))) / 2)` lies on `orderTwoForm a₁`.
* `PeriodPair.hasDerivAt_translatedX`, `PeriodPair.deriv_translatedX`,
  `PeriodPair.IsNormalizedPointed.deriv_translatedX_sq`,
  `PeriodPair.IsNormalizedPointed.hasDerivAt_translatedY`,
  `PeriodPair.IsNormalizedPointed.deriv_translatedY`, and
  `PeriodPair.IsNormalizedPointed.deriv_translatedY_zero`: `x' = 2 y + a₁ x`,
  `x'² = x (4 x² + a₁² x + 4)`, `y' = 1 + 3 x² - a₁ y` for `z + t ∉ Λ`, and `y'(0) = 1`.
* `PeriodPair.IsNormalizedPointed.X_sq_dvd_taylorSeries_translatedY_sub_X` and
  `PeriodPair.IsNormalizedPointed.X_pow_three_dvd_taylorSeries_translatedX_sub_X_sq`: the Taylor
  series at `0` satisfy `y = z + O(z²)` and `x = z² + O(z³)`.
* `PeriodPair.derivative_taylorSeries_translatedX`,
  `PeriodPair.IsNormalizedPointed.derivative_taylorSeries_translatedY`, and
  `PeriodPair.IsNormalizedPointed.equation_orderTwoForm_taylorSeries`: the Taylor series at `0`
  satisfy the formal differential equations `x' = 2 y + a₁ x` (for any `t ∉ Λ`) and
  `y' = 1 + 3 x² - a₁ y`, and the curve equation `y² + a₁ x y = x³ + x`; so they form the
  normalized formal parametrization of the curve at `(0, 0)`
  (`PeriodPair.IsNormalizedPointed.isNormalizedCubicParametrization_taylorSeries`).
* `PeriodPair.IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring` and
  `PeriodPair.IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY`: `x` is a
  series in `y` over a subring containing `ι a₁`, and so is the derivative of every such series.
* `PeriodPair.IsNormalizedPointed.nonsingular_orderTwoForm` and
  `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_add`: for `z + t ∉ Λ`,
  `(x(z), y(z))` is nonsingular on `orderTwoForm a₁` and `φ_C(z + t) = (x(z), y(z))`.

* `PeriodPair.IsNormalizedPointed.xCoord_weierstrassPointEquiv_mk` and
  `PeriodPair.IsNormalizedPointed.yCoord_weierstrassPointEquiv_mk`: for `z + t ∉ Λ`, the
  coordinates of `φ_C(z)` are `x(z)⁻¹` and `-(y(z) + a₁ x(z)) / x(z)²`.
* `PeriodPair.IsNormalizedPointed.neg_xCoord_div_yCoord_weierstrassPointEquiv_mk`: for
  `z + t ∉ Λ`, the parameter `-X / Y` of `φ_C(z)` is `x(z) / (y(z) + a₁ x(z))`.
* `PeriodPair.IsNormalizedPointed.yCoord_weierstrassPointEquiv_mk_add_orderTwoFormPoint`:
  for `z + t ∉ Λ`, the `Y`-coordinate of `φ_C(z) + P_C` is `y(z)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and Table 3.1 (the
  change of variables and its effect on the invariants), VI.3, Proposition 3.6 (the complex
  uniformization `ℂ / Λ ≃ E_Λ(ℂ)`).
* Coordinate differential and curve equations adapted from `New.CMLattice.deriv_translatedX_sq`,
  `New.CMLattice.weierstrass_equation`, and `New.CMLattice.deriv_translatedY_eq` in
  `grh/src/Lib/CM/Sigma/ThetaSections.lean` in `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC), generalized from `CMLattice d` to any `PeriodPair.IsNormalizedPointed`.
* Taylor expansions at `0` adapted from `New.CMLattice.isSeriesGenerator_translatedY` in
  `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` and from
  `New.CMLattice.X_sq_dvd_taylorVia_translatedX` and `New.CMLattice.coeff_two_taylorVia_translatedX`
  in `grh/src/Lib/CM/Integrality/LogTheta.lean` in `grh-lean` (same commit and license),
  generalized from the `p`-adic Taylor series of `CMLattice d` to the complex Taylor series of any
  `PeriodPair.IsNormalizedPointed`.
* The formal differential equations and curve equation of the Taylor series adapted from
  `New.CMLattice.derivative_taylorVia_translatedX`,
  `New.CMLattice.derivative_taylorVia_translatedY`, and `New.CMLattice.taylorVia_curve_eq` in
  `grh/src/Lib/CM/Sigma/ThetaSections.lean` in `grh-lean` (same commit and license), generalized in
  the same way.
* The membership of `x` and of derivatives in the series in `y` follows
  `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing` and
  `New.CMLattice.derivative_mem_integralSeriesRing` in
  `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` in `grh-lean` (same commit and license),
  generalized from the `p`-adic integers to any subring containing `ι a₁`.
-/

public section

open WeierstrassCurve
open Filter Topology TauCeti

namespace PeriodPair

variable {L : PeriodPair} {t a₁ : ℂ}

namespace IsNormalizedPointed

/-! ### The lattice invariants -/

/-- For a normalised pointed lattice, `12 g₂ = a₁⁴ - 48`. -/
theorem twelve_mul_g₂ (h : L.IsNormalizedPointed t a₁) : 12 * L.g₂ = a₁ ^ 4 - 48 := by
  linear_combination 12 * h.g₂_eq - (a₁ ^ 2 + 12 * ℘[L] t) * h.a₁_sq

/-- For a normalised pointed lattice, `216 g₃ = 72 a₁² - a₁⁶`: the cubic
`4 ℘(t)³ - g₂ ℘(t) - g₃ = 0` at the point of order two `t`, with `g₂` and `℘(t)` written
through `a₁`. -/
theorem two_hundred_sixteen_mul_g₃ (h : L.IsNormalizedPointed t a₁) :
    216 * L.g₃ = 72 * a₁ ^ 2 - a₁ ^ 6 := by
  linear_combination -216 * L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem -
    216 * ℘[L] t * h.g₂_eq + (a₁ ^ 4 + 12 * ℘[L] t * a₁ ^ 2 + 144 * ℘[L] t ^ 2 - 72) * h.a₁_sq

/-- **The discriminant of a normalised pointed lattice** is `g₂³ - 27 g₃² = a₁⁴ - 64`. -/
theorem weierstrassCurve_Δ (h : L.IsNormalizedPointed t a₁) :
    L.weierstrassCurve.Δ = a₁ ^ 4 - 64 := by
  rw [L.weierstrassCurve_Δ]
  linear_combination
    ((12 * L.g₂) ^ 2 + 12 * L.g₂ * (a₁ ^ 4 - 48) + (a₁ ^ 4 - 48) ^ 2) / 1728 * h.twelve_mul_g₂ -
      (216 * L.g₃ + 72 * a₁ ^ 2 - a₁ ^ 6) / 1728 * h.two_hundred_sixteen_mul_g₃

/-! ### The change of variables -/

/-- **The Weierstrass model of a normalised pointed lattice.** The change of variables
`X = x + ℘(t)`, `Y = y + a₁ x / 2`, that is `(u, r, s, t) = (1, ℘(t), a₁ / 2, 0)`, carries the
Weierstrass curve `Y² = X³ - (g₂ / 4) X - g₃ / 4` of `Λ` to `y² + a₁xy = x³ + x`. -/
theorem variableChange_weierstrassCurve (h : L.IsNormalizedPointed t a₁) :
    (⟨1, ℘[L] t, a₁ / 2, 0⟩ : VariableChange ℂ) • L.weierstrassCurve = orderTwoForm a₁ := by
  ext
  · simp [variableChange_a₁, mul_div_cancel₀ a₁ two_ne_zero]
  · simp only [variableChange_a₂, weierstrassCurve_a₁, weierstrassCurve_a₂, inv_one,
      Units.val_one, one_pow, one_mul, orderTwoForm_a₂]
    linear_combination -h.a₁_sq / 4
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
      weierstrassCurve_a₄, inv_one, Units.val_one, one_pow, one_mul, orderTwoForm_a₄]
    linear_combination -h.g₂_eq / 4
  · simp only [variableChange_a₆, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
      weierstrassCurve_a₄, weierstrassCurve_a₆, inv_one, Units.val_one, one_pow, one_mul,
      orderTwoForm_a₆]
    linear_combination L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem / 4

/-- The Weierstrass model `y² + a₁xy = x³ + x` of a normalised pointed lattice is an elliptic
curve. -/
theorem isElliptic_orderTwoForm (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm a₁).IsElliptic := by
  rw [← h.variableChange_weierstrassCurve]
  infer_instance

/-- The `j`-invariant of the Weierstrass model `y² + a₁xy = x³ + x` of a normalised pointed
lattice is the `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` of the lattice. -/
theorem orderTwoForm_j_eq (h : L.IsNormalizedPointed t a₁) [(orderTwoForm a₁).IsElliptic] :
    (orderTwoForm a₁).j = L.weierstrassCurve.j := by
  have hg₂ : 1728 * L.g₂ ^ 3 = (a₁ ^ 4 - 48) ^ 3 := by
    rw [← h.twelve_mul_g₂]
    ring
  rw [orderTwoForm_j, weierstrassCurve_j, ← L.weierstrassCurve_Δ, h.weierstrassCurve_Δ, hg₂]

/-! ### Points -/

/-- The isomorphism `W_C(ℂ) ≃+ E_Λ(ℂ)` from the points of the Weierstrass model
`y² + a₁xy = x³ + x` of a normalised pointed lattice to the points of the Weierstrass curve of the
lattice, given by the change of variables `(x, y) ↦ (x + ℘(t), y + a₁ x / 2)`
(`PeriodPair.IsNormalizedPointed.pointAddEquiv_some`). -/
noncomputable def pointAddEquiv (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm a₁).toAffine.Point ≃+ L.weierstrassCurve.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    h.variableChange_weierstrassCurve.symm).trans
    (Affine.Point.addEquivVariableChange L.weierstrassCurve _)

/-- On affine points, `PeriodPair.IsNormalizedPointed.pointAddEquiv` is
`(x, y) ↦ (x + ℘(t), y + a₁ x / 2)`. -/
theorem pointAddEquiv_some (h : L.IsNormalizedPointed t a₁) {x y x' y' : ℂ}
    (hxy : (orderTwoForm a₁).toAffine.Nonsingular x y)
    (hxy' : L.weierstrassCurve.toAffine.Nonsingular x' y') (hx : x' = x + ℘[L] t)
    (hy : y' = y + a₁ / 2 * x) :
    h.pointAddEquiv (.some x y hxy) = .some x' y' hxy' := by
  simp [pointAddEquiv, Affine.Point.cast_some h.variableChange_weierstrassCurve.symm, hx, hy]

/-- On affine points, the inverse of `PeriodPair.IsNormalizedPointed.pointAddEquiv` is
`(X, Y) ↦ (X - ℘(t), Y - a₁ (X - ℘(t)) / 2)`. -/
theorem pointAddEquiv_symm_some (h : L.IsNormalizedPointed t a₁) {x y x' y' : ℂ}
    (hxy : L.weierstrassCurve.toAffine.Nonsingular x y)
    (hxy' : (orderTwoForm a₁).toAffine.Nonsingular x' y') (hx : x' = x - ℘[L] t)
    (hy : y' = y - a₁ / 2 * x') :
    h.pointAddEquiv.symm (.some x y hxy) = .some x' y' hxy' := by
  rw [AddEquiv.symm_apply_eq]
  refine (h.pointAddEquiv_some _ _ ?_ ?_).symm
  · rw [hx]
    ring
  · rw [hy]
    ring

/-- The isomorphism `W_C(ℂ) ≃+ E_Λ(ℂ)` sends the point `P_C = (0, 0)` of `y² + a₁xy = x³ + x` to
the point `(℘(t), 0)` of `t`. -/
@[simp]
theorem pointAddEquiv_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁) :
    h.pointAddEquiv (orderTwoFormPoint a₁) = L.weierstrassPoint t := by
  rw [L.weierstrassPoint_of_notMem h.notMem, orderTwoFormPoint_def]
  refine h.pointAddEquiv_some _ _ (zero_add _).symm ?_
  rw [(L.derivWeierstrassP_eq_zero_iff t).mpr h.two_mul_mem]
  ring

/-- The uniformization `φ_C : ℂ / Λ ≃+ W_C(ℂ)` of the Weierstrass model `y² + a₁xy = x³ + x` of a
normalised pointed lattice: the complex uniformization `ℂ / Λ ≃+ E_Λ(ℂ)` of the lattice followed by
the change of variables `(X, Y) ↦ (X - ℘(t), Y - a₁ (X - ℘(t)) / 2)`. It sends `t` to the point
`(0, 0)` (`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_self`). -/
noncomputable def weierstrassPointEquiv (h : L.IsNormalizedPointed t a₁) :
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ (orderTwoForm a₁).toAffine.Point :=
  L.weierstrassPointEquiv.trans h.pointAddEquiv.symm

/-- The uniformization `φ_C` is the complex uniformization of the lattice followed by the inverse
of `PeriodPair.IsNormalizedPointed.pointAddEquiv`. -/
theorem weierstrassPointEquiv_apply (h : L.IsNormalizedPointed t a₁)
    (z : ℂ ⧸ L.lattice.toAddSubgroup) :
    h.weierstrassPointEquiv z = h.pointAddEquiv.symm (L.weierstrassPointEquiv z) :=
  (rfl)

/-- `φ_C(t) = P_C`: the uniformization of the Weierstrass model sends the class of `t` to the point
`(0, 0)` of `y² + a₁xy = x³ + x`. -/
@[simp]
theorem weierstrassPointEquiv_mk_self (h : L.IsNormalizedPointed t a₁) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk t) = orderTwoFormPoint a₁ := by
  rw [weierstrassPointEquiv_apply, weierstrassPointEquiv_mk, AddEquiv.symm_apply_eq,
    pointAddEquiv_orderTwoFormPoint]

/-- For `z ∉ Λ`, the uniformization of the Weierstrass model sends the class of `z` to the point
`(℘(z) - ℘(t), ℘'(z) / 2 - a₁ (℘(z) - ℘(t)) / 2)` of `y² + a₁xy = x³ + x`. -/
theorem weierstrassPointEquiv_mk_of_notMem (h : L.IsNormalizedPointed t a₁) {z x y : ℂ}
    (hz : z ∉ L.lattice) (hxy : (orderTwoForm a₁).toAffine.Nonsingular x y)
    (hx : x = ℘[L] z - ℘[L] t) (hy : y = ℘'[L] z / 2 - a₁ / 2 * (℘[L] z - ℘[L] t)) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk z) = .some x y hxy := by
  rw [weierstrassPointEquiv_apply, weierstrassPointEquiv_mk, L.weierstrassPoint_of_notMem hz]
  exact h.pointAddEquiv_symm_some _ _ hx (by rw [hy, hx])

/-- The inverse of the uniformization of the Weierstrass model sends the point `(0, 0)` of
`y² + a₁xy = x³ + x` to the class of `t`. -/
@[simp]
theorem weierstrassPointEquiv_symm_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁) :
    h.weierstrassPointEquiv.symm (orderTwoFormPoint a₁) = QuotientAddGroup.mk t := by
  rw [AddEquiv.symm_apply_eq, weierstrassPointEquiv_mk_self]

/-! ### Coordinates -/

/-- For any `w ∉ Λ`, `℘'(w)² = (℘(w) - ℘(t)) (4 (℘(w) - ℘(t))² + a₁² (℘(w) - ℘(t)) + 4)`. -/
theorem derivWeierstrassP_sq_eq (h : L.IsNormalizedPointed t a₁) {w : ℂ} (hw : w ∉ L.lattice) :
    ℘'[L] w ^ 2 =
      (℘[L] w - ℘[L] t) *
        (4 * (℘[L] w - ℘[L] t) ^ 2 + a₁ ^ 2 * (℘[L] w - ℘[L] t) + 4) := by
  rw [L.derivWeierstrassP_sq_eq_sub_mul h.notMem h.two_mul_mem hw, h.g₂_eq, h.a₁_sq]
  ring

/-- For any `w ∉ Λ`, `(℘(w) - ℘(t), (℘'(w) - a₁ (℘(w) - ℘(t))) / 2)` satisfies the curve equation
`y² + a₁ x y = x³ + x` of `orderTwoForm a₁`. -/
theorem equation_orderTwoForm (h : L.IsNormalizedPointed t a₁) {w : ℂ} (hw : w ∉ L.lattice) :
    (orderTwoForm a₁).toAffine.Equation (℘[L] w - ℘[L] t)
      ((℘'[L] w - a₁ * (℘[L] w - ℘[L] t)) / 2) := by
  rw [orderTwoForm_equation_iff]
  linear_combination (h.derivWeierstrassP_sq_eq hw) / 4

/-- For `z + t ∉ Λ`, `x = L.translatedX t` satisfies `x'² = x (4 x² + a₁² x + 4)`. -/
theorem deriv_translatedX_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedX t) z ^ 2 =
      L.translatedX t z * (4 * L.translatedX t z ^ 2 + a₁ ^ 2 * L.translatedX t z + 4) := by
  rw [L.deriv_translatedX a₁ hzt]
  simp only [translatedY_apply, translatedX_apply]
  linear_combination h.derivWeierstrassP_sq_eq hzt

/-- For `z + t ∉ Λ`, `y = L.translatedY t a₁` has derivative `1 + 3 x² - a₁ y` at `z`. -/
theorem hasDerivAt_translatedY (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedY t a₁)
      (1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z) z :=
  L.hasDerivAt_translatedY h.g₂_eq h.a₁_sq hzt

/-- For `z + t ∉ Λ`, `y = L.translatedY t a₁` satisfies `y' = 1 + 3 x² - a₁ y`. -/
theorem deriv_translatedY (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedY t a₁) z =
      1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z :=
  (h.hasDerivAt_translatedY hzt).deriv

/-- For a normalised pointed lattice, `deriv (L.translatedY t a₁) 0 = 1`. -/
theorem deriv_translatedY_zero (h : L.IsNormalizedPointed t a₁) :
    deriv (L.translatedY t a₁) 0 = 1 :=
  (L.hasDerivAt_translatedY_zero h.notMem h.two_mul_mem h.g₂_eq).deriv

/-- `y = z + O(z²)`: the Taylor series of `y = L.translatedY t a₁` at `0` is `X` modulo `X²`. -/
theorem X_sq_dvd_taylorSeries_translatedY_sub_X (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.X ^ 2 ∣ taylorSeries (L.translatedY t a₁) 0 - PowerSeries.X := by
  have hy := L.analyticAt_translatedY a₁ (z := 0) (by simpa using h.notMem)
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  interval_cases m
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries,
      L.translatedY_zero a₁ h.two_mul_mem]
    simp
  · rw [map_sub, hy.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_one,
      h.deriv_translatedY_zero, PowerSeries.coeff_X]
    simp

/-- `x = z² + O(z³)`: the Taylor series of `x = L.translatedX t` at `0` is `X²` modulo `X³`. -/
theorem X_pow_three_dvd_taylorSeries_translatedX_sub_X_sq (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.X ^ 3 ∣ taylorSeries (L.translatedX t) 0 - PowerSeries.X ^ 2 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  -- the coefficient of `z²` is `x''(0) / 2`; near `0`, `x' = 2 y + a₁ x`, so
  -- `x''(0) = 2 y'(0) + a₁ x'(0) = 2` with `y'(0) = 1` and `x'(0) = 0`
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), z + t ∉ L.lattice :=
    (L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0
  have hderiv : deriv (L.translatedX t) =ᶠ[𝓝 0]
      fun z ↦ 2 * L.translatedY t a₁ z + a₁ * L.translatedX t z :=
    hnhds.mono fun z hz ↦ L.deriv_translatedX a₁ hz
  have hsecond : deriv (deriv (L.translatedX t)) 0 = 2 := by
    rw [hderiv.deriv_eq, (((h.hasDerivAt_translatedY h0).const_mul 2).fun_add
      ((L.hasDerivAt_translatedX a₁ h0).const_mul a₁)).deriv, L.translatedX_zero,
      L.translatedY_zero a₁ h.two_mul_mem]
    ring
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  interval_cases m
  · simp
  · rw [map_sub, hx.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_one,
      L.deriv_translatedX_zero h.notMem h.two_mul_mem, PowerSeries.coeff_X_pow]
    simp
  · rw [map_sub, hx.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_succ,
      iteratedDeriv_one, hsecond, PowerSeries.coeff_X_pow]
    norm_num

/-- The Taylor series at `0` of `x = L.translatedX t` and `y = L.translatedY t a₁` satisfy the
formal differential equation `y' = 1 + 3 x² - a₁ y`. -/
theorem derivative_taylorSeries_translatedY (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.derivative (taylorSeries (L.translatedY t a₁) 0) =
      1 + 3 * taylorSeries (L.translatedX t) 0 ^ 2 -
        PowerSeries.C a₁ * taylorSeries (L.translatedY t a₁) 0 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : deriv (L.translatedY t a₁) =ᶠ[𝓝 0] (fun _ ↦ (1 : ℂ)) +
      (fun _ ↦ (3 : ℂ)) * L.translatedX t ^ 2 - (fun _ ↦ a₁) * L.translatedY t a₁ := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    exact h.deriv_translatedY hz
  rw [derivative_taylorSeries hy, taylorSeries_congr hev,
    taylorSeries_sub (analyticAt_const.add (analyticAt_const.mul (hx.pow 2)))
      (analyticAt_const.mul hy),
    taylorSeries_add analyticAt_const (analyticAt_const.mul (hx.pow 2)),
    taylorSeries_mul analyticAt_const (hx.pow 2), taylorSeries_mul analyticAt_const hy,
    taylorSeries_pow hx, taylorSeries_const, taylorSeries_const, taylorSeries_const, map_one,
    map_ofNat]

/-- For `z + t ∉ Λ`, the translated point `(x(z), y(z))` is nonsingular on `orderTwoForm a₁`. -/
theorem nonsingular_orderTwoForm (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    (orderTwoForm a₁).toAffine.Nonsingular (L.translatedX t z) (L.translatedY t a₁ z) := by
  have := h.isElliptic_orderTwoForm
  simpa only [translatedX_apply, translatedY_apply] using
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (h.equation_orderTwoForm hzt)

/-- The Taylor series at `0` of `x = L.translatedX t` and `y = L.translatedY t a₁` satisfy the
curve equation `y² + a₁ x y = x³ + x` of `orderTwoForm a₁`, over `ℂ⟦X⟧`. -/
theorem equation_orderTwoForm_taylorSeries (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm (PowerSeries.C a₁)).toAffine.Equation (taylorSeries (L.translatedX t) 0)
      (taylorSeries (L.translatedY t a₁) 0) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : L.translatedY t a₁ ^ 2 + (fun _ ↦ a₁) * L.translatedX t * L.translatedY t a₁ =ᶠ[𝓝 0]
      L.translatedX t ^ 3 + L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    exact (orderTwoForm_equation_iff _ _ _).1 (h.nonsingular_orderTwoForm hz).1
  have hseries := taylorSeries_congr hev
  rw [taylorSeries_add (hy.pow 2) ((analyticAt_const.mul hx).mul hy), taylorSeries_pow hy,
    taylorSeries_mul (analyticAt_const.mul hx) hy, taylorSeries_mul analyticAt_const hx,
    taylorSeries_const] at hseries
  rw [taylorSeries_add (hx.pow 3) hx, taylorSeries_pow hx] at hseries
  exact (orderTwoForm_equation_iff _ _ _).2 hseries

/-- The Taylor series at `0` of `x = L.translatedX t` and `y = L.translatedY t a₁` form the
normalized formal parametrization of `y² + a₁ x y = x³ + x` at `(0, 0)`: both vanish at `0`, they
satisfy the curve equation, and `y' = 1 + 3 x² - a₁ y`. -/
theorem isNormalizedCubicParametrization_taylorSeries (h : L.IsNormalizedPointed t a₁) :
    IsNormalizedCubicParametrization a₁ (taylorSeries (L.translatedX t) 0)
      (taylorSeries (L.translatedY t a₁) 0) where
  constantCoeff_x := by rw [constantCoeff_taylorSeries, L.translatedX_zero]
  constantCoeff_y := by rw [constantCoeff_taylorSeries, L.translatedY_zero a₁ h.two_mul_mem]
  equation := (orderTwoForm_equation_iff _ _ _).1 h.equation_orderTwoForm_taylorSeries
  derivative_y := h.derivative_taylorSeries_translatedY

/-- Finitely many multivariate series `b i` without constant term, substituted into the Taylor
series at `0` of `L.translatedY t a₁` read through `ι`, can be substituted into multivariate power
series. -/
theorem hasSubst_subst_translatedY (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R]
    (ι : ℂ →+* R) {σ τ : Type*} [Finite σ] {b : σ → MvPowerSeries τ R}
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    MvPowerSeries.HasSubst fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (b i) :=
  MvPowerSeries.hasSubst_powerSeries_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero'
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y)
    fun i ↦ PowerSeries.HasSubst.of_constantCoeff_zero (hb i)

/-- **The coordinate `x` is a series in `y` over a subring containing `ι a₁`.** For a normalised
pointed lattice, the Taylor series at `0` of `L.translatedX t`, with coefficients mapped by `ι`,
is a series in the mapped Taylor series of `L.translatedY t a₁` with coefficients in `𝒪`. -/
theorem taylorSeries_translatedX_mem_substSubring
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) :
    (taylorSeries (L.translatedX t) 0).map ι ∈
      PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).mem_substSubring ha

/-- **`d/dz` preserves the series in `y` over a subring containing `ι a₁`.** For a normalised
pointed lattice, the derivative of a series in the mapped Taylor series of `L.translatedY t a₁`
with coefficients in `𝒪` is again such a series. -/
theorem derivative_mem_substSubring_taylorSeries_translatedY
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) {f : PowerSeries R}
    (hf : f ∈ PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y) :
    PowerSeries.derivative f ∈ PowerSeries.substSubring 𝒪
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).derivative_mem_substSubring ha hf

/-- For `z + t ∉ Λ`, the uniformization `φ_C` sends the class of `z + t` to `(x(z), y(z))`. -/
theorem weierstrassPointEquiv_mk_add (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk (z + t)) =
      .some (L.translatedX t z) (L.translatedY t a₁ z) (h.nonsingular_orderTwoForm hzt) := by
  refine h.weierstrassPointEquiv_mk_of_notMem hzt (h.nonsingular_orderTwoForm hzt)
    (L.translatedX_apply t z) ?_
  simp only [translatedY_apply, translatedX_apply]
  ring

private theorem weierstrassPointEquiv_mk_add_orderTwoFormPoint
    (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk z) + orderTwoFormPoint a₁ =
      .some (L.translatedX t z) (L.translatedY t a₁ z) (h.nonsingular_orderTwoForm hzt) := by
  rw [← h.weierstrassPointEquiv_mk_self, ← map_add, ← QuotientAddGroup.mk_add,
    h.weierstrassPointEquiv_mk_add hzt]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the X-coordinate of `φ(z)` is
`x(z)⁻¹`, using the zero coordinate projection at infinity. -/
@[simp]
theorem xCoord_weierstrassPointEquiv_mk (h : L.IsNormalizedPointed t a₁)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).xCoord = (L.translatedX t z)⁻¹ := by
  rw [eq_sub_of_add_eq (h.weierstrassPointEquiv_mk_add_orderTwoFormPoint hzt),
    sub_eq_add_neg, neg_orderTwoFormPoint, xCoord_some_add_orderTwoFormPoint]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the Y-coordinate of `φ(z)` is
`-(y(z) + a₁ x(z)) / x(z)²`, using the zero coordinate projection at infinity. -/
@[simp]
theorem yCoord_weierstrassPointEquiv_mk (h : L.IsNormalizedPointed t a₁)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).yCoord =
      -(L.translatedY t a₁ z + a₁ * L.translatedX t z) / L.translatedX t z ^ 2 := by
  rw [eq_sub_of_add_eq (h.weierstrassPointEquiv_mk_add_orderTwoFormPoint hzt),
    sub_eq_add_neg, neg_orderTwoFormPoint, yCoord_some_add_orderTwoFormPoint]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the parameter `-X / Y` of the
uniformized point `φ(z)` equals `x(z) / (y(z) + a₁ x(z))`. -/
theorem neg_xCoord_div_yCoord_weierstrassPointEquiv_mk (h : L.IsNormalizedPointed t a₁)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    -(h.weierstrassPointEquiv (QuotientAddGroup.mk z)).xCoord /
        (h.weierstrassPointEquiv (QuotientAddGroup.mk z)).yCoord =
      L.translatedX t z / (L.translatedY t a₁ z + a₁ * L.translatedX t z) := by
  rw [h.xCoord_weierstrassPointEquiv_mk hzt, h.yCoord_weierstrassPointEquiv_mk hzt,
    div_div_eq_mul_div, neg_mul, neg_div_neg_eq]
  by_cases hx : L.translatedX t z = 0
  · simp only [hx, inv_zero, zero_mul, zero_div]
  · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

/-- For a normalised pointed lattice and `z + t ∉ Λ`, the `Y`-coordinate of the
uniformized point `φ(z)` translated by `(0, 0)` is `y(z)`. -/
theorem yCoord_weierstrassPointEquiv_mk_add_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁)
    {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (h.weierstrassPointEquiv (QuotientAddGroup.mk z) + orderTwoFormPoint a₁).yCoord =
      L.translatedY t a₁ z := by
  rw [h.weierstrassPointEquiv_mk_add_orderTwoFormPoint hzt, Affine.Point.yCoord_some]

end IsNormalizedPointed

/-- For `t ∉ Λ`, the Taylor series at `0` of `x = L.translatedX t` and `y = L.translatedY t a₁`
satisfy the formal differential equation `x' = 2 y + a₁ x`. -/
theorem derivative_taylorSeries_translatedX (ht : t ∉ L.lattice) :
    PowerSeries.derivative (taylorSeries (L.translatedX t) 0) =
      2 * taylorSeries (L.translatedY t a₁) 0 +
        PowerSeries.C a₁ * taylorSeries (L.translatedX t) 0 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using ht
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : deriv (L.translatedX t) =ᶠ[𝓝 0]
      (fun _ ↦ (2 : ℂ)) * L.translatedY t a₁ + (fun _ ↦ a₁) * L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.mul_apply]
    exact L.deriv_translatedX a₁ hz
  rw [derivative_taylorSeries hx, taylorSeries_congr hev,
    taylorSeries_add (analyticAt_const.mul hy) (analyticAt_const.mul hx),
    taylorSeries_mul analyticAt_const hy, taylorSeries_mul analyticAt_const hx,
    taylorSeries_const, taylorSeries_const, map_ofNat]

end PeriodPair
