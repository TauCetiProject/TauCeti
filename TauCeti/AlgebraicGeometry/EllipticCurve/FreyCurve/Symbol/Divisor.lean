/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
-- Proof-only: the divisors of lines.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Line

/-!
# Three functions on the curve `y² = x (x + 1) (x + u²)`

For `u` in a field `F` the curve `E_u : y² = x (x + 1) (x + u²)` is the Frey curve
`TauCeti.freyCurve (-1) (u ^ 2)`; it is elliptic exactly when the characteristic is not `2` and
`u ≠ 0, 1, -1`. Its function field carries the three units
```text
v = (x + u²) / y,   w = (u (x + 1) - y) / (u (x + 1) + y) = (u - x v) / (u + x v),
h = (u (x + 1) + y) / (x + u),
```
whose zeros and poles lie on the eight points `O`, `(0, 0)`, `(-1, 0)`, `(-u², 0)`, `(u, ±(u² + u))`
and `(-u, ±(u² - u))`. The divisors are read off from those of lines: `y` vanishes at the three
points of order two, `x + c` at the two points with `x = -c`, and the line `y = -m (x + 1)`, for
`m = ±u`, meets the curve at `(-1, 0)`, `(m, -(m² + m))` and `(-m, m² - m)`. The value of each
function at an affine point where its denominator does not vanish is the quotient of the values of
its numerator and its denominator.

## Main definitions

* `TauCeti.FreySymbol.curve u`: the curve `y² = x (x + 1) (x + u²)`.
* `TauCeti.FreySymbol.freyV`, `TauCeti.FreySymbol.freyW`, `TauCeti.FreySymbol.freyH`: the three
  units `v`, `w` and `h`.
* `TauCeti.FreySymbol.pointZero`, `TauCeti.FreySymbol.pointNegOne`, `TauCeti.FreySymbol.pointNegSq`,
  `TauCeti.FreySymbol.pointU`, `TauCeti.FreySymbol.pointNegU`: the points `(0, 0)`, `(-1, 0)`,
  `(-u², 0)`, `(u, u² + u)` and `(-u, u² - u)`.

## Main results

* `TauCeti.FreySymbol.isElliptic_curve_iff`: the curve is elliptic exactly when `2 ≠ 0` and
  `u ≠ 0, 1, -1`.
* `TauCeti.FreySymbol.coe_freyW_eq_div`: `w = (u - x v) / (u + x v)`.
* `TauCeti.FreySymbol.principal_freyV`, `TauCeti.FreySymbol.principal_freyW`,
  `TauCeti.FreySymbol.principal_freyH`: the divisors
  `(v) = ((-u², 0)) - ((0, 0)) - ((-1, 0)) + (O)`,
  `(w) = ((u, u² + u)) + ((-u, -(u² - u))) - ((u, -(u² + u))) - ((-u, u² - u))` and
  `(h) = ((-1, 0)) + ((u, -(u² + u))) - ((-u, -(u² - u))) - (O)`.
* `TauCeti.FreySymbol.valuation_freyV_sub_lt_one`, `TauCeti.FreySymbol.valuation_freyW_sub_lt_one`,
  `TauCeti.FreySymbol.valuation_freyH_sub_lt_one`: the values at the affine points
  where the denominator does not vanish.
* `TauCeti.FreySymbol.valuation_freyW_sub_one_lt_one`,
  `TauCeti.FreySymbol.valuation_pointNegOne_freyW_add_one_lt_one`: `w(a, 0) = 1` for `a ≠ -1`, and
  `w(-1, 0) = -1`.
* `TauCeti.FreySymbol.ord_infinity_freyV`,
  `TauCeti.FreySymbol.valuation_infinity_freyW_add_one_lt_one`: at the origin `O`, whether or not
  the curve is elliptic, `v` has a simple zero and `w` takes the value `-1`.
* `TauCeti.FreySymbol.map_freyV`, `TauCeti.FreySymbol.map_freyW`, `TauCeti.FreySymbol.map_freyH`: an
  extension of the base field carries the three functions to the same expressions.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Proposition 10.2 and its proof, pp. 29–31.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 and III.3.4.
-/

public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti.AlgebraicGeometry
open scoped Polynomial.Bivariate

namespace TauCeti.FreySymbol

variable {F : Type*} [Field F] (u : F)

/-- The curve `y² = x (x + 1) (x + u²)`. -/
abbrev curve : Affine F := (freyCurve (-1) (u ^ 2)).toAffine

/-- The equation `y² = x (x + 1) (x + u²)`. -/
theorem equation_curve_iff (a b : F) :
    (curve u).Equation a b ↔ b ^ 2 = a * (a + 1) * (a + u ^ 2) := by
  rw [Affine.equation_iff]
  simp only [freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- The equation in the function field. -/
theorem genericY_sq_curve : (curve u).genericY ^ 2 =
    (curve u).genericX * ((curve u).genericX + 1) *
      ((curve u).genericX + algebraMap F _ u ^ 2) := by
  have h := (equation_baseChange_iff _ _ _).1
    (equation_genericX_genericY (curve u))
  simp only [freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆, map_zero,
    map_neg, map_one, map_sub, map_mul, map_pow] at h
  linear_combination h

/-- The function `x + c` is not zero. -/
private theorem X_add_ne_zero (c : F) :
    (curve u).genericX + algebraMap F _ c ≠ 0 := fun h ↦
  genericX_ne_algebraMap (curve u) (-c) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)

/-- `(u (x + 1) + y) (u (x + 1) - y) = (x + 1) (u² - x²)`. -/
private theorem line_mul_line :
    (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) *
      (algebraMap F _ u * ((curve u).genericX + 1) - genericY _) =
    -(((curve u).genericX + 1) *
      ((curve u).genericX + algebraMap F _ u) *
      ((curve u).genericX + algebraMap F _ (-u))) := by
  rw [map_neg]
  linear_combination -genericY_sq_curve u

/-- The two lines `u (x + 1) ± y` are not zero. -/
private theorem line_mul_line_ne_zero :
    (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) *
      (algebraMap F _ u * ((curve u).genericX + 1) - genericY _) ≠ 0 := by
  rw [line_mul_line]
  exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by simpa using X_add_ne_zero u 1)
    (X_add_ne_zero u u)) (X_add_ne_zero u (-u)))

/-- The function `v = (x + u²) / y`. -/
noncomputable def freyV : (curve u).FunctionFieldˣ :=
  .mk0 _ (X_add_ne_zero u (u ^ 2)) / .mk0 _ (genericY_ne_zero _)

/-- The function `w = (u (x + 1) - y) / (u (x + 1) + y)`. -/
noncomputable def freyW : (curve u).FunctionFieldˣ :=
  .mk0 _ (right_ne_zero_of_mul (line_mul_line_ne_zero u)) /
    .mk0 _ (left_ne_zero_of_mul (line_mul_line_ne_zero u))

/-- The function `h = (u (x + 1) + y) / (x + u)`. -/
noncomputable def freyH : (curve u).FunctionFieldˣ :=
  .mk0 _ (left_ne_zero_of_mul (line_mul_line_ne_zero u)) / .mk0 _ (X_add_ne_zero u u)

/-- The value of the unit `v` in the function field. -/
theorem coe_freyV : (freyV u : (curve u).FunctionField) =
    (genericX _ + algebraMap F _ (u ^ 2)) / genericY _ := by
  simp [freyV]

/-- The value of the unit `w` in the function field. -/
theorem coe_freyW : (freyW u : (curve u).FunctionField) =
    (algebraMap F _ u * (genericX _ + 1) - genericY _) /
      (algebraMap F _ u * (genericX _ + 1) + genericY _) := by
  simp [freyW]

/-- The value of the unit `h` in the function field. -/
theorem coe_freyH : (freyH u : (curve u).FunctionField) =
    (algebraMap F _ u * (genericX _ + 1) + genericY _) / (genericX _ + algebraMap F _ u) := by
  simp [freyH]

/-- `w = (u - x v) / (u + x v)`. -/
theorem coe_freyW_eq_div : (freyW u : (curve u).FunctionField) =
    (algebraMap F _ u - genericX _ * (freyV u : (curve u).FunctionField)) /
      (algebraMap F _ u + genericX _ * (freyV u : (curve u).FunctionField)) := by
  have hy := genericY_ne_zero (curve u)
  have hx : (curve u).genericX + 1 ≠ 0 := by simpa using X_add_ne_zero u 1
  have hxv : (curve u).genericX * (freyV u : (curve u).FunctionField) =
      genericY _ / (genericX _ + 1) := by
    rw [coe_freyV, map_pow]
    field_simp
    linear_combination -genericY_sq_curve u
  rw [hxv, coe_freyW, sub_div' hx, add_div' _ _ _ hx, div_div_div_cancel_right₀ hx]

/-- The function `x + c` has a double pole at the origin. -/
private theorem infinityPlace_X_add (c : F) :
    (curve u).infinityPlace ((curve u).genericX + algebraMap F _ c) = WithZero.exp 2 := by
  rw [← infinityPlace_genericX_sub_algebraMap (curve u) (-c), map_neg, sub_neg_eq_add]

/-- The function `v` has a simple zero at the origin. -/
@[simp]
theorem ord_infinity_freyV :
    (Place.infinity (curve u)).ord (freyV u : (curve u).FunctionField) = 1 := by
  rw [Place.ord_eq_iff_valuation_eq_exp_neg _ (freyV u).ne_zero, Place.valuation_infinity,
    coe_freyV, map_div₀, infinityPlace_X_add, infinityPlace_genericY, ← WithZero.exp_sub]
  norm_num

/-- `w = -1` at the origin. -/
theorem valuation_infinity_freyW_add_one_lt_one :
    (Place.infinity (curve u)).valuation ((freyW u : (curve u).FunctionField) + 1) < 1 := by
  have hx (c : F) : (curve u).infinityPlace (algebraMap F _ c * (genericX _ + 1)) <
      (curve u).infinityPlace (genericY _) := by
    rw [map_mul, ← map_one (algebraMap F (curve u).FunctionField), infinityPlace_X_add,
      infinityPlace_genericY]
    exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c)).trans_lt
      (by decide)
  -- `w + 1 = 2 u (x + 1) / (u (x + 1) + y)`, and the pole of `y` dominates
  rw [Place.valuation_infinity, coe_freyW,
    div_add_one (left_ne_zero_of_mul (line_mul_line_ne_zero u)), sub_add_add_cancel, ← add_mul,
    ← map_add, map_div₀, Valuation.map_add_eq_of_lt_right _ (hx u)]
  exact (div_lt_one₀ (zero_le.trans_lt (hx 0))).2 (hx _)

/-- **The curve `y² = x (x + 1) (x + u²)` is elliptic** exactly when the characteristic is not `2`
and `u ≠ 0, 1, -1`. -/
theorem isElliptic_curve_iff :
    (curve u).IsElliptic ↔ (2 : F) ≠ 0 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  by_cases h2 : (2 : F) = 0
  · simp [isElliptic_freyCurve_iff, h2]
  rw [isElliptic_freyCurve_iff_ne_zero h2]
  simp only [ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    OfNat.ofNat_ne_zero, true_and, h2]
  grind

/-- The curve `y² = x (x + 1) (x + 16)` over `ℚ` is elliptic. -/
instance : (curve (4 : ℚ)).IsElliptic :=
  (isElliptic_curve_iff _).2 (by norm_num)

section Points

variable [(curve u).IsElliptic]

/-- A solution of `y² = x (x + 1) (x + u²)` is a nonsingular point of the elliptic curve. -/
theorem nonsingular_of_sq_eq {a b : F} (h : b ^ 2 = a * (a + 1) * (a + u ^ 2)) :
    (curve u).Nonsingular a b :=
  equation_iff_nonsingular.1 ((equation_curve_iff u a b).2 h)

/-- The point `(0, 0)`, of order two. -/
def pointZero : (curve u).Point := .some 0 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(-1, 0)`, of order two. -/
def pointNegOne : (curve u).Point := .some (-1) 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(-u², 0)`, of order two. -/
def pointNegSq : (curve u).Point := .some (-u ^ 2) 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(u, u² + u)`. -/
def pointU : (curve u).Point := .some u (u ^ 2 + u) (nonsingular_of_sq_eq u (by ring))

/-- The point `(-u, u² - u)`. -/
def pointNegU : (curve u).Point := .some (-u) (u ^ 2 - u) (nonsingular_of_sq_eq u (by ring))

/-- Unfolding of `TauCeti.FreySymbol.pointZero`. -/
theorem pointZero_eq_some : pointZero u = .some 0 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.pointNegOne`. -/
theorem pointNegOne_eq_some :
    pointNegOne u = .some (-1) 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.pointNegSq`. -/
theorem pointNegSq_eq_some :
    pointNegSq u = .some (-u ^ 2) 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.pointU`. -/
theorem pointU_eq_some :
    pointU u = .some u (u ^ 2 + u) (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.pointNegU`. -/
theorem pointNegU_eq_some :
    pointNegU u = .some (-u) (u ^ 2 - u) (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- The point `-(u, u² + u) = (u, -(u² + u))`. -/
theorem neg_pointU_eq_some :
    -pointU u = .some u (-(u ^ 2 + u)) (nonsingular_of_sq_eq u (by ring)) := by
  rw [pointU, Point.neg_some, Point.some.injEq]
  simp [negY]

/-- The point `-(-u, u² - u) = (-u, -(u² - u))`. -/
theorem neg_pointNegU_eq_some :
    -pointNegU u = .some (-u) (-(u ^ 2 - u)) (nonsingular_of_sq_eq u (by ring)) := by
  rw [pointNegU, Point.neg_some, Point.some.injEq]
  simp [negY]

/-- The parameter of an elliptic member of the family is not `0`, `1` or `-1`, and the
characteristic is not `2`. -/
theorem parameter_ne : (2 : F) ≠ 0 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 :=
  (isElliptic_curve_iff u).1 ‹_›

/-- The divisor of the vertical line `x + c` through `(a, b)`, for `c = -a`. -/
private theorem principal_X_add (c : F) {a b : F} (hab : (curve u).Nonsingular a b) (hc : c = -a) :
    Divisor.principal (isFunctionField _) (.mk0 _ (X_add_ne_zero u c)) =
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val +
        WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (-.some a b hab)).val -
        (2 : ℤ) • WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace 0).val := by
  rw [Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  exact principal_eq_of_eq_genericX_sub_algebraMap _ hab (by simp [hc, sub_eq_add_neg])

/-- The divisor of `y` is `((0, 0)) + ((-1, 0)) + ((-u², 0)) - 3(O)`. -/
private theorem principal_Y :
    Divisor.principal (isFunctionField _) (.mk0 _ (genericY_ne_zero (curve u))) =
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointZero u)).val +
        WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val +
        WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val -
        (3 : ℤ) • WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace 0).val := by
  classical
  have hx : (0 : F) ≠ -1 := by simp
  have hadd : -(pointZero u + pointNegOne u) = pointNegSq u := by
    rw [pointZero, pointNegOne, pointNegSq, Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq]
    constructor <;> simp [addX, addY, negAddY, negY]
  rw [← hadd, pointZero, pointNegOne, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  exact principal_eq_of_eq_genericY_sub_line _ _ _ (fun h ↦ hx h.1) (by simp)

/-- The line `m (x + 1) + y = 0`, for `m = ± u`. -/
private theorem principal_line {m : F} (hm : m ^ 2 = u ^ 2) {z : (curve u).FunctionFieldˣ}
    (hz : (z : (curve u).FunctionField) = algebraMap F _ m * (genericX _ + 1) + genericY _)
    (h₁ : (curve u).Nonsingular m (-(m ^ 2 + m))) (h₂ : (curve u).Nonsingular (-m) (m ^ 2 - m)) :
    Divisor.principal (isFunctionField _) z =
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val +
        WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (.some _ _ h₁)).val +
        WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (.some _ _ h₂)).val -
        (3 : ℤ) • WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace 0).val := by
  classical
  have hu := parameter_ne u
  have hx : -1 ≠ m := by grind
  have hx' : -1 - m ≠ 0 := sub_ne_zero.2 hx
  have hs : (curve u).slope (-1) m 0 (-(m ^ 2 + m)) = -m := by
    rw [slope_of_X_ne hx]
    field_simp
    ring
  have hadd : -(pointNegOne u + .some _ _ h₁) = .some _ _ h₂ := by
    rw [pointNegOne, Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq, hs]
    constructor
    · simp only [addX, freyCurve_a₁, freyCurve_a₂]
      linear_combination hm
    · simp only [addX, addY, negAddY, negY, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃]
      linear_combination -m * hm
  rw [← hadd, pointNegOne, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  refine principal_eq_of_eq_genericY_sub_line _ _ _ (fun h ↦ hx h.1) ?_
  rw [hz, hs]
  simp only [map_neg, map_one, map_zero]
  ring

/-- **The divisor of `v`** is `((-u², 0)) - ((0, 0)) - ((-1, 0)) + (O)`. -/
theorem principal_freyV : Divisor.principal (isFunctionField _) (freyV u) =
    WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointZero u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val +
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace 0).val := by
  have hneg : -pointNegSq u = pointNegSq u := by
    rw [pointNegSq, Point.neg_some, Point.some.injEq]
    simp [negY]
  rw [freyV, Divisor.principal_div, principal_Y, principal_X_add u (u ^ 2)
    (nonsingular_of_sq_eq u (a := -u ^ 2) (b := 0) (by ring)) (by ring), ← pointNegSq, hneg]
  module

/-- **The divisor of `h`** is `((-1, 0)) + ((u, -(u² + u))) - ((-u, -(u² - u))) - (O)`. -/
theorem principal_freyH : Divisor.principal (isFunctionField _) (freyH u) =
    WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val +
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (-pointU u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (-pointNegU u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace 0).val := by
  rw [freyH, Divisor.principal_div, principal_line u rfl rfl
    (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    principal_X_add u u (nonsingular_of_sq_eq u (a := -u) (b := u ^ 2 - u) (by ring)) (by ring),
    ← pointNegU, ← neg_pointU_eq_some]
  module

/-- **The divisor of `w`** is
`((u, u² + u)) + ((-u, -(u² - u))) - ((u, -(u² + u))) - ((-u, u² - u))`. -/
theorem principal_freyW : Divisor.principal (isFunctionField _) (freyW u) =
    WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointU u)).val +
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (-pointNegU u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (-pointU u)).val -
      WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace (pointNegU u)).val := by
  rw [freyW, Divisor.principal_div, ← Divisor.principal_neg, principal_line u (m := -u) (neg_sq u)
    (by simp only [Units.val_neg, Units.val_mk0, map_neg]; ring)
    (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    principal_line u rfl rfl (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    ← pointNegU, ← neg_pointU_eq_some]
  have h₁ : Point.some (-u) (-((-u) ^ 2 + -u)) (nonsingular_of_sq_eq u (by ring)) =
      -pointNegU u := by
    rw [neg_pointNegU_eq_some, Point.some.injEq]
    exact ⟨rfl, by ring⟩
  have h₂ : Point.some (- -u) ((-u) ^ 2 - -u) (nonsingular_of_sq_eq u (by ring)) =
      pointU u := by
    rw [pointU, Point.some.injEq]
    exact ⟨by ring, by ring⟩
  rw [h₁, h₂]
  module

/-- **The value of `v`** at a point `(a, b)` with `b ≠ 0` is `(a + u²) / b`. -/
theorem valuation_freyV_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b) (hb : b ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((freyV u : (curve u).FunctionField) - algebraMap F _ ((a + u ^ 2) / b)) < 1 :=
  valuation_pointEquivDegreeOnePlace_some_sub_lt_one _ hab (C X + C (C (u ^ 2))) Y
    (by simp only [coe_freyV, map_add, ← genericX_def, ← genericY_def, algebraMap_mk_C_C])
    (by simpa [evalEval_C] using hb) (by simp [evalEval_C, hb])

/-- **The value of `w`** at a point `(a, b)` with `u (a + 1) + b ≠ 0` is
`(u (a + 1) - b) / (u (a + 1) + b)`. -/
theorem valuation_freyW_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b)
    (hb : u * (a + 1) + b ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((freyW u : (curve u).FunctionField) -
        algebraMap F _ ((u * (a + 1) - b) / (u * (a + 1) + b))) < 1 :=
  valuation_pointEquivDegreeOnePlace_some_sub_lt_one _ hab
    (C (C u) * (C X + 1) - Y) (C (C u) * (C X + 1) + Y)
    (by simp only [coe_freyW, map_sub, map_add, map_mul, map_one, ← genericX_def, ← genericY_def,
      algebraMap_mk_C_C])
    (by simpa [evalEval_C] using hb) (by simp [evalEval_C, hb])

/-- `w = 1` at a point `(a, 0)` with `a ≠ -1`. -/
theorem valuation_freyW_sub_one_lt_one {a : F} (ha₀ : (curve u).Nonsingular a 0) (ha : a ≠ -1) :
    ((curve u).pointEquivDegreeOnePlace (.some a 0 ha₀)).val.valuation
      ((freyW u : (curve u).FunctionField) - 1) < 1 := by
  have hu := parameter_ne u
  have hb : u * (a + 1) + 0 ≠ 0 := by grind
  have h := valuation_freyW_sub_lt_one u ha₀ hb
  rwa [sub_zero, add_zero, div_self (by simpa using hb), map_one] at h

/-- **The value of `h`** at a point `(a, b)` with `a ≠ -u` is `(u (a + 1) + b) / (a + u)`. -/
theorem valuation_freyH_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b) (ha : a + u ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((freyH u : (curve u).FunctionField) - algebraMap F _ ((u * (a + 1) + b) / (a + u))) < 1 :=
  valuation_pointEquivDegreeOnePlace_some_sub_lt_one _ hab (C (C u) * (C X + 1) + Y) (C X + C (C u))
    (by simp only [coe_freyH, map_add, map_mul, map_one, ← genericX_def, ← genericY_def,
      algebraMap_mk_C_C])
    (by simpa [evalEval_C] using ha) (by simp [evalEval_C, ha])

/-- `w = -1` at `(-1, 0)`, where numerator and denominator of `w` both vanish. -/
theorem valuation_pointNegOne_freyW_add_one_lt_one :
    ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val.valuation
      ((freyW u : (curve u).FunctionField) + 1) < 1 := by
  have hu := parameter_ne u
  -- multiplying `w = (u - x v) / (u + x v)` through by `y` gives a quotient with value `-1`
  have hw : (freyW u : (curve u).FunctionField) =
      (algebraMap F _ u * genericY _ - genericX _ * (genericX _ + algebraMap F _ (u ^ 2))) /
        (algebraMap F _ u * genericY _ + genericX _ * (genericX _ + algebraMap F _ (u ^ 2))) := by
    have hy := genericY_ne_zero (curve u)
    rw [coe_freyW_eq_div, ← mul_div_mul_right _ _ hy, sub_mul, add_mul, mul_assoc, coe_freyV,
      div_mul_cancel₀ _ hy]
  have h := valuation_pointEquivDegreeOnePlace_some_sub_lt_one _ (z := freyW u)
    (nonsingular_of_sq_eq u (a := -1) (b := 0) (by ring))
    (C (C u) * Y - C X * (C X + C (C (u ^ 2)))) (C (C u) * Y + C X * (C X + C (C (u ^ 2))))
    (by simp only [hw, map_sub, map_add, map_mul, ← genericX_def, ← genericY_def,
      algebraMap_mk_C_C])
    (by
      simp only [evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_C, eval_X]
      grind) (c := -1) (by simp [evalEval_C])
  rwa [← pointNegOne, map_neg, map_one, sub_neg_eq_add] at h

end Points

/-! ### Extension of the base field -/

section Map

variable {K : Type*} [Field K] (f : F →+* K)

/-- A field extension carries `v` to the function given by the same expression. -/
theorem map_freyV : FunctionField.map (curve u) f (freyV u) =
    (((curve u).map f).toAffine.genericX + algebraMap K _ (f u ^ 2)) / genericY _ := by
  simp [coe_freyV]

/-- A field extension carries `w` to the function given by the same expression. -/
theorem map_freyW : FunctionField.map (curve u) f (freyW u) =
    (algebraMap K _ (f u) * (((curve u).map f).toAffine.genericX + 1) - genericY _) /
      (algebraMap K _ (f u) * (genericX _ + 1) + genericY _) := by
  simp [coe_freyW]

/-- A field extension carries `h` to the function given by the same expression. -/
theorem map_freyH : FunctionField.map (curve u) f (freyH u) =
    (algebraMap K _ (f u) * (((curve u).map f).toAffine.genericX + 1) + genericY _) /
      (genericX _ + algebraMap K _ (f u)) := by
  simp [coe_freyH]

end Map

end TauCeti.FreySymbol
