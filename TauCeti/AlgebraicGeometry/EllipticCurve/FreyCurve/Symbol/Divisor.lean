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
`m = ±u`, meets the curve at `(-1, 0)`, `(m, -(m² + m))` and `(-m, m² - m)`. The values of the
three functions at the other points are the quotients of the values of the numerator and the
denominator.

## Main definitions

* `TauCeti.FreySymbol.curve u`: the curve `y² = x (x + 1) (x + u²)`.
* `TauCeti.FreySymbol.v`, `TauCeti.FreySymbol.w`, `TauCeti.FreySymbol.h`: the three units.
* `TauCeti.FreySymbol.zeroPoint`, `TauCeti.FreySymbol.negOnePoint`, `TauCeti.FreySymbol.negSqPoint`,
  `TauCeti.FreySymbol.posPoint`, `TauCeti.FreySymbol.negPoint`: the points `(0, 0)`, `(-1, 0)`,
  `(-u², 0)`, `(u, u² + u)` and `(-u, u² - u)`.

## Main results

* `TauCeti.FreySymbol.isElliptic_curve_iff`: the curve is elliptic exactly when `2 ≠ 0` and
  `u ≠ 0, 1, -1`.
* `TauCeti.FreySymbol.coe_w_eq_div`: `w = (u - x v) / (u + x v)`.
* `TauCeti.FreySymbol.principal_v`, `TauCeti.FreySymbol.principal_w`,
  `TauCeti.FreySymbol.principal_h`: the divisors
  `(v) = ((-u², 0)) - ((0, 0)) - ((-1, 0)) + (O)`,
  `(w) = ((u, u² + u)) + ((-u, -(u² - u))) - ((u, -(u² + u))) - ((-u, u² - u))` and
  `(h) = ((-1, 0)) + ((u, -(u² + u))) - ((-u, -(u² - u))) - (O)`.
* `TauCeti.FreySymbol.valuation_v_sub_lt_one`, `TauCeti.FreySymbol.valuation_w_sub_lt_one`,
  `TauCeti.FreySymbol.valuation_h_sub_lt_one`: the values at the points where numerator and
  denominator do not both vanish, and `TauCeti.FreySymbol.valuation_negOnePoint_w_add_one_lt_one`:
  `w(-1, 0) = -1`.
* `TauCeti.FreySymbol.map_v`, `TauCeti.FreySymbol.map_w`, `TauCeti.FreySymbol.map_h`: an extension
  of the base field carries the three functions to the same expressions.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Proposition 10.2 and its proof, pp. 29–31.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 and III.3.4.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.AlgebraicGeometry

namespace TauCeti.FreySymbol

variable {F : Type*} [Field F] (u : F)

/-- The curve `y² = x (x + 1) (x + u²)`. -/
abbrev curve : Affine F := (freyCurve (-1) (u ^ 2)).toAffine

/-- The equation `y² = x (x + 1) (x + u²)`. -/
theorem equation_iff (a b : F) :
    (curve u).Equation a b ↔ b ^ 2 = a * (a + 1) * (a + u ^ 2) := by
  rw [Affine.equation_iff]
  simp only [freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- The equation in the function field. -/
theorem genericY_sq : (curve u).genericY ^ 2 =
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

/-- `(m (x + 1) + y) (m (x + 1) - y) = (x + 1) (u² - x²)` for `m = ± u`. -/
private theorem line_mul_line :
    (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) *
      (algebraMap F _ u * ((curve u).genericX + 1) - genericY _) =
    -(((curve u).genericX + 1) *
      ((curve u).genericX + algebraMap F _ u) *
      ((curve u).genericX + algebraMap F _ (-u))) := by
  rw [map_neg]
  linear_combination -genericY_sq u

/-- The two lines `u (x + 1) ± y` are not zero. -/
private theorem line_mul_line_ne_zero :
    (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) *
      (algebraMap F _ u * ((curve u).genericX + 1) - genericY _) ≠ 0 := by
  rw [line_mul_line]
  exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by simpa using X_add_ne_zero u 1)
    (X_add_ne_zero u u)) (X_add_ne_zero u (-u)))

/-- The function `v = (x + u²) / y`. -/
noncomputable def v : (curve u).FunctionFieldˣ :=
  .mk0 _ (X_add_ne_zero u (u ^ 2)) / .mk0 _ (genericY_ne_zero _)

/-- The function `w = (u (x + 1) - y) / (u (x + 1) + y)`. -/
noncomputable def w : (curve u).FunctionFieldˣ :=
  .mk0 _ (right_ne_zero_of_mul (line_mul_line_ne_zero u)) /
    .mk0 _ (left_ne_zero_of_mul (line_mul_line_ne_zero u))

/-- The function `h = (u (x + 1) + y) / (x + u)`. -/
noncomputable def h : (curve u).FunctionFieldˣ :=
  .mk0 _ (left_ne_zero_of_mul (line_mul_line_ne_zero u)) / .mk0 _ (X_add_ne_zero u u)

/-- The value of the unit `v` in the function field. -/
theorem coe_v : (v u : (curve u).FunctionField) =
    (genericX _ + algebraMap F _ (u ^ 2)) / genericY _ := by
  simp [v]

/-- The value of the unit `w` in the function field. -/
theorem coe_w : (w u : (curve u).FunctionField) =
    (algebraMap F _ u * (genericX _ + 1) - genericY _) /
      (algebraMap F _ u * (genericX _ + 1) + genericY _) := by
  simp [w]

/-- The value of the unit `h` in the function field. -/
theorem coe_h : (h u : (curve u).FunctionField) =
    (algebraMap F _ u * (genericX _ + 1) + genericY _) / (genericX _ + algebraMap F _ u) := by
  simp [h]

/-- `w = (u - x v) / (u + x v)`. -/
theorem coe_w_eq_div : (w u : (curve u).FunctionField) =
    (algebraMap F _ u - genericX _ * (v u : (curve u).FunctionField)) /
      (algebraMap F _ u + genericX _ * (v u : (curve u).FunctionField)) := by
  have hy := genericY_ne_zero (curve u)
  have hx : (curve u).genericX + 1 ≠ 0 := by simpa using X_add_ne_zero u 1
  have hxv : (curve u).genericX * (v u : (curve u).FunctionField) =
      genericY _ / (genericX _ + 1) := by
    rw [coe_v, map_pow]
    field_simp
    linear_combination -genericY_sq u
  rw [hxv, coe_w, sub_div' hx, add_div' _ _ _ hx, div_div_div_cancel_right₀ hx]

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

section Points

variable [(curve u).IsElliptic]

/-- A solution of `y² = x (x + 1) (x + u²)` is a nonsingular point of the elliptic curve. -/
theorem nonsingular_of_sq_eq {a b : F} (h : b ^ 2 = a * (a + 1) * (a + u ^ 2)) :
    (curve u).Nonsingular a b :=
  equation_iff_nonsingular.1 ((equation_iff u a b).2 h)

/-- The point `(0, 0)`, of order two. -/
def zeroPoint : (curve u).Point := .some 0 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(-1, 0)`, of order two. -/
def negOnePoint : (curve u).Point := .some (-1) 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(-u², 0)`, of order two. -/
def negSqPoint : (curve u).Point := .some (-u ^ 2) 0 (nonsingular_of_sq_eq u (by ring))

/-- The point `(u, u² + u)`. -/
def posPoint : (curve u).Point := .some u (u ^ 2 + u) (nonsingular_of_sq_eq u (by ring))

/-- The point `(-u, u² - u)`. -/
def negPoint : (curve u).Point := .some (-u) (u ^ 2 - u) (nonsingular_of_sq_eq u (by ring))

/-- Unfolding of `TauCeti.FreySymbol.zeroPoint`. -/
theorem zeroPoint_eq_some : zeroPoint u = .some 0 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.negOnePoint`. -/
theorem negOnePoint_eq_some :
    negOnePoint u = .some (-1) 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.negSqPoint`. -/
theorem negSqPoint_eq_some :
    negSqPoint u = .some (-u ^ 2) 0 (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.posPoint`. -/
theorem posPoint_eq_some :
    posPoint u = .some u (u ^ 2 + u) (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- Unfolding of `TauCeti.FreySymbol.negPoint`. -/
theorem negPoint_eq_some :
    negPoint u = .some (-u) (u ^ 2 - u) (nonsingular_of_sq_eq u (by ring)) := (rfl)

/-- The point `-(u, u² + u) = (u, -(u² + u))`. -/
theorem neg_posPoint_eq_some :
    -posPoint u = .some u (-(u ^ 2 + u)) (nonsingular_of_sq_eq u (by ring)) := by
  rw [posPoint, Point.neg_some, Point.some.injEq]
  simp [negY]

/-- The point `-(-u, u² - u) = (-u, -(u² - u))`. -/
theorem neg_negPoint_eq_some :
    -negPoint u = .some (-u) (-(u ^ 2 - u)) (nonsingular_of_sq_eq u (by ring)) := by
  rw [negPoint, Point.neg_some, Point.some.injEq]
  simp [negY]

/-- The divisor `(P)` of a rational point `P`. -/
noncomputable abbrev pointDivisor (P : (curve u).Point) : Divisor F (curve u).FunctionField :=
  WeilDivisor.ofPoint ((curve u).pointEquivDegreeOnePlace P).val

/-- The parameter of an elliptic member of the family is not `0`, `1` or `-1`, and the
characteristic is not `2`. -/
theorem parameter_ne : (2 : F) ≠ 0 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 :=
  (isElliptic_curve_iff u).1 ‹_›

/-- The divisor of the vertical line `x + c` through `(a, b)`, for `c = -a`. -/
private theorem principal_X_add (c : F) {a b : F} (hab : (curve u).Nonsingular a b) (hc : c = -a) :
    Divisor.principal (isFunctionField _) (.mk0 _ (X_add_ne_zero u c)) =
      pointDivisor u (.some a b hab) + pointDivisor u (-.some a b hab) -
        (2 : ℤ) • pointDivisor u 0 := by
  rw [Point.zero_def, pointDivisor, pointDivisor, pointDivisor, coe_pointEquivDegreeOnePlace_zero]
  exact principal_eq_of_eq_genericX_sub_algebraMap _ hab (by simp [hc, sub_eq_add_neg])

/-- The divisor of `y` is `((0, 0)) + ((-1, 0)) + ((-u², 0)) - 3(O)`. -/
private theorem principal_Y :
    Divisor.principal (isFunctionField _) (.mk0 _ (genericY_ne_zero (curve u))) =
      pointDivisor u (zeroPoint u) + pointDivisor u (negOnePoint u) +
        pointDivisor u (negSqPoint u) - (3 : ℤ) • pointDivisor u 0 := by
  classical
  have hx : (0 : F) ≠ -1 := by simp
  have hadd : -(zeroPoint u + negOnePoint u) = negSqPoint u := by
    rw [zeroPoint, negOnePoint, negSqPoint, Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq]
    constructor <;> simp [addX, addY, negAddY, negY]
  rw [← hadd, zeroPoint, negOnePoint, Point.zero_def, pointDivisor, pointDivisor, pointDivisor,
    pointDivisor,
    coe_pointEquivDegreeOnePlace_zero]
  exact principal_eq_of_eq_genericY_sub_line _ _ _ (fun h ↦ hx h.1) (by simp)

/-- The line `m (x + 1) + y = 0`, for `m = ± u`. -/
private theorem principal_line {m : F} (hm : m ^ 2 = u ^ 2) {z : (curve u).FunctionFieldˣ}
    (hz : (z : (curve u).FunctionField) = algebraMap F _ m * (genericX _ + 1) + genericY _)
    (h₁ : (curve u).Nonsingular m (-(m ^ 2 + m))) (h₂ : (curve u).Nonsingular (-m) (m ^ 2 - m)) :
    Divisor.principal (isFunctionField _) z =
      pointDivisor u (negOnePoint u) + pointDivisor u (.some _ _ h₁) +
        pointDivisor u (.some _ _ h₂) - (3 : ℤ) • pointDivisor u 0 := by
  classical
  have hu := parameter_ne u
  have hx : -1 ≠ m := by grind
  have hx' : -1 - m ≠ 0 := sub_ne_zero.2 hx
  have hs : (curve u).slope (-1) m 0 (-(m ^ 2 + m)) = -m := by
    rw [slope_of_X_ne hx]
    field_simp
    ring
  have hadd : -(negOnePoint u + .some _ _ h₁) = .some _ _ h₂ := by
    rw [negOnePoint, Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq, hs]
    constructor
    · simp only [addX, freyCurve_a₁, freyCurve_a₂]
      linear_combination hm
    · simp only [addX, addY, negAddY, negY, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃]
      linear_combination -m * hm
  rw [← hadd, negOnePoint, Point.zero_def, pointDivisor, pointDivisor, pointDivisor, pointDivisor,
    coe_pointEquivDegreeOnePlace_zero]
  refine principal_eq_of_eq_genericY_sub_line _ _ _ (fun h ↦ hx h.1) ?_
  rw [hz, hs]
  simp only [map_neg, map_one, map_zero]
  ring

/-- **The divisor of `v`** is `((-u², 0)) - ((0, 0)) - ((-1, 0)) + (O)`. -/
theorem principal_v : Divisor.principal (isFunctionField _) (v u) =
    pointDivisor u (negSqPoint u) - pointDivisor u (zeroPoint u) - pointDivisor u (negOnePoint u) +
      pointDivisor u 0 := by
  have hneg : -negSqPoint u = negSqPoint u := by
    rw [negSqPoint, Point.neg_some, Point.some.injEq]
    simp [negY]
  rw [v, Divisor.principal_div, principal_Y, principal_X_add u (u ^ 2)
    (nonsingular_of_sq_eq u (a := -u ^ 2) (b := 0) (by ring)) (by ring), ← negSqPoint, hneg]
  module

/-- **The divisor of `h`**. -/
theorem principal_h : Divisor.principal (isFunctionField _) (h u) =
    pointDivisor u (negOnePoint u) + pointDivisor u (-posPoint u) - pointDivisor u (-negPoint u) -
      pointDivisor u 0 := by
  rw [h, Divisor.principal_div, principal_line u rfl rfl
    (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    principal_X_add u u (nonsingular_of_sq_eq u (a := -u) (b := u ^ 2 - u) (by ring)) (by ring),
    ← negPoint, ← neg_posPoint_eq_some]
  module

/-- **The divisor of `w`**. -/
theorem principal_w : Divisor.principal (isFunctionField _) (w u) =
    pointDivisor u (posPoint u) + pointDivisor u (-negPoint u) - pointDivisor u (-posPoint u) -
      pointDivisor u (negPoint u) := by
  have hneg : Divisor.principal (isFunctionField _)
      (.mk0 _ (right_ne_zero_of_mul (line_mul_line_ne_zero u))) =
      Divisor.principal (isFunctionField _)
        (-.mk0 _ (right_ne_zero_of_mul (line_mul_line_ne_zero u))) := by
    ext Q
    rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_neg, Place.ord_neg]
  rw [w, Divisor.principal_div, hneg, principal_line u (m := -u) (neg_sq u)
    (by simp; ring) (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    principal_line u rfl rfl (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)),
    ← negPoint, ← neg_posPoint_eq_some]
  have h₁ : Point.some (-u) (-((-u) ^ 2 + -u)) (nonsingular_of_sq_eq u (by ring)) =
      -negPoint u := by
    rw [neg_negPoint_eq_some, Point.some.injEq]
    exact ⟨rfl, by ring⟩
  have h₂ : Point.some (- -u) ((-u) ^ 2 - -u) (nonsingular_of_sq_eq u (by ring)) =
      posPoint u := by
    rw [posPoint, Point.some.injEq]
    exact ⟨by ring, by ring⟩
  rw [h₁, h₂]
  module

/-- The eight points carrying the divisors of `v`, `w` and `h` are distinct. -/
theorem nodup_points : [0, zeroPoint u, negOnePoint u, negSqPoint u, posPoint u, -posPoint u,
    negPoint u, -negPoint u].Nodup := by
  have hu := parameter_ne u
  rw [neg_posPoint_eq_some, neg_negPoint_eq_some]
  simp only [zeroPoint, negOnePoint, negSqPoint, posPoint, negPoint, List.nodup_cons,
    List.mem_cons, Point.some.injEq, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, Point.zero_def, reduceCtorEq]
  and_intros <;> grind

/-- A quotient of two linear functions takes at a point the quotient of their values. -/
private theorem valuation_div_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b)
    {z₁ z₂ : (curve u).FunctionFieldˣ} (l₁ m₁ n₁ l₂ m₂ n₂ : F)
    (hz₁ : (z₁ : (curve u).FunctionField) =
      algebraMap F _ l₁ * genericX _ + algebraMap F _ m₁ * genericY _ + algebraMap F _ n₁)
    (hz₂ : (z₂ : (curve u).FunctionField) =
      algebraMap F _ l₂ * genericX _ + algebraMap F _ m₂ * genericY _ + algebraMap F _ n₂) (c : F)
    (h₂ : l₂ * a + m₂ * b + n₂ ≠ 0)
    (h₁ : l₁ * a + m₁ * b + n₁ = c * (l₂ * a + m₂ * b + n₂)) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((z₁ / z₂ : (curve u).FunctionFieldˣ) - algebraMap F _ c) < 1 := by
  rw [coe_pointEquivDegreeOnePlace_some]
  set P := Place.ofPrime F (curve u).FunctionField (CoordinateRing.pointPlace hab.1)
  -- `z₁ - c z₂` is linear with value zero, and `z₂` is a unit
  have hnum := valuation_pointPlace_linear_sub_lt_one (curve u) hab.1 (l₁ - c * l₂) (m₁ - c * m₂)
    (n₁ - c * n₂)
  have hden := P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one (.mk0 _ h₂)
    (hz₂ ▸ valuation_pointPlace_linear_sub_lt_one (curve u) hab.1 l₂ m₂ n₂)
  have hden' : P.valuation z₂ = 1 := by
    rw [P.valuation_eq_exp_neg_ord z₂.ne_zero, hden, neg_zero, WithZero.exp_zero]
  rw [show (l₁ - c * l₂) * a + (m₁ - c * m₂) * b + (n₁ - c * n₂) = 0 by linear_combination h₁,
    map_zero, sub_zero] at hnum
  rw [Units.val_div_eq_div_val, div_sub' z₂.ne_zero, map_div₀, hden', div_one]
  convert hnum using 2
  rw [hz₁, hz₂]
  simp only [map_sub, map_mul]
  ring

/-- **The value of `v`** at a point `(a, b)` with `b ≠ 0` is `(a + u²) / b`. -/
theorem valuation_v_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b) (hb : b ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((v u : (curve u).FunctionField) - algebraMap F _ ((a + u ^ 2) / b)) < 1 :=
  valuation_div_sub_lt_one u hab 1 0 (u ^ 2) 0 1 0 (by simp) (by simp) _ (by simpa using hb)
    (by field_simp; ring)

/-- **The value of `w`** at a point `(a, b)` with `u (a + 1) + b ≠ 0` is
`(u (a + 1) - b) / (u (a + 1) + b)`. -/
theorem valuation_w_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b)
    (hb : u * (a + 1) + b ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((w u : (curve u).FunctionField) -
        algebraMap F _ ((u * (a + 1) - b) / (u * (a + 1) + b))) < 1 :=
  valuation_div_sub_lt_one u hab u (-1) u u 1 u (by simp; ring) (by simp; ring) _
    (by convert hb using 1; ring) (by field_simp; ring)

/-- **The value of `h`** at a point `(a, b)` with `a ≠ -u` is `(u (a + 1) + b) / (a + u)`. -/
theorem valuation_h_sub_lt_one {a b : F} (hab : (curve u).Nonsingular a b) (ha : a + u ≠ 0) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.valuation
      ((h u : (curve u).FunctionField) - algebraMap F _ ((u * (a + 1) + b) / (a + u))) < 1 :=
  valuation_div_sub_lt_one u hab u 1 u 1 0 u (by simp; ring) (by simp) _ (by simpa using ha)
    (by field_simp; ring)

/-- `w = -1` at `(-1, 0)`, where numerator and denominator of `w` both vanish. -/
theorem valuation_negOnePoint_w_add_one_lt_one :
    ((curve u).pointEquivDegreeOnePlace (negOnePoint u)).val.valuation
      ((w u : (curve u).FunctionField) + 1) < 1 := by
  classical
  have hne := nodup_points u
  obtain ⟨h2, h0, -⟩ := parameter_ne u
  set P := ((curve u).pointEquivDegreeOnePlace (negOnePoint u)).val with hP
  have hx : P.ord ((curve u).genericX + algebraMap F _ 1) = 2 := by
    have hneg : -negOnePoint u = negOnePoint u := by
      rw [negOnePoint, Point.neg_some, Point.some.injEq]
      simp [negY]
    have := congrArg (WeilDivisor.coeff · P) (principal_X_add u 1
      (nonsingular_of_sq_eq u (a := -1) (b := 0) (by ring)) (by ring))
    rw [← negOnePoint, hneg] at this
    simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_add,
      WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, hP,
      coeff_ofPoint_pointEquivDegreeOnePlace] at this
    grind
  have hl : P.ord (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) = 1 := by
    have := congrArg (WeilDivisor.coeff · P) (principal_line u rfl
      (z := .mk0 _ (left_ne_zero_of_mul (line_mul_line_ne_zero u))) rfl
      (nonsingular_of_sq_eq u (by ring)) (nonsingular_of_sq_eq u (by ring)))
    rw [← negPoint, ← neg_posPoint_eq_some] at this
    simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_add,
      WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, hP,
      coeff_ofPoint_pointEquivDegreeOnePlace] at this
    grind
  have hw : (w u : (curve u).FunctionField) + 1 = algebraMap F _ (2 * u) *
      ((curve u).genericX + algebraMap F _ 1) /
        (algebraMap F _ u * ((curve u).genericX + 1) + genericY _) := by
    rw [coe_w, div_add_one (left_ne_zero_of_mul (line_mul_line_ne_zero u))]
    simp only [map_mul, map_one, map_ofNat]
    ring
  have hc : algebraMap F (curve u).FunctionField (2 * u) ≠ 0 := by simp [h2, h0]
  have hne' := mul_ne_zero hc (X_add_ne_zero u 1)
  rw [hw, P.valuation_lt_one_iff_ord_pos (div_ne_zero hne'
    (left_ne_zero_of_mul (line_mul_line_ne_zero u))),
    P.ord_div hne' (left_ne_zero_of_mul (line_mul_line_ne_zero u)),
    P.ord_mul hc (X_add_ne_zero u 1), P.ord_algebraMap, hx, hl]
  norm_num

end Points

/-! ### Extension of the base field -/

section Map

variable {K : Type*} [Field K] (f : F →+* K)

/-- A field extension carries `v` to the function given by the same expression. -/
theorem map_v : FunctionField.map (curve u) f (v u) =
    (((curve u).map f).toAffine.genericX + algebraMap K _ (f u ^ 2)) / genericY _ := by
  simp [coe_v]

/-- A field extension carries `w` to the function given by the same expression. -/
theorem map_w : FunctionField.map (curve u) f (w u) =
    (algebraMap K _ (f u) * (((curve u).map f).toAffine.genericX + 1) - genericY _) /
      (algebraMap K _ (f u) * (genericX _ + 1) + genericY _) := by
  simp [coe_w]

/-- A field extension carries `h` to the function given by the same expression. -/
theorem map_h : FunctionField.map (curve u) f (h u) =
    (algebraMap K _ (f u) * (((curve u).map f).toAffine.genericX + 1) + genericY _) /
      (genericX _ + algebraMap K _ (f u)) := by
  simp [coe_h]

end Map

end TauCeti.FreySymbol
