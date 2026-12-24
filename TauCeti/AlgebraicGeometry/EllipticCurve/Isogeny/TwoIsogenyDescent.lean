/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.TwoIsogenyForm

/-!
# The kernel of the descent map of a two-isogeny

Let `E : y² = x(x² + cx + d)` and `E′ : Y² = X(X² - 2cX + c² - 4d)` be the two Weierstrass curves
`WeierstrassCurve.twoIsogenyForm c d` and `WeierstrassCurve.twoIsogenyForm (-2c) (c² - 4d)` over a
field `K`, and assume that `E` is elliptic, that is `2 ≠ 0`, `d ≠ 0` and `c² - 4d ≠ 0` in `K`.
The classical two-isogeny `φ : E → E′` has kernel `{O, (0, 0)}`. The map `φ′ : E′(K) → E(K)`
(`WeierstrassCurve.twoIsogenyDualMap`) is given by the formulas of the dual isogeny of `φ`: it
sends `O` and `(0, 0)` to `O` and a point `(X, Y)` with `X ≠ 0` to
`(Y² / (4X²), Y(c² - 4d - X²) / (8X²))`. Here `φ′` is only a map on points: this file proves no
homomorphism or duality statement.

The descent map `α : E(K) → Kˣ` of the point `(0, 0)` of order two is the `2`-descent map
`WeierstrassCurve.twoDescentUnit` at `(0, 0)`: it sends `O` to `1`, `(0, 0)` to `d` and `(x, y)`
with `x ≠ 0` to `x`. This file shows that a point `P` of `E(K)` lies in the image of `φ′` exactly
when `α(P)` is a square. This describes the kernel of `E(K) → Kˣ ⧸ (Kˣ)²`, `P ↦ α(P)`.

## Main definitions

* `WeierstrassCurve.twoIsogenyDualMap`: the map `φ′ : E′(K) → E(K)` given by the formulas above.

## Main results

* `WeierstrassCurve.nonsingular_twoIsogenyDualMap`: the formula of `φ′` sends a point of `E′` with
  `X ≠ 0` to a nonsingular point of `E`.
* `WeierstrassCurve.coe_twoDescentUnit_twoIsogenyForm_some_of_eq`,
  `WeierstrassCurve.coe_twoDescentUnit_twoIsogenyForm_some_of_ne`: the values `d` and `x` of `α`.
* `WeierstrassCurve.twoIsogenyDualMap_some_of_sq_eq`: if `v² = u⁴ + cu² + d`, then `φ′` sends
  `(X, -2uX)` with `X = 2u² + c + 2v` to `(u², uv)`.
* `WeierstrassCurve.twoIsogenyDualMap_some_of_eq_mul_self`: if `d = s²`, then `φ′` sends
  `(c + 2s, 0)` to `(0, 0)`.
* `WeierstrassCurve.isSquare_twoDescentUnit_iff_mem_range_twoIsogenyDualMap`: `α(P)` is a square
  exactly when `P` is in the image of `φ′`.
-/

public section

namespace WeierstrassCurve

/-- If `v² = u⁴ + cu² + d`, then `(X, -2uX)` with `X = 2u² + c + 2v` lies on
`Y² = X(X² - 2cX + c² - 4d)`. -/
theorem equation_twoIsogenyForm_of_sq_eq {R : Type*} [CommRing R] {c d u v : R}
    (hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d) :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Equation (2 * u ^ 2 + c + 2 * v)
      (-2 * u * (2 * u ^ 2 + c + 2 * v)) := by
  rw [equation_twoIsogenyForm_iff]
  linear_combination (-4 * (2 * u ^ 2 + c + 2 * v)) * hv

variable {K : Type*} [Field K] {c d : K}

/-- If `Y² = X(X² - 2cX + c² - 4d)`, `X ≠ 0` and `2 ≠ 0`, then the point
`(Y² / (4X²), Y(c² - 4d - X²) / (8X²))` satisfies `y² = x(x² + cx + d)`. -/
theorem equation_twoIsogenyDualMap {X Y : K} (h2 : (2 : K) ≠ 0) (hX : X ≠ 0)
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Equation X Y) :
    (twoIsogenyForm c d).toAffine.Equation ((Y / (2 * X)) ^ 2)
      (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2)) := by
  rw [equation_twoIsogenyForm_iff]
  simp only [div_pow, mul_pow]
  rw [(equation_twoIsogenyForm_iff _ _ _ _).1 h]
  field_simp
  ring

/-- The formula of `φ′` sends a nonsingular point `(X, Y)` of `Y² = X(X² - 2cX + c² - 4d)` with
`X ≠ 0` to a nonsingular point of the elliptic curve `y² = x(x² + cx + d)`. -/
theorem nonsingular_twoIsogenyDualMap [(twoIsogenyForm c d).IsElliptic] {X Y : K}
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    (twoIsogenyForm c d).toAffine.Nonsingular ((Y / (2 * X)) ^ 2)
      (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2)) :=
  Affine.equation_iff_nonsingular.1 <| equation_twoIsogenyDualMap
    (isElliptic_twoIsogenyForm_iff.1 ‹_›).1.ne_zero hX h.1

variable [DecidableEq K]

/-- The `2`-descent map of `y² = x(x² + cx + d)` at `(0, 0)` sends `(0, y)` to `d`. -/
theorem coe_twoDescentUnit_twoIsogenyForm_some_of_eq
    {hT : (twoIsogenyForm c d).toAffine.Nonsingular 0 0} {x y : K}
    (h : (twoIsogenyForm c d).toAffine.Nonsingular x y) (hx : x = 0) :
    ((twoIsogenyForm c d).twoDescentUnit hT
      (Affine.evalEval_polynomialY_zero.trans (twoIsogenyForm_a₃ c d))
      (.some x y h) : K) = d := by
  rw [coe_twoDescentUnit_some_of_eq _ _ _ _ hx]
  simp

/-- The `2`-descent map of `y² = x(x² + cx + d)` at `(0, 0)` sends `(x, y)` with `x ≠ 0` to
`x`. -/
theorem coe_twoDescentUnit_twoIsogenyForm_some_of_ne
    {hT : (twoIsogenyForm c d).toAffine.Nonsingular 0 0} {x y : K}
    (h : (twoIsogenyForm c d).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ((twoIsogenyForm c d).twoDescentUnit hT
      (Affine.evalEval_polynomialY_zero.trans (twoIsogenyForm_a₃ c d))
      (.some x y h) : K) = x := by
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ hx, sub_zero]

variable (c d) in
/-- The map `φ′ : E′(K) → E(K)` from `E′ : Y² = X(X² - 2cX + c² - 4d)` to the elliptic curve
`E : y² = x(x² + cx + d)`. Its formulas are those of the dual of the two-isogeny `φ : E → E′`
with kernel `{O, (0, 0)}`; here it is only a map on points. It sends `O` and `(0, 0)` to `O`, and
`(X, Y)` with `X ≠ 0` to `(Y² / (4X²), Y(c² - 4d - X²) / (8X²))`. -/
def twoIsogenyDualMap [(twoIsogenyForm c d).IsElliptic] :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Point → (twoIsogenyForm c d).toAffine.Point
  | .zero => 0
  | .some X Y h =>
    if hX : X = 0 then 0
    else .some ((Y / (2 * X)) ^ 2) (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2))
      (nonsingular_twoIsogenyDualMap h hX)

variable [(twoIsogenyForm c d).IsElliptic]

variable (c d) in
/-- The map `φ′` sends `O` to `O`. -/
@[simp]
theorem twoIsogenyDualMap_zero : twoIsogenyDualMap c d 0 = 0 :=
  (rfl)

/-- The map `φ′` sends `(0, 0)` to `O`. -/
theorem twoIsogenyDualMap_some_of_eq {X Y : K}
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular X Y) (hX : X = 0) :
    twoIsogenyDualMap c d (.some X Y h) = 0 := by
  rw [twoIsogenyDualMap, dite_eq_left hX]

/-- The map `φ′` sends `(X, Y)` with `X ≠ 0` to `(Y² / (4X²), Y(c² - 4d - X²) / (8X²))`. -/
theorem twoIsogenyDualMap_some_of_ne {X Y : K}
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    twoIsogenyDualMap c d (.some X Y h) = .some ((Y / (2 * X)) ^ 2)
      (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2)) (nonsingular_twoIsogenyDualMap h hX) := by
  rw [twoIsogenyDualMap, dite_eq_right hX]

/-- The `2`-descent map at `(0, 0)` takes a square value on the image of `φ′`. -/
theorem isSquare_twoDescentUnit_twoIsogenyDualMap
    (Q : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Point) :
    IsSquare ((twoIsogenyForm c d).twoDescentUnit nonsingular_twoIsogenyForm_zero
      (Affine.evalEval_polynomialY_zero.trans (twoIsogenyForm_a₃ c d))
      (twoIsogenyDualMap c d Q)) := by
  have h2 := (isElliptic_twoIsogenyForm_iff.1 ‹(twoIsogenyForm c d).IsElliptic›).1.ne_zero
  rcases Q with _ | ⟨X, Y, h⟩
  · rw [← Affine.Point.zero_def, twoIsogenyDualMap_zero, twoDescentUnit_zero]
    exact IsSquare.one
  by_cases hX : X = 0
  · simp [twoIsogenyDualMap_some_of_eq h hX]
  rw [twoIsogenyDualMap_some_of_ne h hX, ← Units.isSquare_coe_iff]
  by_cases hY : Y = 0
  · rw [coe_twoDescentUnit_twoIsogenyForm_some_of_eq _ (by simp [hY])]
    have hq : X ^ 2 + -2 * c * X + (c ^ 2 - 4 * d) = 0 := by
      have := (equation_twoIsogenyForm_iff _ _ _ _).1 h.1
      rw [hY] at this
      exact (mul_eq_zero.1 (by linear_combination -this)).resolve_left hX
    refine ⟨(X - c) / 2, ?_⟩
    field_simp
    linear_combination -hq
  rw [coe_twoDescentUnit_twoIsogenyForm_some_of_ne _
    (pow_ne_zero 2 (div_ne_zero hY (mul_ne_zero h2 hX)))]
  exact ⟨Y / (2 * X), sq _⟩

/-- If `v² = u⁴ + cu² + d`, then `φ′` sends the point `(X, -2uX)` of `E′`, where
`X = 2u² + c + 2v`, to the point `(u², uv)` of `E`. -/
theorem twoIsogenyDualMap_some_of_sq_eq {u v : K} (hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d)
    (h' : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular (2 * u ^ 2 + c + 2 * v)
      (-2 * u * (2 * u ^ 2 + c + 2 * v)))
    (h : (twoIsogenyForm c d).toAffine.Nonsingular (u * u) (u * v)) :
    twoIsogenyDualMap c d (.some _ _ h') = .some (u * u) (u * v) h := by
  obtain ⟨h2, -, hD⟩ := isElliptic_twoIsogenyForm_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  replace h2 := h2.ne_zero
  have hX : 2 * u ^ 2 + c + 2 * v ≠ 0 := fun h0 ↦
    hD.ne_zero (by linear_combination (2 * u ^ 2 + c - 2 * v) * h0 + 4 * hv)
  rw [twoIsogenyDualMap_some_of_ne _ hX, Affine.Point.some.injEq]
  constructor
  · field_simp
  · rw [div_eq_iff (mul_ne_zero h2 (pow_ne_zero 2 (mul_ne_zero h2 hX)))]
    linear_combination (-8 * u * (2 * u ^ 2 + c + 2 * v)) * hv

/-- If `d = s²`, then `φ′` sends the point `(c + 2s, 0)` of `E′` to the point `(0, 0)` of `E`. -/
theorem twoIsogenyDualMap_some_of_eq_mul_self {s : K} (hs : d = s * s)
    (h' : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular (c + 2 * s) 0)
    (h : (twoIsogenyForm c d).toAffine.Nonsingular 0 0) :
    twoIsogenyDualMap c d (.some _ _ h') = .some 0 0 h := by
  simpa using twoIsogenyDualMap_some_of_sq_eq (c := c) (d := d) (u := 0) (v := s)
    (by linear_combination -hs) (by simpa using h') (by simpa using h)

/-- If the `2`-descent map at `(0, 0)` takes a square value at `P`, then `P` is in the image of
`φ′`. -/
theorem mem_range_twoIsogenyDualMap_of_isSquare {P : (twoIsogenyForm c d).toAffine.Point}
    (hP : IsSquare ((twoIsogenyForm c d).twoDescentUnit nonsingular_twoIsogenyForm_zero
      (Affine.evalEval_polynomialY_zero.trans (twoIsogenyForm_a₃ c d)) P)) :
    P ∈ Set.range (twoIsogenyDualMap c d) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, twoIsogenyDualMap_zero c d⟩
  have he := (equation_twoIsogenyForm_iff _ _ _ _).1 h.1
  rw [← Units.isSquare_coe_iff] at hP
  by_cases hx : x = 0
  · rw [coe_twoDescentUnit_twoIsogenyForm_some_of_eq h hx] at hP
    obtain ⟨s, hs⟩ := hP
    subst hx
    obtain rfl : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination he)
    have hv : s ^ 2 = 0 ^ 4 + c * 0 ^ 2 + d := by linear_combination -hs
    exact ⟨_, twoIsogenyDualMap_some_of_eq_mul_self hs (Affine.equation_iff_nonsingular.1
      (by simpa using equation_twoIsogenyForm_of_sq_eq hv)) h⟩
  rw [coe_twoDescentUnit_twoIsogenyForm_some_of_ne h hx] at hP
  obtain ⟨u, rfl⟩ := hP
  have hu : u ≠ 0 := fun h0 ↦ hx (by rw [h0, mul_zero])
  obtain ⟨v, rfl⟩ : ∃ v, y = u * v := ⟨y / u, by field_simp⟩
  have hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d :=
    mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination he)
  exact ⟨_, twoIsogenyDualMap_some_of_sq_eq hv
    (Affine.equation_iff_nonsingular.1 (equation_twoIsogenyForm_of_sq_eq hv)) h⟩

/-- **The kernel of the descent map of a two-isogeny.** For the elliptic curve
`E : y² = x(x² + cx + d)`, the `2`-descent map `α` at `(0, 0)` (with `α(O) = 1`, `α(0, 0) = d`
and `α(x, y) = x` for `x ≠ 0`) takes a square value at `P` exactly when `P` is in the image of
`φ′ : E′(K) → E(K)`, where `E′ : Y² = X(X² - 2cX + c² - 4d)`. -/
theorem isSquare_twoDescentUnit_iff_mem_range_twoIsogenyDualMap
    (P : (twoIsogenyForm c d).toAffine.Point) :
    IsSquare ((twoIsogenyForm c d).twoDescentUnit nonsingular_twoIsogenyForm_zero
      (Affine.evalEval_polynomialY_zero.trans (twoIsogenyForm_a₃ c d))
      P) ↔ P ∈ Set.range (twoIsogenyDualMap c d) := by
  refine ⟨mem_range_twoIsogenyDualMap_of_isSquare, ?_⟩
  rintro ⟨Q, rfl⟩
  exact isSquare_twoDescentUnit_twoIsogenyDualMap Q

end WeierstrassCurve
