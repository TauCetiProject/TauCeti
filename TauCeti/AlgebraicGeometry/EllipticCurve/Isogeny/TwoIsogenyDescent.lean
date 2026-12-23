/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent

/-!
# The kernel of the descent map of a two-isogeny

Let `E : y² = x(x² + cx + d)` and `E′ : Y² = X(X² - 2cX + c² - 4d)` be the two Weierstrass curves
`WeierstrassCurve.twoIsogenyForm c d` and `WeierstrassCurve.twoIsogenyForm (-2c) (c² - 4d)` over a
field `K`, and assume that `E` is elliptic, that is `2 ≠ 0`, `d ≠ 0` and `c² - 4d ≠ 0` in `K`.
The map `φ′ : E′(K) → E(K)` (`WeierstrassCurve.twoIsogenyDualMap`) sends `O` and `(0, 0)` to `O`
and a point `(X, Y)` with `X ≠ 0` to `(Y² / (4X²), Y(c² - 4d - X²) / (8X²))`. The descent map
`α : E(K) → Kˣ` of the point `(0, 0)` of order two is the `2`-descent map
`WeierstrassCurve.twoDescentUnit` at `(0, 0)`: it sends `O` to `1`, `(0, 0)` to `d` and `(x, y)`
with `x ≠ 0` to `x`. This file shows that a point `P` of `E(K)` lies in the image of `φ′` exactly
when `α(P)` is a square. This describes the kernel of `E(K) → Kˣ ⧸ (Kˣ)²`, `P ↦ α(P)`.

## Main definitions

* `WeierstrassCurve.twoIsogenyForm`: the Weierstrass curve `y² = x(x² + cx + d)`.
* `WeierstrassCurve.twoIsogenyDualMap`: the map `φ′ : E′(K) → E(K)` given by the formulas above.

## Main results

* `WeierstrassCurve.twoIsogenyForm_isElliptic_iff`: over a field, `E` is elliptic exactly when
  `2 ≠ 0`, `d ≠ 0` and `c² - 4d ≠ 0`; then `E′` is elliptic too.
* `WeierstrassCurve.nonsingular_twoIsogenyDualMap`: the formula of `φ′` sends a point of `E′` with
  `X ≠ 0` to a nonsingular point of `E`.
* `WeierstrassCurve.some_zero_mem_range_twoIsogenyDualMap`,
  `WeierstrassCurve.some_mul_self_mem_range_twoIsogenyDualMap`: explicit preimages under `φ′`.
* `WeierstrassCurve.isSquare_twoDescentUnit_iff_mem_range`: `α(P)` is a square exactly when `P`
  is in the image of `φ′`.
-/

public section

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R]

/-- The Weierstrass curve `y² = x(x² + cx + d)`, with `a₂ = c`, `a₄ = d` and
`a₁ = a₃ = a₆ = 0`. -/
def twoIsogenyForm (c d : R) : WeierstrassCurve R := ⟨0, c, 0, d, 0⟩

/-- The coefficient `a₁ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₁ (c d : R) : (twoIsogenyForm c d).a₁ = 0 :=
  (rfl)

/-- The coefficient `a₂ = c` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₂ (c d : R) : (twoIsogenyForm c d).a₂ = c :=
  (rfl)

/-- The coefficient `a₃ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₃ (c d : R) : (twoIsogenyForm c d).a₃ = 0 :=
  (rfl)

/-- The coefficient `a₄ = d` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₄ (c d : R) : (twoIsogenyForm c d).a₄ = d :=
  (rfl)

/-- The coefficient `a₆ = 0` of `twoIsogenyForm c d`. -/
@[simp]
theorem twoIsogenyForm_a₆ (c d : R) : (twoIsogenyForm c d).a₆ = 0 :=
  (rfl)

/-- The affine points of `twoIsogenyForm c d` are the solutions of `y² = x(x² + cx + d)`. -/
theorem twoIsogenyForm_equation_iff (c d x y : R) :
    (twoIsogenyForm c d).toAffine.Equation x y ↔ y ^ 2 = x * (x ^ 2 + c * x + d) := by
  rw [Affine.equation_iff]
  simp only [twoIsogenyForm, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant of `y² = x(x² + cx + d)` is `16 d² (c² - 4d)`. -/
theorem twoIsogenyForm_Δ (c d : R) : (twoIsogenyForm c d).Δ = 16 * d ^ 2 * (c ^ 2 - 4 * d) := by
  rw [Δ]
  simp only [b₂, b₄, b₆, b₈, twoIsogenyForm]
  ring

end CommRing

section Field

variable {K : Type*} [Field K] {c d : K}

/-- Over a field, `y² = x(x² + cx + d)` is elliptic exactly when `2 ≠ 0`, `d ≠ 0` and
`c² - 4d ≠ 0`. -/
theorem twoIsogenyForm_isElliptic_iff :
    (twoIsogenyForm c d).IsElliptic ↔ (2 : K) ≠ 0 ∧ d ≠ 0 ∧ c ^ 2 - 4 * d ≠ 0 := by
  rw [isElliptic_iff, twoIsogenyForm_Δ, isUnit_iff_ne_zero, (by norm_num : (16 : K) = 2 ^ 4)]
  simp [and_assoc]

/-- If `y² = x(x² + cx + d)` is elliptic, so is `Y² = X(X² - 2cX + c² - 4d)`. -/
instance [(twoIsogenyForm c d).IsElliptic] :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).IsElliptic := by
  obtain ⟨h2, hd, hD⟩ := twoIsogenyForm_isElliptic_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  refine twoIsogenyForm_isElliptic_iff.2 ⟨h2, hD, ?_⟩
  rw [(by ring : (-2 * c) ^ 2 - 4 * (c ^ 2 - 4 * d) = 2 ^ 4 * d)]
  exact mul_ne_zero (pow_ne_zero 4 h2) hd

/-- The point `(0, 0)` of an elliptic curve `y² = x(x² + cx + d)` is nonsingular. -/
theorem twoIsogenyForm_nonsingular_zero [(twoIsogenyForm c d).IsElliptic] :
    (twoIsogenyForm c d).toAffine.Nonsingular 0 0 :=
  Affine.equation_iff_nonsingular.1 <| (twoIsogenyForm_equation_iff c d 0 0).2 (by ring)

/-- The partial derivative in `y` of `y² - x(x² + cx + d)` vanishes at `(0, 0)`. -/
theorem twoIsogenyForm_evalEval_polynomialY_zero :
    (twoIsogenyForm c d).toAffine.polynomialY.evalEval 0 0 = 0 := by
  simp [Affine.evalEval_polynomialY, twoIsogenyForm]

/-- The value `c_T = -W_X(0, 0)` of the `2`-descent map of `y² = x(x² + cx + d)` at `(0, 0)` is
`d`. -/
theorem twoIsogenyForm_neg_evalEval_polynomialX_zero :
    -(twoIsogenyForm c d).toAffine.polynomialX.evalEval 0 0 = d := by
  simp [Affine.evalEval_polynomialX_zero, twoIsogenyForm]

/-- If `Y² = X(X² - 2cX + c² - 4d)`, `X ≠ 0` and `2 ≠ 0`, then the point
`(Y² / (4X²), Y(c² - 4d - X²) / (8X²))` satisfies `y² = x(x² + cx + d)`. -/
theorem twoIsogenyForm_equation_dualMap {X Y : K} (h2 : (2 : K) ≠ 0) (hX : X ≠ 0)
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Equation X Y) :
    (twoIsogenyForm c d).toAffine.Equation ((Y / (2 * X)) ^ 2)
      (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2)) := by
  rw [twoIsogenyForm_equation_iff]
  simp only [div_pow, mul_pow]
  rw [(twoIsogenyForm_equation_iff _ _ _ _).1 h]
  field_simp
  ring

/-- The formula of `φ′` sends a nonsingular point `(X, Y)` of `Y² = X(X² - 2cX + c² - 4d)` with
`X ≠ 0` to a nonsingular point of the elliptic curve `y² = x(x² + cx + d)`. -/
theorem nonsingular_twoIsogenyDualMap [(twoIsogenyForm c d).IsElliptic] {X Y : K}
    (h : (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    (twoIsogenyForm c d).toAffine.Nonsingular ((Y / (2 * X)) ^ 2)
      (Y * (c ^ 2 - 4 * d - X ^ 2) / (2 * (2 * X) ^ 2)) :=
  Affine.equation_iff_nonsingular.1 <| twoIsogenyForm_equation_dualMap
    (twoIsogenyForm_isElliptic_iff.1 ‹_›).1 hX h.1

/-- Above a point `(u², uv)` of `y² = x(x² + cx + d)`, with `v² = u⁴ + cu² + d`, lies the point
`(X, -2uX)` of `Y² = X(X² - 2cX + c² - 4d)`, where `X = 2u² + c + 2v`. -/
theorem twoIsogenyForm_equation_of_sq_eq {u v : K} (hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d) :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Equation (2 * u ^ 2 + c + 2 * v)
      (-2 * u * (2 * u ^ 2 + c + 2 * v)) := by
  rw [twoIsogenyForm_equation_iff]
  linear_combination (-4 * (2 * u ^ 2 + c + 2 * v)) * hv

/-- If `v² = u⁴ + cu² + d` and `c² - 4d ≠ 0`, then `2u² + c + 2v ≠ 0`. -/
theorem add_add_ne_zero_of_sq_eq {u v : K} (hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d)
    (hD : c ^ 2 - 4 * d ≠ 0) : 2 * u ^ 2 + c + 2 * v ≠ 0 := fun h ↦
  hD (by linear_combination (2 * u ^ 2 + c - 2 * v) * h + 4 * hv)

/-- If `d = s²`, then `(c + 2s, 0)` lies on `Y² = X(X² - 2cX + c² - 4d)`. -/
theorem twoIsogenyForm_equation_of_eq_mul_self {s : K} (hs : d = s * s) :
    (twoIsogenyForm (-2 * c) (c ^ 2 - 4 * d)).toAffine.Equation (c + 2 * s) 0 := by
  rw [twoIsogenyForm_equation_iff]
  linear_combination (4 * (c + 2 * s)) * hs

variable [DecidableEq K]

variable (c d) in
/-- The map `φ′ : E′(K) → E(K)` from `E′ : Y² = X(X² - 2cX + c² - 4d)` to the elliptic curve
`E : y² = x(x² + cx + d)`. It sends `O` and `(0, 0)` to `O`, and `(X, Y)` with `X ≠ 0` to
`(Y² / (4X²), Y(c² - 4d - X²) / (8X²))`. -/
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
    IsSquare ((twoIsogenyForm c d).twoDescentUnit twoIsogenyForm_nonsingular_zero
      twoIsogenyForm_evalEval_polynomialY_zero (twoIsogenyDualMap c d Q)) := by
  obtain ⟨h2, -, -⟩ := twoIsogenyForm_isElliptic_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  rcases Q with _ | ⟨X, Y, h⟩
  · rw [← Affine.Point.zero_def, twoIsogenyDualMap_zero, twoDescentUnit_zero]
    exact IsSquare.one
  by_cases hX : X = 0
  · simp [twoIsogenyDualMap_some_of_eq h hX]
  rw [twoIsogenyDualMap_some_of_ne h hX, ← Units.isSquare_coe_iff]
  by_cases hY : Y = 0
  · rw [coe_twoDescentUnit_some_of_eq _ _ _ _ (by simp [hY]),
      twoIsogenyForm_neg_evalEval_polynomialX_zero]
    have hq : X ^ 2 + -2 * c * X + (c ^ 2 - 4 * d) = 0 := by
      have := (twoIsogenyForm_equation_iff _ _ _ _).1 h.1
      rw [hY] at this
      exact (mul_eq_zero.1 (by linear_combination -this)).resolve_left hX
    refine ⟨(X - c) / 2, ?_⟩
    field_simp
    linear_combination -hq
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _
    (pow_ne_zero 2 (div_ne_zero hY (mul_ne_zero h2 hX))), sub_zero]
  exact ⟨Y / (2 * X), sq _⟩

/-- If `d = s²`, then `(0, 0)` is the image under `φ′` of the point `(c + 2s, 0)`. -/
theorem some_zero_mem_range_twoIsogenyDualMap {s : K} (hs : d = s * s)
    (h : (twoIsogenyForm c d).toAffine.Nonsingular 0 0) :
    .some 0 0 h ∈ Set.range (twoIsogenyDualMap c d) := by
  obtain ⟨-, -, hD⟩ := twoIsogenyForm_isElliptic_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  have hX : c + 2 * s ≠ 0 := fun h0 ↦ hD (by linear_combination (c - 2 * s) * h0 - 4 * hs)
  refine ⟨.some _ _ (Affine.equation_iff_nonsingular.1
    (twoIsogenyForm_equation_of_eq_mul_self hs)), ?_⟩
  rw [twoIsogenyDualMap_some_of_ne _ hX]
  simp

/-- If `v² = u⁴ + cu² + d`, then `(u², uv)` is the image under `φ′` of the point `(X, -2uX)`,
where `X = 2u² + c + 2v`. -/
theorem some_mul_self_mem_range_twoIsogenyDualMap {u v : K} (hv : v ^ 2 = u ^ 4 + c * u ^ 2 + d)
    (h : (twoIsogenyForm c d).toAffine.Nonsingular (u * u) (u * v)) :
    .some (u * u) (u * v) h ∈ Set.range (twoIsogenyDualMap c d) := by
  obtain ⟨h2, -, hD⟩ := twoIsogenyForm_isElliptic_iff.1 ‹(twoIsogenyForm c d).IsElliptic›
  have hX := add_add_ne_zero_of_sq_eq hv hD
  refine ⟨.some _ _ (Affine.equation_iff_nonsingular.1 (twoIsogenyForm_equation_of_sq_eq hv)), ?_⟩
  rw [twoIsogenyDualMap_some_of_ne _ hX, Affine.Point.some.injEq]
  constructor
  · field_simp
  · rw [div_eq_iff (mul_ne_zero h2 (pow_ne_zero 2 (mul_ne_zero h2 hX)))]
    linear_combination (-8 * u * (2 * u ^ 2 + c + 2 * v)) * hv

/-- If the `2`-descent map at `(0, 0)` takes a square value at `P`, then `P` is in the image of
`φ′`. -/
theorem mem_range_twoIsogenyDualMap_of_isSquare {P : (twoIsogenyForm c d).toAffine.Point}
    (hP : IsSquare ((twoIsogenyForm c d).twoDescentUnit twoIsogenyForm_nonsingular_zero
      twoIsogenyForm_evalEval_polynomialY_zero P)) :
    P ∈ Set.range (twoIsogenyDualMap c d) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, twoIsogenyDualMap_zero c d⟩
  have he := (twoIsogenyForm_equation_iff _ _ _ _).1 h.1
  rw [← Units.isSquare_coe_iff] at hP
  by_cases hx : x = 0
  · rw [coe_twoDescentUnit_some_of_eq _ _ _ _ hx,
      twoIsogenyForm_neg_evalEval_polynomialX_zero] at hP
    obtain ⟨s, hs⟩ := hP
    subst hx
    obtain rfl : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination he)
    exact some_zero_mem_range_twoIsogenyDualMap hs h
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ hx, sub_zero] at hP
  obtain ⟨u, rfl⟩ := hP
  have hu : u ≠ 0 := fun h0 ↦ hx (by rw [h0, mul_zero])
  obtain ⟨v, rfl⟩ : ∃ v, y = u * v := ⟨y / u, by field_simp⟩
  exact some_mul_self_mem_range_twoIsogenyDualMap
    (mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination he)) h

/-- **The kernel of the descent map of a two-isogeny.** For the elliptic curve
`E : y² = x(x² + cx + d)`, the `2`-descent map `α` at `(0, 0)` (with `α(O) = 1`, `α(0, 0) = d`
and `α(x, y) = x` for `x ≠ 0`) takes a square value at `P` exactly when `P` is in the image of
`φ′ : E′(K) → E(K)`, where `E′ : Y² = X(X² - 2cX + c² - 4d)`. -/
theorem isSquare_twoDescentUnit_iff_mem_range (P : (twoIsogenyForm c d).toAffine.Point) :
    IsSquare ((twoIsogenyForm c d).twoDescentUnit twoIsogenyForm_nonsingular_zero
      twoIsogenyForm_evalEval_polynomialY_zero P) ↔ P ∈ Set.range (twoIsogenyDualMap c d) := by
  refine ⟨mem_range_twoIsogenyDualMap_of_isSquare, ?_⟩
  rintro ⟨Q, rfl⟩
  exact isSquare_twoDescentUnit_twoIsogenyDualMap Q

end Field

end WeierstrassCurve
