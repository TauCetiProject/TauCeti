/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

/-!
# Tate normal form

For `a b : R`, the Weierstrass curve in **Tate normal form** is

`Y² + aXY + bY = X³ + bX²`,

that is, `a₁ = a`, `a₂ = a₃ = b` and `a₄ = a₆ = 0` (`WeierstrassCurve.tateNormalForm`). The point
`(0, 0)` lies on it. Its discriminant is
`b³ (a³ - a⁴ - 8a²b + 36ab - 16b² - 27b)`, so `b` is a unit whenever the curve is elliptic.

Let `W` be a Weierstrass curve over a commutative ring `R` and `(x, y)` a point of `W` with
coordinates in `R`. Suppose that the `2`-division polynomial `ψ₂ = 2Y + a₁X + a₃` is a unit at
`(x, y)` and that the `3`-division polynomial `Ψ₃` is a unit at `x`. For an elliptic curve over a
field these say that the point `(x, y)` is killed neither by `2` nor by `3`; over a ring they say
this at every point of `Spec R`. Then exactly one change of variables carries `W` to Tate
normal form and `(x, y)` to `(0, 0)`
(`WeierstrassCurve.existsUnique_variableChange_tateNormalForm`).
It is `WeierstrassCurve.toTateNormalForm`, given by

`u = ψ₂³ / Ψ₃,  r = x,  s = (a₄ + 2a₂x - a₁y + 3x²) / ψ₂,  t = y`,

and the resulting curve has `b = Ψ₃³ / ψ₂⁸`. No hypothesis on `R` is needed. The translation
`(r, t) = (x, y)` moves the point to the origin, `s` makes the tangent line there horizontal
(`a₄ = 0`), and `u` makes `a₂ = a₃`. The identity behind the last step is
`(C • W).b₈ = u⁻⁸ Ψ₃(r)` (`WeierstrassCurve.variableChange_b₈_eq_eval_Ψ₃`): once `a₄ = a₆ = 0`,
the invariant `b₈` is `a₂a₃²`. For an elliptic `W` the two unit conditions are also necessary
(`WeierstrassCurve.exists_variableChange_tateNormalForm_iff`). The construction commutes with base
change (`WeierstrassCurve.toTateNormalForm_map`).

Finally, `WeierstrassCurve.UniversalTate.curve` is the Tate normal form with indeterminate
coefficients over `ℤ[A, B][Δ⁻¹]`. It is elliptic, and every elliptic Tate normal form over a
commutative ring is its base change along exactly one ring homomorphism
(`WeierstrassCurve.UniversalTate.map_lift`, `WeierstrassCurve.UniversalTate.eq_lift`), naturally in
the base ring (`WeierstrassCurve.UniversalTate.comp_lift`). Specialising to `a = 1` gives the
one-parameter family `Y² + XY + bY = X³ + bX²` with discriminant `b⁴(1 - 16b)`
(`WeierstrassCurve.tateNormalForm_one_Δ`), whose universal parameter ring
`ℤ[B, (B(1 - 16B))⁻¹]` (`WeierstrassCurve.UniversalGammaOneFour.Ring`) is standard smooth of
relative dimension `1` over `ℤ`
(`WeierstrassCurve.UniversalGammaOneFour.isStandardSmoothOfRelativeDimension`).

## Main definitions

* `WeierstrassCurve.tateNormalForm a b`: the curve `Y² + aXY + bY = X³ + bX²`.
* `WeierstrassCurve.toTateNormalForm`: the change of variables to Tate normal form centred at a
  point where `ψ₂` and `Ψ₃` are units.
* `WeierstrassCurve.UniversalTate.Ring`, `WeierstrassCurve.UniversalTate.curve`: the ring
  `ℤ[A, B][Δ⁻¹]` and the universal elliptic Tate normal form over it.
* `WeierstrassCurve.UniversalTate.lift`: the classifying homomorphism `ℤ[A, B][Δ⁻¹] →+* R` of an
  elliptic Tate normal form over `R`.
* `WeierstrassCurve.UniversalTate.curveULift`: the universal elliptic Tate normal form over the copy
  `ULift.{u} ℤ[A, B][Δ⁻¹]` of `ℤ[A, B][Δ⁻¹]` in `Type u`, over which it is read in schemes of
  universe `u`.
* `WeierstrassCurve.UniversalGammaOneFour.Ring`, `WeierstrassCurve.UniversalGammaOneFour.curve`:
  the ring `ℤ[B, (B(1 - 16B))⁻¹]` and the universal elliptic Tate normal form with `a = 1`.

## Main results

* `WeierstrassCurve.tateNormalForm_Δ`: the discriminant of the Tate normal form.
* `WeierstrassCurve.tateNormalForm_one_Δ`, `WeierstrassCurve.isUnit_tateNormalForm_one_Δ_iff`: the
  discriminant `b⁴(1 - 16b)` and ellipticity criterion for the `a = 1` specialization.
* `WeierstrassCurve.tateNormalForm_one_c₄`: its invariant `c₄ = 16b² - 16b + 1`.
* `TauCeti.exists_rs_of_ne_zero`: Reichert's coordinates `(r, s)`, with `a = 1 + s - rs` and
  `b = rs - r²s`, of a Tate normal form with `1 - a ≠ 0` and `b + (1 - a) ≠ 0`.
* `TauCeti.tateNormalForm_Δ_rs`, `TauCeti.ne_of_nonsingular_tateNormalForm_rs`,
  `TauCeti.nonsingular_tateNormalForm_rs_iff`: the discriminant in Reichert's coordinates, and the
  conditions `r, s ≠ 0`, `r ≠ 1` for `(0, 0)` to be nonsingular (sufficient over a domain).
* `WeierstrassCurve.equation_tateNormalForm_neg_mul_sub_one`,
  `WeierstrassCurve.evalEval_ψ₂_tateNormalForm_neg_mul_sub_one`: the point `(-b, b(a - 1))` lies on
  the Tate normal form and has `ψ₂(-b, b(a - 1)) = b(a - 1)`.
* `WeierstrassCurve.toTateNormalForm_smul`: the change of variables produces a Tate normal form,
  with explicit coefficients.
* `WeierstrassCurve.eq_toTateNormalForm`: it is the only change of variables doing so that sends
  `(x, y)` to `(0, 0)`.
* `WeierstrassCurve.existsUnique_variableChange_tateNormalForm`: existence and uniqueness together.
* `WeierstrassCurve.exists_variableChange_tateNormalForm_iff`: for elliptic `W`, such a change of
  variables exists exactly when `(x, y)` lies on `W` and `ψ₂` and `Ψ₃` are units there.
* The instance `Algebra.Smooth ℤ WeierstrassCurve.UniversalTate.Ring`: the ring `ℤ[A, B][Δ⁻¹]` is
  smooth over `ℤ`.
* `WeierstrassCurve.UniversalGammaOneFour.isStandardSmoothOfRelativeDimension`: the ring
  `ℤ[B, (B(1 - 16B))⁻¹]` is standard smooth of relative dimension `1` over `ℤ`.

## Provenance

The `UniversalTate` namespace adapts the construction of the universal elliptic Weierstrass curve in
`TauCeti/AlgebraicGeometry/EllipticCurve/Universal.lean` to two coefficients: `UniversalTate.Ring`
is `Localization.Away` of the discriminant as `Universal.EllipticRing` is, `UniversalTate.curve` is
the base change of the polynomial curve as `Universal.ellipticCurve` is, `Ring.ringHom_ext` follows
`Universal.EllipticRing.ringHom_ext`, and `lift`, `lift_comp_algebraMap`, `lift_algebraMap`,
`map_lift`, `comp_lift` and `eq_lift` follow the classifying homomorphism `specializeElliptic` and
its lemmas `specializeElliptic_comp_algebraMap`, `specializeElliptic_algebraMap`,
`map_specializeElliptic`, `specializeElliptic_map` and `specializeElliptic_map_ellipticCurve`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 8.13, where the
  normal form is written `y² + (1 - c)xy - by = x³ - bx²`; it is the present one with
  `a = 1 - c` and `b` replaced by `-b`.
* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237, Table 3 (`X₁(4)`).
* M. A. Reichert, *Explicit determination of nontrivial torsion structures of elliptic curves over
  quadratic number fields*, Math. Comp. 46 (1986), 637–658 (the coordinates `(r, s)`).
* D. Loeffler, *Modular Curves*, lecture notes, §3.3.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-! ### The Tate normal form -/

/-- The Weierstrass curve `Y² + aXY + bY = X³ + bX²` in **Tate normal form**:
`a₁ = a`, `a₂ = a₃ = b` and `a₄ = a₆ = 0`. -/
def tateNormalForm (a b : R) : WeierstrassCurve R where
  a₁ := a
  a₂ := b
  a₃ := b
  a₄ := 0
  a₆ := 0

variable (a b : R)

@[simp] theorem tateNormalForm_a₁ : (tateNormalForm a b).a₁ = a := (rfl)
@[simp] theorem tateNormalForm_a₂ : (tateNormalForm a b).a₂ = b := (rfl)
@[simp] theorem tateNormalForm_a₃ : (tateNormalForm a b).a₃ = b := (rfl)
@[simp] theorem tateNormalForm_a₄ : (tateNormalForm a b).a₄ = 0 := (rfl)
@[simp] theorem tateNormalForm_a₆ : (tateNormalForm a b).a₆ = 0 := (rfl)

@[simp]
theorem tateNormalForm_b₂ : (tateNormalForm a b).b₂ = a ^ 2 + 4 * b := by
  simp [b₂, sq]

@[simp]
theorem tateNormalForm_b₄ : (tateNormalForm a b).b₄ = a * b := by
  simp [b₄]

@[simp]
theorem tateNormalForm_b₆ : (tateNormalForm a b).b₆ = b ^ 2 := by
  simp [b₆, sq]

@[simp]
theorem tateNormalForm_b₈ : (tateNormalForm a b).b₈ = b ^ 3 := by
  simp only [b₈, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
    tateNormalForm_a₆]
  ring

/-- The discriminant of the Tate normal form `Y² + aXY + bY = X³ + bX²`. -/
theorem tateNormalForm_Δ :
    (tateNormalForm a b).Δ =
      b ^ 3 * (a ^ 3 - a ^ 4 - 8 * a ^ 2 * b + 36 * a * b - 16 * b ^ 2 - 27 * b) := by
  rw [Δ, tateNormalForm_b₂, tateNormalForm_b₄, tateNormalForm_b₆, tateNormalForm_b₈]
  ring

/-- If the Tate normal form `Y² + aXY + bY = X³ + bX²` is elliptic, then `b` is a unit. -/
theorem isUnit_of_isUnit_tateNormalForm_Δ {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    IsUnit b := by
  rw [tateNormalForm_Δ] at h
  exact (isUnit_pow_iff three_ne_zero).mp (isUnit_of_mul_isUnit_left h)

/-- The discriminant of the specialized Tate normal form `Y² + XY + bY = X³ + bX²` is
`b⁴(1 - 16b)`. -/
theorem tateNormalForm_one_Δ (b : R) :
    (tateNormalForm 1 b).Δ = b ^ 4 * (1 - 16 * b) := by
  rw [tateNormalForm_Δ]
  ring

/-- The invariant `c₄` of the specialized Tate normal form `Y² + XY + bY = X³ + bX²` is
`16b² - 16b + 1`. -/
@[simp]
theorem tateNormalForm_one_c₄ (b : R) : (tateNormalForm 1 b).c₄ = 16 * b ^ 2 - 16 * b + 1 := by
  simp only [c₄, b₂, b₄, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃,
    tateNormalForm_a₄]
  ring

/-- The specialized Tate normal form `Y² + XY + bY = X³ + bX²` is elliptic if and only if
`b(1 - 16b)` is a unit. -/
theorem isUnit_tateNormalForm_one_Δ_iff {b : R} :
    IsUnit (tateNormalForm 1 b).Δ ↔ IsUnit (b * (1 - 16 * b)) := by
  rw [tateNormalForm_one_Δ, IsUnit.mul_iff, IsUnit.mul_iff, isUnit_pow_iff four_ne_zero]

/-- The point `(0, 0)` lies on the Tate normal form. -/
theorem equation_tateNormalForm_zero : (tateNormalForm a b).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (tateNormalForm_a₆ a b)

/-- The point `(-b, b(a - 1))` lies on the Tate normal form `Y² + aXY + bY = X³ + bX²`. -/
theorem equation_tateNormalForm_neg_mul_sub_one :
    (tateNormalForm a b).toAffine.Equation (-b) (b * (a - 1)) := by
  rw [Affine.equation_iff]
  simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
    tateNormalForm_a₆]
  ring

/-- The point `(0, 0)` of the Tate normal form is nonsingular when `b ≠ 0`. -/
theorem nonsingular_tateNormalForm_zero {b : R} (hb : b ≠ 0) :
    (tateNormalForm a b).toAffine.Nonsingular 0 0 :=
  ⟨equation_tateNormalForm_zero a b, Or.inr (by simpa [Affine.evalEval_polynomialY] using hb)⟩

/-- The Tate normal form commutes with base change. -/
@[simp]
theorem map_tateNormalForm {A : Type*} [CommRing A] (φ : R →+* A) :
    (tateNormalForm a b).map φ = tateNormalForm (φ a) (φ b) := by
  ext <;> simp

/-! ### Changes of variables to Tate normal form -/

variable (W : WeierstrassCurve R)

/-- On the Tate normal form, the `2`-division polynomial `ψ₂` takes the value `b` at `(0, 0)`. -/
@[simp]
theorem evalEval_ψ₂_tateNormalForm_zero : (tateNormalForm a b).ψ₂.evalEval 0 0 = b := by
  simp [ψ₂]

/-- On the Tate normal form `Y² + aXY + bY = X³ + bX²`, the `2`-division polynomial `ψ₂` takes the
value `b(a - 1)` at `(-b, b(a - 1))`. -/
@[simp]
theorem evalEval_ψ₂_tateNormalForm_neg_mul_sub_one :
    (tateNormalForm a b).ψ₂.evalEval (-b) (b * (a - 1)) = b * (a - 1) := by
  simp only [ψ₂, Affine.evalEval_polynomialY, tateNormalForm_a₁, tateNormalForm_a₃]
  ring

/-- On the Tate normal form, the `3`-division polynomial `Ψ₃` takes the value `b³` at `0`. -/
@[simp]
theorem eval_Ψ₃_tateNormalForm_zero : (tateNormalForm a b).Ψ₃.eval 0 = b ^ 3 := by
  simp [eval_Ψ₃]

variable {W} {x y : R}

variable (hψ₂ : IsUnit (W.ψ₂.evalEval x y)) (hΨ₃ : IsUnit (W.Ψ₃.eval x))

/-- The **change of variables to Tate normal form** centred at a point `(x, y)` at which the
`2`-division polynomial `ψ₂` and the `3`-division polynomial `Ψ₃` are units:
`u = ψ₂³ / Ψ₃`, `r = x`, `s = (a₄ + 2a₂x - a₁y + 3x²) / ψ₂` and `t = y`. When `(x, y)` lies on
`W`, it carries `W` to Tate normal form (`toTateNormalForm_smul`) and `(x, y)` to `(0, 0)`, and it
is the only change of variables doing both (`eq_toTateNormalForm`). -/
noncomputable def toTateNormalForm : VariableChange R where
  u := (hΨ₃.unit * hψ₂.unit⁻¹ ^ 3)⁻¹
  r := x
  s := (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * ↑hψ₂.unit⁻¹
  t := y

@[simp]
theorem toTateNormalForm_u : (toTateNormalForm hψ₂ hΨ₃).u = (hΨ₃.unit * hψ₂.unit⁻¹ ^ 3)⁻¹ :=
  (rfl)

@[simp] theorem toTateNormalForm_r : (toTateNormalForm hψ₂ hΨ₃).r = x := (rfl)

@[simp]
theorem toTateNormalForm_s : (toTateNormalForm hψ₂ hΨ₃).s =
    (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * ↑hψ₂.unit⁻¹ :=
  (rfl)

@[simp] theorem toTateNormalForm_t : (toTateNormalForm hψ₂ hΨ₃).t = y := (rfl)

/-- **Existence of Tate normal form.** If `(x, y)` lies on `W`, and `ψ₂` and `Ψ₃` are units there,
then `toTateNormalForm` carries `W` to the Tate normal form with `a = (Ψ₃ / ψ₂³)(a₁ + 2s)` and
`b = Ψ₃³ / ψ₂⁸`. -/
theorem toTateNormalForm_smul (h : W.toAffine.Equation x y) :
    toTateNormalForm hψ₂ hΨ₃ • W =
      tateNormalForm (W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3 * (W.a₁ + 2 * (toTateNormalForm hψ₂ hΨ₃).s))
        (W.Ψ₃.eval x ^ 3 * ↑hψ₂.unit⁻¹ ^ 8) := by
  have hψ : (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ = 1 := by
    rw [← Affine.evalEval_polynomialY, ← ψ₂]
    exact hψ₂.mul_val_inv
  have hs : (toTateNormalForm hψ₂ hΨ₃).s * (2 * y + W.a₁ * x + W.a₃) =
      W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2 := by
    rw [toTateNormalForm_s]
    linear_combination (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * hψ
  have hm := a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h hs
  have hu : (↑(toTateNormalForm hψ₂ hΨ₃).u⁻¹ : R) = W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3 := by
    simp
  rw [Affine.equation_iff] at h
  ext
  · rw [variableChange_a₁, hu, tateNormalForm_a₁]
  · -- `u⁻²m = (Ψ₃/ψ₂³)²m` equals `Ψ₃³/ψ₂⁸` because `mψ₂² = Ψ₃` (`hm`)
    rw [variableChange_a₂, hu, tateNormalForm_a₂, toTateNormalForm_r]
    linear_combination (-W.Ψ₃.eval x ^ 2 * ↑hψ₂.unit⁻¹ ^ 6 *
      (W.a₂ - (toTateNormalForm hψ₂ hΨ₃).s * W.a₁ + 3 * x - (toTateNormalForm hψ₂ hΨ₃).s ^ 2) *
      (1 + (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹)) * hψ +
      W.Ψ₃.eval x ^ 2 * ↑hψ₂.unit⁻¹ ^ 8 * hm
  · rw [variableChange_a₃, hu, tateNormalForm_a₃, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination W.Ψ₃.eval x ^ 3 * ↑hψ₂.unit⁻¹ ^ 8 * hψ
  · rw [variableChange_a₄, hu, tateNormalForm_a₄, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination -(W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3) ^ 4 * hs
  · rw [variableChange_a₆, hu, tateNormalForm_a₆, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination -(W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3) ^ 6 * h

/-- **Uniqueness of Tate normal form.** A change of variables carrying `W` to a Tate normal form
and `(x, y)` to `(0, 0)` (that is, with `r = x` and `t = y`) is `toTateNormalForm`. -/
theorem eq_toTateNormalForm {C : VariableChange R} (hr : C.r = x) (ht : C.t = y) {a b : R}
    (hC : C • W = tateNormalForm a b) : C = toTateNormalForm hψ₂ hΨ₃ := by
  have h₂ : (C • W).a₂ = (C • W).a₃ := by simp [hC]
  have h₄ : (C • W).a₄ = 0 := by simp [hC]
  have h₆ : (C • W).a₆ = 0 := by simp [hC]
  have hw : IsUnit (↑C.u⁻¹ : R) := Units.isUnit _
  rw [variableChange_a₂, variableChange_a₃, hr, ht] at h₂
  rw [variableChange_a₄, hr, ht, (hw.pow 4).mul_right_eq_zero] at h₄
  rw [variableChange_a₆, hr, ht, (hw.pow 6).mul_right_eq_zero] at h₆
  have h : W.toAffine.Equation x y := by
    rw [Affine.equation_iff]
    linear_combination -h₆
  have hs : C.s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2 := by
    linear_combination -h₄
  have hψ : (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ = 1 := by
    rw [← Affine.evalEval_polynomialY, ← ψ₂]
    exact hψ₂.mul_val_inv
  -- cancelling `u⁻²` in `u⁻² m = u⁻³ ψ₂` gives `m = u⁻¹ ψ₂`, hence `Ψ₃ = m ψ₂² = u⁻¹ ψ₂³`
  have hmw : W.a₂ - C.s * W.a₁ + 3 * x - C.s ^ 2 = ↑C.u⁻¹ * (2 * y + W.a₁ * x + W.a₃) :=
    (hw.pow 2).mul_left_cancel (by linear_combination h₂)
  have hΨ : W.Ψ₃.eval x = ↑C.u⁻¹ * (2 * y + W.a₁ * x + W.a₃) ^ 3 := by
    rw [← a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h hs, hmw]
    ring
  ext : 1
  · -- `u (Ψ₃/ψ₂³) = 1`, using `Ψ₃ = u⁻¹ψ₂³` (`hΨ`)
    rw [toTateNormalForm_u, eq_inv_iff_mul_eq_one, Units.ext_iff]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    linear_combination (2 * y + W.a₁ * x + W.a₃) ^ 3 * ↑hψ₂.unit⁻¹ ^ 3 * C.u.inv_mul +
      ↑C.u * ↑hψ₂.unit⁻¹ ^ 3 * hΨ + ((2 * y + W.a₁ * x + W.a₃) ^ 2 * ↑hψ₂.unit⁻¹ ^ 2 +
        (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ + 1) * hψ
  · rw [toTateNormalForm_r, hr]
  · rw [toTateNormalForm_s, ← hs]
    linear_combination -C.s * hψ
  · rw [toTateNormalForm_t, ht]

include hψ₂ hΨ₃ in
/-- **Tate normal form.** If `(x, y)` lies on `W`, and the `2`- and `3`-division polynomials `ψ₂`
and `Ψ₃` are units there, then exactly one change of variables carries `W` to a Tate normal form
`Y² + aXY + bY = X³ + bX²` and `(x, y)` to `(0, 0)`. -/
theorem existsUnique_variableChange_tateNormalForm (h : W.toAffine.Equation x y) :
    ∃! C : VariableChange R, C.r = x ∧ C.t = y ∧ ∃ a b : R, C • W = tateNormalForm a b :=
  ⟨toTateNormalForm hψ₂ hΨ₃,
    ⟨toTateNormalForm_r .., toTateNormalForm_t .., _, _, toTateNormalForm_smul hψ₂ hΨ₃ h⟩,
    fun _ ⟨hr, ht, _, _, hC⟩ ↦ eq_toTateNormalForm hψ₂ hΨ₃ hr ht hC⟩

/-- For an elliptic `W`, a change of variables carrying `W` to a Tate normal form and `(x, y)` to
`(0, 0)` exists exactly when `(x, y)` lies on `W` and the `2`- and `3`-division polynomials `ψ₂`
and `Ψ₃` are units there. -/
theorem exists_variableChange_tateNormalForm_iff [W.IsElliptic] :
    (∃ C : VariableChange R, C.r = x ∧ C.t = y ∧ ∃ a b : R, C • W = tateNormalForm a b) ↔
      W.toAffine.Equation x y ∧ IsUnit (W.ψ₂.evalEval x y) ∧ IsUnit (W.Ψ₃.eval x) := by
  refine ⟨fun ⟨C, hr, ht, a, b, hC⟩ ↦ ?_, fun ⟨h, hψ₂, hΨ₃⟩ ↦
    (existsUnique_variableChange_tateNormalForm hψ₂ hΨ₃ h).exists⟩
  have hb : IsUnit b := isUnit_of_isUnit_tateNormalForm_Δ (hC ▸ (C • W).isUnit_Δ)
  have h₃ : (C • W).a₃ = b := by simp [hC]
  have h₆ : (C • W).a₆ = 0 := by simp [hC]
  have h₈ : (C • W).b₈ = b ^ 3 := by simp [hC]
  have hw : IsUnit (↑C.u⁻¹ : R) := Units.isUnit _
  rw [variableChange_a₃, hr, ht] at h₃
  rw [variableChange_a₆, hr, ht, (hw.pow 6).mul_right_eq_zero] at h₆
  rw [variableChange_b₈_eq_eval_Ψ₃, hr] at h₈
  refine ⟨?_, ?_, isUnit_of_mul_isUnit_right (h₈ ▸ hb.pow 3)⟩
  · rw [Affine.equation_iff]
    linear_combination -h₆
  · -- `h₃` gives `u⁻³ (a₃ + x a₁ + 2y) = b`, a unit; the factor is `ψ₂(x, y)` up to reordering
    rw [ψ₂, Affine.evalEval_polynomialY]
    convert isUnit_of_mul_isUnit_right (h₃ ▸ hb) using 1
    ring

/-- **Tate normal form commutes with base change.** The image of `toTateNormalForm` under a ring
homomorphism `φ` is the change of variables to Tate normal form of `W.map φ` at `(φ x, φ y)`, where
`ψ₂` and `Ψ₃` are again units since they are the images under `φ` of their values on `W`. -/
theorem toTateNormalForm_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (toTateNormalForm hψ₂ hΨ₃).map φ =
      toTateNormalForm (W := W.map φ) (x := φ x) (y := φ y)
        (by rw [map_ψ₂, Polynomial.map_mapRingHom_evalEval]; exact hψ₂.map φ)
        (by rw [map_Ψ₃, Polynomial.eval_map_apply]; exact hΨ₃.map φ) := by
  generalize_proofs hψ₂' hΨ₃'
  have e₂ : Units.map φ hψ₂.unit = hψ₂'.unit :=
    Units.ext <| by simp [map_ψ₂, Polynomial.map_mapRingHom_evalEval]
  have e₃ : Units.map φ hΨ₃.unit = hΨ₃'.unit := Units.ext <| by simp [map_Ψ₃]
  ext : 1
  · simp only [VariableChange.map, toTateNormalForm_u, map_inv, map_mul, map_pow, e₂, e₃]
  · rfl
  · simp only [VariableChange.map, toTateNormalForm_s, ← e₂, Units.coe_map_inv,
      MonoidHom.coe_ofClass, map_add, map_sub, map_mul, map_pow, map_ofNat, map_a₁, map_a₂, map_a₄]
  · rfl

/-! ### The universal Tate normal form over `ℤ[A, B][Δ⁻¹]` -/

namespace UniversalTate

open MvPolynomial (X)

/-- The Tate normal form `Y² + AXY + BY = X³ + BX²` over the polynomial ring `ℤ[A, B]`, with the
indeterminates `A = X 0` and `B = X 1` as coefficients. -/
noncomputable abbrev polyCurve : WeierstrassCurve (MvPolynomial (Fin 2) ℤ) :=
  tateNormalForm (X 0) (X 1)

/-- The ring `ℤ[A, B][Δ⁻¹]`: the polynomial ring `ℤ[A, B]` localised away from the discriminant of
the Tate normal form with coefficients `A` and `B`. -/
abbrev Ring : Type := Localization.Away polyCurve.Δ

/-- The ring `ℤ[A, B][Δ⁻¹]` is standard smooth of relative dimension `2` over `ℤ`: it is a
localization of a polynomial ring in two variables. -/
instance isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℤ Ring :=
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 2) ℤ) Ring :=
    .localization_away polyCurve.Δ
  .trans 2 0 ℤ (MvPolynomial (Fin 2) ℤ) Ring

/-- The ring `ℤ[A, B][Δ⁻¹]` is smooth over `ℤ`: it is a localisation of a polynomial ring in two
variables. -/
instance : Algebra.Smooth ℤ Ring :=
  haveI : Algebra.Smooth ℤ (MvPolynomial (Fin 2) ℤ) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth (MvPolynomial (Fin 2) ℤ) Ring :=
    Algebra.Smooth.of_isLocalization_Away polyCurve.Δ
  Algebra.Smooth.comp ℤ (MvPolynomial (Fin 2) ℤ) Ring

/-- The **universal elliptic Tate normal form**, over `ℤ[A, B][Δ⁻¹]`. Every elliptic Tate normal
form over a commutative ring is its base change along exactly one ring homomorphism (`map_lift`,
`eq_lift`). -/
noncomputable abbrev curve : WeierstrassCurve Ring :=
  polyCurve.baseChange Ring

/-- The coefficient `a₁` of the universal Tate normal form over `ℤ[A, B][Δ⁻¹]` is `A`. -/
theorem curve_a₁ : curve.a₁ = algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0) :=
  (rfl)

/-- The coefficient `a₃` of the universal Tate normal form over `ℤ[A, B][Δ⁻¹]` is `B`. -/
theorem curve_a₃ : curve.a₃ = algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1) :=
  (rfl)

/-- The universal Tate normal form is an elliptic curve. -/
instance : curve.IsElliptic where
  isUnit := by
    simpa only [baseChange, map_Δ] using IsLocalization.Away.algebraMap_isUnit polyCurve.Δ

/-- Two ring homomorphisms out of `ℤ[A, B][Δ⁻¹]` are equal as soon as they agree on the images of
the indeterminates `A` and `B`. -/
-- `high`, as for Mathlib's `Localization.algHom_ext`, so that `ext` tries this lemma before
-- `RingHom.ext`.
@[ext high]
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S}
    (h₀ : f (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)) =
      g (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)))
    (h₁ : f (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)) =
      g (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1))) : f = g :=
  IsLocalization.ringHom_ext (.powers polyCurve.Δ) <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) <| Fin.forall_fin_two.mpr
      ⟨by simpa only [RingHom.comp_apply] using h₀, by simpa only [RingHom.comp_apply] using h₁⟩

variable {a b}

/-- Substituting `a` and `b` for the indeterminates turns `polyCurve` into the Tate normal form
`Y² + aXY + bY = X³ + bX²`. -/
theorem map_polyCurve (a b : R) :
    polyCurve.map (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]) = tateNormalForm a b := by
  simp [polyCurve]

/-- The **classifying homomorphism** `ℤ[A, B][Δ⁻¹] →+* R` of an elliptic Tate normal form
`Y² + aXY + bY = X³ + bX²` over `R`, sending `A` to `a` and `B` to `b`. -/
noncomputable def lift (h : IsUnit (tateNormalForm a b).Δ) : Ring →+* R :=
  IsLocalization.Away.lift polyCurve.Δ
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]) <| by
    rwa [← map_Δ, map_polyCurve]

/-- Restricted to the polynomial ring `ℤ[A, B]`, the classifying homomorphism substitutes `a` and
`b` for the indeterminates. Use this shape when composing ring maps and `lift_algebraMap` when
rewriting underneath an application. -/
theorem lift_comp_algebraMap (h : IsUnit (tateNormalForm a b).Δ) :
    (lift h).comp (algebraMap (MvPolynomial (Fin 2) ℤ) Ring) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b] :=
  IsLocalization.Away.lift_comp ..

/-- The pointwise form of `lift_comp_algebraMap`. -/
theorem lift_algebraMap (h : IsUnit (tateNormalForm a b).Δ) (p : MvPolynomial (Fin 2) ℤ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring p) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b] p :=
  IsLocalization.Away.lift_eq ..

@[simp]
theorem lift_algebraMap_X_zero (h : IsUnit (tateNormalForm a b).Δ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)) = a := by
  simp [lift]

@[simp]
theorem lift_algebraMap_X_one (h : IsUnit (tateNormalForm a b).Δ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)) = b := by
  simp [lift]

/-- Every elliptic Tate normal form is the base change of the universal one along its classifying
homomorphism. -/
@[simp]
theorem map_lift (h : IsUnit (tateNormalForm a b).Δ) : curve.map (lift h) = tateNormalForm a b := by
  simp [baseChange]

/-- The base change of the universal Tate normal form over `ℤ[A, B][Δ⁻¹]` along a ring
homomorphism `φ` is the Tate normal form with the images of `A` and `B` as coefficients. -/
theorem map_curve {S : Type*} [CommRing S] (φ : Ring →+* S) :
    curve.map φ = tateNormalForm (φ (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)))
      (φ (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1))) := by
  simp [curve, polyCurve, baseChange]

/-- The classifying homomorphism is natural in the base ring: followed by a ring homomorphism
`φ : R →+* S`, the classifying homomorphism of `Y² + aXY + bY = X³ + bX²` is that of its base change
`Y² + φ(a)XY + φ(b)Y = X³ + φ(b)X²`, whose discriminant is the unit `φ(Δ)`. -/
theorem comp_lift {S : Type*} [CommRing S] (φ : R →+* S) (h : IsUnit (tateNormalForm a b).Δ) :
    φ.comp (lift h) = lift (a := φ a) (b := φ b)
      (by rw [← map_tateNormalForm, map_Δ]; exact h.map φ) := by
  ext <;> simp

/-- The classifying homomorphism is unique: a ring homomorphism out of `ℤ[A, B][Δ⁻¹]` along which
the universal Tate normal form becomes `Y² + aXY + bY = X³ + bX²` is `lift`. -/
theorem eq_lift (h : IsUnit (tateNormalForm a b).Δ) {f : Ring →+* R}
    (hf : curve.map f = tateNormalForm a b) : f = lift h := by
  have h₁ := congr_arg a₁ hf
  have h₃ := congr_arg a₃ hf
  simp only [baseChange, map_map, map_a₁, map_a₃, tateNormalForm_a₁, tateNormalForm_a₃] at h₁ h₃
  ext
  · simpa using h₁
  · simpa using h₃

universe u

/-- The universal elliptic Tate normal form `Y² + AXY + BY = X³ + BX²`, over the copy
`ULift.{u} ℤ[A, B][Δ⁻¹]` of its coefficient ring in `Type u`. -/
noncomputable def curveULift : WeierstrassCurve (ULift.{u} Ring) :=
  tateNormalForm (.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)))
    (.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)))

/-- The universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` is the base change of the one over
`ℤ[A, B][Δ⁻¹]` along the identification of the two rings. -/
theorem curveULift_eq :
    curveULift.{u} = curve.map (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom := by
  -- `ULift.ringEquiv.symm` is `ULift.up` by definition
  simp only [curve, polyCurve, baseChange, map_tateNormalForm]
  rfl

/-- The universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` is a Tate normal form. -/
theorem curveULift_eq_tateNormalForm :
    curveULift.{u} = tateNormalForm curveULift.a₁ curveULift.a₃ :=
  (rfl)

/-- The coefficient `a₁` of the universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` is that of
the one over `ℤ[A, B][Δ⁻¹]`. -/
@[simp]
theorem curveULift_a₁ : curveULift.{u}.a₁ = .up curve.a₁ :=
  (rfl)

/-- The coefficient `a₃` of the universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` is that of
the one over `ℤ[A, B][Δ⁻¹]`. -/
@[simp]
theorem curveULift_a₃ : curveULift.{u}.a₃ = .up curve.a₃ :=
  (rfl)

/-- The point `(0, 0)` lies on the universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]`. -/
theorem equation_curveULift_zero : curveULift.{u}.toAffine.Equation 0 0 := by
  rw [curveULift_eq_tateNormalForm]
  exact equation_tateNormalForm_zero _ _

/-- The base change of the universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` along a ring
homomorphism `φ` is the Tate normal form with the images of `A` and `B` as coefficients. -/
@[simp]
theorem map_curveULift {S : Type*} [CommRing S] (φ : ULift.{u} Ring →+* S) :
    curveULift.map φ = tateNormalForm (φ curveULift.a₁) (φ curveULift.a₃) := by
  simp [curveULift]

/-- The classifying homomorphism of an elliptic Tate normal form, on the universe-lifted
universal coefficient ring. -/
noncomputable def liftULift {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    ULift.{u} Ring →+* R :=
  (lift h).comp ULift.ringEquiv.toRingHom

/-- The lifted classifying homomorphism is the classifying homomorphism on the underlying element
of `ℤ[A, B][Δ⁻¹]`. -/
@[simp]
theorem liftULift_apply {a b : R} (h : IsUnit (tateNormalForm a b).Δ) (x : ULift.{u} Ring) :
    liftULift h x = lift h x.down :=
  (rfl)

/-- Specializing the universe-lifted universal curve gives the classified Tate normal form. -/
theorem map_liftULift {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    curveULift.map (liftULift h) = tateNormalForm a b := by
  simp

/-- The lifted classifying homomorphism sends the first coefficient to `a`. -/
theorem liftULift_algebraMap_X_zero {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    liftULift h (ULift.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)) : ULift.{u} Ring) = a :=
  by simp

/-- The lifted classifying homomorphism sends the third coefficient to `b`. -/
theorem liftULift_algebraMap_X_one {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    liftULift h (ULift.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)) : ULift.{u} Ring) = b :=
  by simp

/-- Two ring homomorphisms out of `ULift.{u} ℤ[A, B][Δ⁻¹]` are equal as soon as they agree on the
coefficients `a₁ = A` and `a₃ = B` of the universal Tate normal form. -/
theorem ringHom_ext_uLift {S : Type*} [Semiring S] {f g : ULift.{u} Ring →+* S}
    (h₁ : f curveULift.a₁ = g curveULift.a₁) (h₃ : f curveULift.a₃ = g curveULift.a₃) : f = g := by
  have h : f.comp (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom =
      g.comp (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom := by
    -- `ULift.ringEquiv.symm` is `ULift.up`, and `curveULift.a₁ = .up A`, `curveULift.a₃ = .up B`
    ext
    · exact h₁
    · exact h₃
  ext x
  exact RingHom.congr_fun h x.down

/-- The universal Tate normal form over `ULift.{u} ℤ[A, B][Δ⁻¹]` is elliptic. -/
instance : curveULift.{u}.IsElliptic := by
  rw [curveULift_eq]
  infer_instance

end UniversalTate

/-! ### The universal Tate normal form with `4 • (0, 0) = 0` -/

namespace UniversalGammaOneFour

open MvPolynomial (X)

/-- The polynomial `B(1 - 16B)` in `ℤ[B]`, inverted to form the base ring of naive `Y₁(4)`
(agreeing with Drinfeld `Y₁(4)` where `4` is invertible). -/
noncomputable abbrev discrFactor : MvPolynomial (Fin 1) ℤ :=
  X 0 * (1 - 16 * X 0)

/-- The coordinate ring `ℤ[B, (B(1 - 16B))⁻¹]` of naive `Y₁(4)` over `ℤ`: a localization of the
polynomial ring in one variable over `ℤ`. -/
abbrev Ring : Type :=
  Localization.Away discrFactor

/-- The ring `ℤ[B, (B(1 - 16B))⁻¹]` is standard smooth of relative dimension `1` over `ℤ`. -/
instance isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension 1 ℤ Ring := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 1) ℤ) Ring :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away discrFactor
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℤ (MvPolynomial (Fin 1) ℤ) Ring

/-- The parameter `B` in `ℤ[B, (B(1 - 16B))⁻¹]`. -/
noncomputable def param : Ring :=
  algebraMap (MvPolynomial (Fin 1) ℤ) Ring (X 0)

/-- Two ring homomorphisms out of `ℤ[B, (B(1 - 16B))⁻¹]` are equal as soon as they agree on `B`. -/
@[ext high]
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S}
    (h : f param = g param) : f = g :=
  IsLocalization.ringHom_ext (.powers discrFactor) <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) <| Fin.forall_fin_one.mpr h

/-- The universal elliptic Tate normal form `Y² + XY + BY = X³ + BX²` with `4 • (0, 0) = 0`, over
`ℤ[B, (B(1 - 16B))⁻¹]`. -/
noncomputable def curve : WeierstrassCurve Ring :=
  tateNormalForm 1 param

/-- `UniversalGammaOneFour.curve` is the Tate normal form `Y² + XY + BY = X³ + BX²` with
coefficients `a = 1` and `b = param`. -/
theorem curve_eq : curve = tateNormalForm 1 param :=
  (rfl)

/-- The coefficient `a₁` of `UniversalGammaOneFour.curve` is `1`. -/
@[simp]
theorem curve_a₁ : curve.a₁ = 1 :=
  (rfl)

/-- The coefficient `a₂` of `UniversalGammaOneFour.curve` is `param`. -/
@[simp]
theorem curve_a₂ : curve.a₂ = param :=
  (rfl)

/-- The coefficient `a₃` of `UniversalGammaOneFour.curve` is `param`. -/
@[simp]
theorem curve_a₃ : curve.a₃ = param :=
  (rfl)

/-- The coefficient `a₄` of `UniversalGammaOneFour.curve` is `0`. -/
@[simp]
theorem curve_a₄ : curve.a₄ = 0 :=
  (rfl)

/-- The coefficient `a₆` of `UniversalGammaOneFour.curve` is `0`. -/
@[simp]
theorem curve_a₆ : curve.a₆ = 0 :=
  (rfl)

/-- The curve `Y² + XY + BY = X³ + BX²` over `ℤ[B, (B(1 - 16B))⁻¹]` is elliptic. -/
instance isElliptic_curve : curve.IsElliptic where
  isUnit := isUnit_tateNormalForm_one_Δ_iff.mpr <| by
    simpa [param, discrFactor, map_ofNat] using
      IsLocalization.Away.algebraMap_isUnit (S := Ring) discrFactor

/-- The classifying homomorphism `ℤ[B, (B(1 - 16B))⁻¹] →+* R` sending `B` to `b`, for `b : R` with
`tateNormalForm 1 b` elliptic. -/
noncomputable def lift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    Ring →+* R :=
  IsLocalization.Away.lift discrFactor
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) ![b]) <| by
    simpa only [discrFactor, map_mul, map_sub, map_one, map_ofNat, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero] using isUnit_tateNormalForm_one_Δ_iff.mp h

/-- `lift h` maps the parameter `B` to `b`. -/
@[simp]
theorem lift_param {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    lift h param = b := by
  simp [lift, param]

/-- Every elliptic Tate normal form with `a = 1` is the base change of `UniversalGammaOneFour.curve`
along `lift h`. -/
@[simp]
theorem map_lift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    curve.map (lift h) = tateNormalForm 1 b := by
  simp [curve]

/-- The classifying homomorphism is natural in the base ring: followed by a ring homomorphism
`φ : R →+* S`, the classifying homomorphism of `tateNormalForm 1 b` is that of
`tateNormalForm 1 (φ b)`, whose discriminant is the unit `φ(Δ)`. -/
theorem comp_lift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {b : R}
    (h : IsUnit (tateNormalForm 1 b).Δ) :
    φ.comp (lift h) = lift (b := φ b)
      (by rw [← map_one φ, ← map_tateNormalForm, map_Δ]; exact h.map φ) := by
  ext
  simp

/-- The classifying homomorphism is unique: a ring homomorphism out of `ℤ[B, (B(1 - 16B))⁻¹]` along
which `UniversalGammaOneFour.curve` becomes `Y² + XY + bY = X³ + bX²` is `lift`. -/
theorem eq_lift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ)
    {f : Ring →+* R} (hf : curve.map f = tateNormalForm 1 b) : f = lift h := by
  have h₃ := congr_arg a₃ hf
  rw [map_a₃, curve_a₃, tateNormalForm_a₃] at h₃
  ext
  rw [h₃, lift_param]

/-- The homomorphism `ℤ[A, B][Δ⁻¹] →+* ℤ[B, (B(1 - 16B))⁻¹]` specializing the universal Tate normal
form to `A = 1`, `B = param`. -/
noncomputable def toUniversalTate : UniversalTate.Ring →+* Ring :=
  UniversalTate.lift curve.isUnit_Δ

/-- `toUniversalTate` sends the first parameter `A` of the universal Tate normal form to `1`. -/
@[simp]
theorem toUniversalTate_X_zero :
    toUniversalTate (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (X 0)) = 1 :=
  UniversalTate.lift_algebraMap_X_zero _

/-- `toUniversalTate` sends the second parameter `B` of the universal Tate normal form to
`param`. -/
@[simp]
theorem toUniversalTate_X_one :
    toUniversalTate (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (X 1)) = param :=
  UniversalTate.lift_algebraMap_X_one _

/-- Composing `lift h` with `toUniversalTate` recovers `UniversalTate.lift h`. -/
@[simp]
theorem lift_comp_toUniversalTate {R : Type*} [CommRing R] {b : R}
    (h : IsUnit (tateNormalForm 1 b).Δ) :
    (lift h).comp toUniversalTate = UniversalTate.lift h := by
  ext <;> simp

/-- **Universal property of `toUniversalTate`.** A ring homomorphism `φ : ℤ[A, B][Δ⁻¹] →+* S`
factors uniquely through `toUniversalTate` if and only if `φ A = 1`. -/
theorem existsUnique_comp_toUniversalTate_iff {S : Type*} [CommRing S]
    (φ : UniversalTate.Ring →+* S) :
    (∃! ψ : Ring →+* S, ψ.comp toUniversalTate = φ) ↔
      φ (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (X 0)) = 1 := by
  refine ⟨?_, fun h₁ ↦ ?_⟩
  · rintro ⟨ψ, hcomp, -⟩
    rw [← hcomp, RingHom.comp_apply, toUniversalTate_X_zero, map_one]
  · have hΔ : IsUnit (tateNormalForm 1
        (φ (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (X 1)))).Δ := by
      have hmap := UniversalTate.curve.isUnit_Δ.map φ
      rwa [← WeierstrassCurve.map_Δ, UniversalTate.map_curve, h₁] at hmap
    refine ⟨lift hΔ, ?_, fun ψ' hcomp ↦ ?_⟩
    · ext
      · simp [h₁]
      · simp
    · ext
      rw [lift_param, ← toUniversalTate_X_one, ← RingHom.comp_apply, hcomp]

-- Factor the quotient map modulo `(A - 1)` through `toUniversalTate`.
private theorem exists_factor_quotient_mk_toUniversalTate :
    ∃ ψ : Ring →+* UniversalTate.Ring ⧸ Ideal.span {UniversalTate.curve.a₁ - 1},
      ψ.comp toUniversalTate =
        Ideal.Quotient.mk (Ideal.span {UniversalTate.curve.a₁ - 1}) := by
  have hq : Ideal.Quotient.mk (Ideal.span {UniversalTate.curve.a₁ - 1})
      (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (X 0)) = 1 := by
    rw [← UniversalTate.curve_a₁, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact ((existsUnique_comp_toUniversalTate_iff _).mpr hq).exists

/-- The kernel of `toUniversalTate : ℤ[A, B][Δ⁻¹] →+* ℤ[B, (B(1 - 16B))⁻¹]` is generated by
`A - 1`. -/
theorem ker_toUniversalTate :
    RingHom.ker toUniversalTate = Ideal.span {UniversalTate.curve.a₁ - 1} := by
  obtain ⟨ψ, hψ⟩ := exists_factor_quotient_mk_toUniversalTate
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψ, RingHom.comp_apply, hx, map_zero]
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
      UniversalTate.curve_a₁, toUniversalTate_X_zero, sub_self]

/-- The specialization map `toUniversalTate : ℤ[A, B][Δ⁻¹] →+* ℤ[B, (B(1 - 16B))⁻¹]` is
surjective. -/
theorem surjective_toUniversalTate : Function.Surjective toUniversalTate := by
  obtain ⟨ψ, hψ⟩ := exists_factor_quotient_mk_toUniversalTate
  have hker : ∀ a ∈ Ideal.span {UniversalTate.curve.a₁ - 1}, toUniversalTate a = 0 :=
    fun _ ha ↦ RingHom.mem_ker.mp (ker_toUniversalTate.ge ha)
  have hcomp : (Ideal.Quotient.lift _ toUniversalTate hker).comp ψ = RingHom.id Ring := by
    ext
    rw [RingHom.comp_apply, ← toUniversalTate_X_one, ← RingHom.comp_apply ψ, hψ,
      Ideal.Quotient.lift_mk, toUniversalTate_X_one, RingHom.id_apply]
  intro r
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ψ r)
  refine ⟨x, ?_⟩
  rw [← Ideal.Quotient.lift_mk _ toUniversalTate hker, hx, ← RingHom.comp_apply, hcomp,
    RingHom.id_apply]

/-- `toUniversalTate` identifies `ℤ[B, (B(1 - 16B))⁻¹]` with the quotient of `ℤ[A, B][Δ⁻¹]` by
the ideal `(A - 1)`. -/
noncomputable def quotientEquiv :
    UniversalTate.Ring ⧸ Ideal.span {UniversalTate.curve.a₁ - 1} ≃+* Ring :=
  (Ideal.quotEquivOfEq ker_toUniversalTate.symm).trans
    (RingHom.quotientKerEquivOfSurjective surjective_toUniversalTate)

/-- Under `quotientEquiv`, the residue class of `x` maps to `toUniversalTate x`. -/
@[simp]
theorem quotientEquiv_mk (x : UniversalTate.Ring) :
    quotientEquiv (Ideal.Quotient.mk _ x) = toUniversalTate x := by
  simp [quotientEquiv]

universe u

/-- `toUniversalTate.ulift` maps the coefficient `a₁` of `UniversalTate.curveULift` to `1`. -/
theorem toUniversalTate_ulift_a₁ :
    toUniversalTate.ulift.{u, u} UniversalTate.curveULift.a₁ = 1 := by
  rw [RingHom.ulift_apply, UniversalTate.curveULift_a₁, UniversalTate.curve_a₁]
  ext
  simp

/-- `toUniversalTate.ulift` maps the coefficient `a₃` of `UniversalTate.curveULift` to `param`. -/
theorem toUniversalTate_ulift_a₃ :
    toUniversalTate.ulift.{u, u} UniversalTate.curveULift.a₃ = .up param := by
  rw [RingHom.ulift_apply, UniversalTate.curveULift_a₃, UniversalTate.curve_a₃]
  ext
  simp

/-- The lifted specialization map `toUniversalTate.ulift` is surjective. -/
theorem surjective_toUniversalTate_ulift :
    Function.Surjective toUniversalTate.ulift.{u, u} := fun y ↦
  let ⟨x, hx⟩ := surjective_toUniversalTate y.down
  ⟨.up x, ULift.ext hx⟩

/-- The kernel of `toUniversalTate.ulift` is generated by `UniversalTate.curveULift.a₁ - 1`. -/
theorem ker_toUniversalTate_ulift :
    RingHom.ker toUniversalTate.ulift.{u, u} =
      Ideal.span {UniversalTate.curveULift.{u}.a₁ - 1} := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hdown : x.down ∈ Ideal.span {UniversalTate.curve.a₁ - 1} := by
      rw [← ker_toUniversalTate, RingHom.mem_ker]
      exact congrArg ULift.down (RingHom.mem_ker.mp hx)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdown
    refine Ideal.mem_span_singleton.mpr ⟨.up y, ULift.ext ?_⟩
    rw [hy, UniversalTate.curveULift_a₁]
    rfl
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
      toUniversalTate_ulift_a₁, sub_self]

/-- `toUniversalTate.ulift` identifies `ULift.{u} ℤ[B, (B(1 - 16B))⁻¹]` with the quotient of
`ULift.{u} ℤ[A, B][Δ⁻¹]` by the ideal `(a₁ - 1)`. -/
noncomputable def quotientEquivULift :
    ULift.{u} UniversalTate.Ring ⧸ Ideal.span {UniversalTate.curveULift.{u}.a₁ - 1} ≃+*
      ULift.{u} Ring :=
  (Ideal.quotEquivOfEq ker_toUniversalTate_ulift.symm).trans
    (RingHom.quotientKerEquivOfSurjective surjective_toUniversalTate_ulift)

/-- Under `quotientEquivULift`, the residue class of `x` maps to `toUniversalTate.ulift x`. -/
@[simp]
theorem quotientEquivULift_mk (x : ULift.{u} UniversalTate.Ring) :
    quotientEquivULift (Ideal.Quotient.mk _ x) = toUniversalTate.ulift.{u, u} x := by
  simp [quotientEquivULift]

/-- The universal elliptic Tate normal form with `4 • (0, 0) = 0`, over the universe-lifted
coefficient ring `ULift.{u} ℤ[B, (B(1 - 16B))⁻¹]`. -/
noncomputable def curveULift : WeierstrassCurve (ULift.{u} Ring) :=
  tateNormalForm 1 (.up param)

/-- `UniversalGammaOneFour.curveULift` is the base change of `UniversalGammaOneFour.curve` along
the identification `Ring ≃+* ULift.{u} Ring`. -/
theorem curveULift_eq :
    curveULift.{u} = curve.map (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom := by
  rw [curveULift, curve_eq, map_tateNormalForm, map_one]
  rfl

/-- The coefficient `a₃` of `UniversalGammaOneFour.curveULift` is `.up param`. -/
@[simp]
theorem curveULift_a₃ : curveULift.{u}.a₃ = .up param :=
  (rfl)

/-- The classifying homomorphism of an elliptic Tate normal form with `a = 1`, on the
universe-lifted universal coefficient ring `ULift.{u} ℤ[B, (B(1 - 16B))⁻¹]`. -/
noncomputable def liftULift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    ULift.{u} Ring →+* R :=
  (lift h).comp ULift.ringEquiv.toRingHom

/-- The lifted classifying homomorphism is the classifying homomorphism on the underlying element of
`ℤ[B, (B(1 - 16B))⁻¹]`. -/
@[simp]
theorem liftULift_apply {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ)
    (x : ULift.{u} Ring) : liftULift h x = lift h x.down :=
  (rfl)

/-- `liftULift h` maps `.up param` to `b`. -/
theorem liftULift_param {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    liftULift.{u} h (.up param) = b :=
  lift_param h

/-- Every elliptic Tate normal form with `a = 1` is the base change of
`UniversalGammaOneFour.curveULift` along `liftULift h`. -/
@[simp]
theorem map_liftULift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ) :
    curveULift.{u}.map (liftULift h) = tateNormalForm 1 b := by
  rw [curveULift_eq, map_map]
  exact map_lift h

/-- `liftULift` is natural in the base ring, transported from `comp_lift`. -/
theorem comp_liftULift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {b : R}
    (h : IsUnit (tateNormalForm 1 b).Δ) :
    φ.comp (liftULift.{u} h) = liftULift.{u} (b := φ b)
      (by rw [← map_one φ, ← map_tateNormalForm, map_Δ]; exact h.map φ) := by
  ext x
  exact RingHom.congr_fun (comp_lift φ h) x.down

/-- `liftULift` is unique for `UniversalGammaOneFour.curveULift`, transported from `eq_lift`. -/
theorem eq_liftULift {R : Type*} [CommRing R] {b : R} (h : IsUnit (tateNormalForm 1 b).Δ)
    {f : ULift.{u} Ring →+* R} (hf : curveULift.{u}.map f = tateNormalForm 1 b) :
    f = liftULift.{u} h := by
  have h' : curve.map (f.comp (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom) =
      tateNormalForm 1 b := by
    rw [← map_map, ← curveULift_eq, hf]
  have hf' := eq_lift h h'
  ext x
  exact RingHom.congr_fun hf' x.down

/-- Two ring homomorphisms out of `ULift.{u} ℤ[B, (B(1 - 16B))⁻¹]` are equal as soon as they agree
on `.up param`. -/
theorem ringHom_ext_uLift {S : Type*} [Semiring S] {f g : ULift.{u} Ring →+* S}
    (h : f (.up param) = g (.up param)) : f = g := by
  have h' : f.comp (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom =
      g.comp (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom := by
    ext
    exact h
  ext x
  exact RingHom.congr_fun h' x.down

/-- Composing `liftULift h` with `toUniversalTate.ulift` recovers `UniversalTate.liftULift h`. -/
@[simp]
theorem liftULift_comp_toUniversalTate_ulift {R : Type*} [CommRing R] {b : R}
    (h : IsUnit (tateNormalForm 1 b).Δ) :
    (liftULift.{u} h).comp toUniversalTate.ulift = UniversalTate.liftULift h := by
  ext x
  exact RingHom.congr_fun (lift_comp_toUniversalTate h) x.down

/-- **Universal property of `toUniversalTate.ulift`.** A ring homomorphism
`φ : ULift.{u} ℤ[A, B][Δ⁻¹] →+* S` factors uniquely through `toUniversalTate.ulift` if and only
if `φ UniversalTate.curveULift.a₁ = 1`. -/
theorem existsUnique_comp_toUniversalTate_ulift_iff {S : Type*} [CommRing S]
    (φ : ULift.{u} UniversalTate.Ring →+* S) :
    (∃! ψ : ULift.{u} Ring →+* S, ψ.comp toUniversalTate.ulift.{u, u} = φ) ↔
      φ UniversalTate.curveULift.a₁ = 1 := by
  rw [UniversalTate.curveULift_a₁, UniversalTate.curve_a₁]
  let e : (ULift.{u} Ring →+* S) ≃ (Ring →+* S) :=
    { toFun := fun ψ ↦ ψ.comp ULift.ringEquiv.symm.toRingHom
      invFun := fun ψ ↦ ψ.comp ULift.ringEquiv.toRingHom
      left_inv := fun _ ↦ RingHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ RingHom.ext fun _ ↦ rfl }
  refine (e.existsUnique_congr fun ψ ↦ ?_).trans <|
    existsUnique_comp_toUniversalTate_iff <|
      φ.comp (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{u} UniversalTate.Ring).toRingHom
  exact ⟨fun h ↦ RingHom.ext fun x ↦ RingHom.congr_fun h (.up x),
    fun h ↦ RingHom.ext fun x ↦ RingHom.congr_fun h x.down⟩

end UniversalGammaOneFour

end WeierstrassCurve

namespace TauCeti

/-! ### The coordinates `(r, s)` of Reichert

When `c = 1 - a` and `b + c` are nonzero, the Tate normal form with coefficients `(a, b)` has
`a = 1 + s - rs` and `b = rs - r²s`, for `r = -b / c` and `s = c / (r - 1)`. The multiples of
`(0, 0)` in these coordinates are in
`TauCeti/AlgebraicGeometry/EllipticCurve/Affine/Point/TateNormalForm.lean`. -/

open WeierstrassCurve Affine

section CommRing

variable {R : Type*} [CommRing R] {a b r s : R} (ha : a = 1 + s - r * s)
  (hb : b = r * s - r ^ 2 * s)
include ha hb

/-- **The discriminant of the Tate normal form in Reichert's coordinates.** For
`(a, b) = (1 + s - rs, rs - r²s)` it is `r³s⁴(r - 1)⁵` times a polynomial of degree five. -/
theorem tateNormalForm_Δ_rs :
    (tateNormalForm a b).Δ = r ^ 3 * s ^ 4 * (r - 1) ^ 5 *
      (r ^ 2 * s ^ 3 - 8 * r ^ 2 * s ^ 2 + 16 * r ^ 2 * s - 2 * r * s ^ 3 + 5 * r * s ^ 2 -
        20 * r * s + s ^ 3 + 3 * s ^ 2 + 3 * s + 1) := by
  subst ha hb
  rw [tateNormalForm_Δ]
  ring

omit ha in
/-- On the Tate normal form with `b = rs - r²s = -rs(r - 1)`, the point `(0, 0)` is nonsingular
only if `r ≠ 0`, `s ≠ 0` and `r ≠ 1`. -/
theorem ne_of_nonsingular_tateNormalForm_rs (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 := by
  have hb₀ : b ≠ 0 := by simpa using (nonsingular_zero.mp h₀).2
  rw [hb, show r * s - r ^ 2 * s = -(r * s * (r - 1)) by ring, neg_ne_zero] at hb₀
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hb₀),
    right_ne_zero_of_mul (left_ne_zero_of_mul hb₀), sub_ne_zero.mp (right_ne_zero_of_mul hb₀)⟩

omit ha in
/-- Over a ring without zero divisors, on the Tate normal form with `b = rs - r²s = -rs(r - 1)`,
the point `(0, 0)` is nonsingular exactly when `r ≠ 0`, `s ≠ 0` and `r ≠ 1`. -/
theorem nonsingular_tateNormalForm_rs_iff [NoZeroDivisors R] :
    (tateNormalForm a b).toAffine.Nonsingular 0 0 ↔ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 := by
  refine ⟨ne_of_nonsingular_tateNormalForm_rs hb, fun ⟨hr, hs, hr1⟩ ↦
    nonsingular_tateNormalForm_zero a ?_⟩
  rw [hb, show r * s - r ^ 2 * s = -(r * s * (r - 1)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1))

end CommRing

variable {F : Type*} [Field F] {a b : F}

/-- **Reichert's coordinates of a Tate normal form.** If `c = 1 - a` and `b + c` are nonzero,
then `r = -b / c` and `s = c / (r - 1)` satisfy `a = 1 + s - rs`, `b = rs - r²s`, `s ≠ 0` and
`r ≠ 1`. -/
theorem exists_rs_of_ne_zero (hc : 1 - a ≠ 0) (hbc : b + (1 - a) ≠ 0) :
    ∃ r s : F, a = 1 + s - r * s ∧ b = r * s - r ^ 2 * s ∧ s ≠ 0 ∧ r ≠ 1 := by
  have hr1 : -b / (1 - a) - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (by rw [← neg_add']; exact neg_ne_zero.mpr hbc) hc
  have hsr : (1 - a) / (-b / (1 - a) - 1) * (-b / (1 - a) - 1) = 1 - a :=
    div_mul_cancel₀ _ hr1
  have hrc : -b / (1 - a) * (1 - a) = -b := div_mul_cancel₀ _ hc
  exact ⟨-b / (1 - a), (1 - a) / (-b / (1 - a) - 1), by linear_combination hsr,
    by linear_combination -b / (1 - a) * hsr + hrc, div_ne_zero hc hr1, sub_ne_zero.mp hr1⟩

end TauCeti
