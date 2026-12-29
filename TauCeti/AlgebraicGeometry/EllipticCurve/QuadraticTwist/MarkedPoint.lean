/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.DivisionPolynomial

/-!
# The quadratic twist on which a given abscissa is rational

Let `E` be a Weierstrass curve over a field `K` of characteristic other than `2`, and let `t ∈ K`
with `d = Ψ₂Sq(t) ≠ 0`, where `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆` is the polynomial with
`(2y + a₁x + a₃)² = Ψ₂Sq(x)` on `E`. Over `K(√d)` the curve `E` has the two points of abscissa `t`,
and they are not defined over `K` unless `d` is a square. The quadratic twist of `E` by `d` is the
curve on which they become rational: in the model `d y² = Ψ₂Sq(x)` of the twist the point is
`(t, 1)`.

Here the twist is `E.quadraticTwistAt t`, Tau Ceti's quadratic twist
`E.quadraticTwistOf 0 (-d)`, the twist by the trace `0` and norm `-d` of a square root of `d`.
It is the Weierstrass model `y² = x³ + d b₂ x² + 8d² b₄ x + 16d³ b₆` of `d y² = Ψ₂Sq(x)`, through
`(x, y) ↦ (4dx, 4d²y)`, so the marked point `E.quadraticTwistAtPoint` has coordinates
`(4dt, 4d²)`. The curve itself is defined over any commutative ring.

For `E : y² = h(x)`, that is `a₁ = a₃ = 0`, one has `Ψ₂Sq = 4h`, and `E.quadraticTwistAt t` is
the twist `h(t) y² = h(x)` with its point `(t, 1)`: the twists by `d = 4h(t)` and by `h(t)`
differ by a square. Letting `t` vary gives the family of quadratic twists of `E` with a marked
point on which the cyclic covers of the elliptic prime switch are built.

Over a field `F ⊇ K` containing a square root `s` of `d`, the twist becomes isomorphic to `E`.
The change of variables `quadraticTwistOfVariableChange` with scaling `2s` undoes the twist by
`(0, -s²)`: it completes the square and rescales by `2s`, and induces the isomorphism
`E.quadraticTwistAtPointEquiv` of `F`-points. Composed with base
change it gives an injective homomorphism `E.quadraticTwistAtPointHom` from the `K`-points of the
twist to the `F`-points of `E`, which sends the marked point to the point `(t, (s - a₁t - a₃) / 2)`
of `E`, at which `2y + a₁x + a₃ = s` (`quadraticTwistAtPointHom_quadraticTwistAtPoint`). Through
it, torsion of the marked point is torsion of a point of `E` of abscissa `t`.

## Main definitions and results

* `WeierstrassCurve.quadraticTwistAt`: the twist of `E` by `Ψ₂Sq(t)`.
* `WeierstrassCurve.isElliptic_quadraticTwistAt`: it is elliptic when `E` is and `Ψ₂Sq(t) ≠ 0`.
* `WeierstrassCurve.isElliptic_quadraticTwistAt_iff`: over a ring, it is elliptic exactly when `E`
  is and `4 Ψ₂Sq(t)` is a unit.
* `WeierstrassCurve.equation_quadraticTwistAt`: over a ring, `(4dt, 4d²)` solves its equation.
* `WeierstrassCurve.equation_quadraticTwistAt_of_sq_eq`: a square root of `d` turns the solutions of
  the equation of `E` into solutions of that of the twist.
* `WeierstrassCurve.a₁_quadraticTwistAt`, …, `WeierstrassCurve.a₆_quadraticTwistAt`: its
  coefficients.
* `WeierstrassCurve.baseChange_quadraticTwistAt`: its formation commutes with base change.
* `WeierstrassCurve.quadraticTwistAtPoint`: its marked point `(4dt, 4d²)`.
* `WeierstrassCurve.quadraticTwistAtVariableChange`: over a field containing a square root of
  `Ψ₂Sq(t)`, the change of variables carrying `E` to the twist
  (`quadraticTwistAtVariableChange_smul`). Its coordinates are
  `quadraticTwistAtVariableChange_u/_r/_s/_t`.
* `WeierstrassCurve.quadraticTwistAtPointEquiv`: the isomorphism of `F`-points between the twist
  and `E` it induces, with `quadraticTwistAtPointEquiv_apply`, `quadraticTwistAtPointEquiv_some`,
  and the nonsingularity of the image point
  `nonsingular_baseChange_of_nonsingular_quadraticTwistAt`. Replacing `s` by `-s` negates it
  (`quadraticTwistAtPointEquiv_neg_root_apply`), and a `K`-algebra map `f` carries it to the
  isomorphism built from `f s` (`map_quadraticTwistAtPointEquiv`).
* `WeierstrassCurve.quadraticTwistAtPointHom`: the injective homomorphism from the `K`-points of
  the twist to the `F`-points of `E`, with
  `quadraticTwistAtPointHom_quadraticTwistAtPoint`.
* `WeierstrassCurve.eval_ΨSq_quadraticTwistAt`: over a ring, `ΨSqₘ` of the twist at `4dx` is
  `(4d) ^ (m² - 1) ΨSqₘ(x)`.
* `WeierstrassCurve.zsmul_quadraticTwistAtPoint_eq_zero_iff`: `m` kills the marked point exactly
  when `ΨSqₘ(t) = 0`.
* `WeierstrassCurve.quadraticTwistAtBaseChangeHom`: the injective homomorphism from the `K`-points
  of the twist at `t` to the `F`-points of the twist of `E⁄F` at `t`, which sends the marked point
  to the marked point (`quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint`).

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5: the family `h(t) y² = h(x)` with its point `(t, 1)`.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.§2 and X.§5.
-/

public section

open Polynomial

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (E : WeierstrassCurve R) (t : R)

/-- The quadratic twist of `E` by `Ψ₂Sq(t)`, on which the abscissa `t` becomes rational: it is the
twist `E.quadraticTwistOf 0 (-Ψ₂Sq(t))` by the trace and norm of a square root of `Ψ₂Sq(t)`. For
`E : y² = h(x)` it is the twist `h(t) y² = h(x)`, in a Weierstrass model. -/
noncomputable def quadraticTwistAt : WeierstrassCurve R :=
  E.quadraticTwistOf 0 (-E.Ψ₂Sq.eval t)

/-- The twist at `t` is the twist by the trace `0` and norm `-Ψ₂Sq(t)`. -/
theorem quadraticTwistAt_def : E.quadraticTwistAt t = E.quadraticTwistOf 0 (-E.Ψ₂Sq.eval t) :=
  (rfl)

/-- **Formation of the twist commutes with base change.** -/
@[simp]
theorem baseChange_quadraticTwistAt (A : Type*) [CommRing A] [Algebra R A] :
    (E.quadraticTwistAt t).baseChange A = (E.baseChange A).quadraticTwistAt (algebraMap R A t) := by
  rw [quadraticTwistAt_def, quadraticTwistAt_def, baseChange_quadraticTwistOf, map_zero, map_neg,
    eval_baseChange_Ψ₂Sq]

/-- `baseChange_quadraticTwistAt` with its left side stated on `WeierstrassCurve.map`, the codomain
of `Affine.Point.mapAlong`. The two forms agree only after unfolding `baseChange`, so transporting
points along `AddEquiv.cast` needs this one for the result to be rewritable. -/
theorem map_quadraticTwistAt (A : Type*) [CommRing A] [Algebra R A] :
    (E.quadraticTwistAt t).map (algebraMap R A) =
      (E.baseChange A).quadraticTwistAt (algebraMap R A t) :=
  E.baseChange_quadraticTwistAt t A

/-- The coefficient `a₁` of the twist at `t` vanishes. -/
@[simp]
theorem a₁_quadraticTwistAt : (E.quadraticTwistAt t).a₁ = 0 := by
  simp [quadraticTwistAt_def]

/-- The coefficient `a₂` of the twist at `t` is `Ψ₂Sq(t) b₂`. -/
@[simp]
theorem a₂_quadraticTwistAt : (E.quadraticTwistAt t).a₂ = E.Ψ₂Sq.eval t * E.b₂ := by
  simp only [quadraticTwistAt_def, a₂_quadraticTwistOf, b₂]
  ring

/-- The coefficient `a₃` of the twist at `t` vanishes. -/
@[simp]
theorem a₃_quadraticTwistAt : (E.quadraticTwistAt t).a₃ = 0 := by
  simp [quadraticTwistAt_def]

/-- The coefficient `a₄` of the twist at `t` is `8 Ψ₂Sq(t)² b₄`. -/
@[simp]
theorem a₄_quadraticTwistAt : (E.quadraticTwistAt t).a₄ = 8 * E.Ψ₂Sq.eval t ^ 2 * E.b₄ := by
  simp only [quadraticTwistAt_def, a₄_quadraticTwistOf, b₄]
  ring

/-- The coefficient `a₆` of the twist at `t` is `16 Ψ₂Sq(t)³ b₆`. -/
@[simp]
theorem a₆_quadraticTwistAt : (E.quadraticTwistAt t).a₆ = 16 * E.Ψ₂Sq.eval t ^ 3 * E.b₆ := by
  simp only [quadraticTwistAt_def, a₆_quadraticTwistOf, b₆]
  ring

/-- **When the twist at `t` is elliptic**: exactly when `E` is elliptic and `4 Ψ₂Sq(t)` is a
unit. -/
theorem isElliptic_quadraticTwistAt_iff :
    (E.quadraticTwistAt t).IsElliptic ↔ IsUnit (4 * E.Ψ₂Sq.eval t) ∧ E.IsElliptic := by
  rw [quadraticTwistAt_def, isElliptic_quadraticTwistOf_iff,
    show (0 : R) ^ 2 - 4 * -E.Ψ₂Sq.eval t = 4 * E.Ψ₂Sq.eval t by ring]

/-- **The marked point of the twist over a ring**: `(4dt, 4d²)`, with `d = Ψ₂Sq(t)`, solves the
equation of the twist at `t`. -/
theorem equation_quadraticTwistAt :
    (E.quadraticTwistAt t).toAffine.Equation (4 * E.Ψ₂Sq.eval t * t) (4 * E.Ψ₂Sq.eval t ^ 2) := by
  have hd : E.Ψ₂Sq.eval t = 4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ := by
    simp [Ψ₂Sq]
  rw [Affine.equation_iff, a₁_quadraticTwistAt, a₃_quadraticTwistAt, a₂_quadraticTwistAt,
    a₄_quadraticTwistAt, a₆_quadraticTwistAt]
  linear_combination 16 * E.Ψ₂Sq.eval t ^ 3 * hd

/-- **The division polynomials of the twist at `t`**: `ΨSqₘ` of the twist at `4dx`, with
`d = Ψ₂Sq(t)`, is `(4d) ^ (m² - 1) ΨSqₘ(x)`. -/
theorem eval_ΨSq_quadraticTwistAt (m : ℤ) (x : R) :
    ((E.quadraticTwistAt t).ΨSq m).eval (4 * E.Ψ₂Sq.eval t * x) =
      (4 * E.Ψ₂Sq.eval t) ^ (m.natAbs ^ 2 - 1) * (E.ΨSq m).eval x := by
  have h := E.eval_ΨSq_quadraticTwistOf 0 (-E.Ψ₂Sq.eval t) m x
  rwa [← quadraticTwistAt_def,
    show (0 : R) ^ 2 - 4 * -E.Ψ₂Sq.eval t = 4 * E.Ψ₂Sq.eval t by ring] at h

variable {E t} in
/-- **Points of the twist from points of `E`**: for a square root `s` of `d = Ψ₂Sq(t)`, a solution
`(x, y)` of the equation of `E` gives the solution `(4dx, 4d s ψ₂(x, y))` of the equation of the
twist at `t`, where `ψ₂(x, y) = 2y + a₁x + a₃`. -/
theorem equation_quadraticTwistAt_of_sq_eq {s x y : R} (hs : s ^ 2 = E.Ψ₂Sq.eval t)
    (h : E.toAffine.Equation x y) :
    (E.quadraticTwistAt t).toAffine.Equation (4 * E.Ψ₂Sq.eval t * x)
      (4 * E.Ψ₂Sq.eval t * (s * E.ψ₂.evalEval x y)) := by
  have hx : E.ψ₂.evalEval x y ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    rw [E.evalEval_ψ₂_sq h]
    simp [Ψ₂Sq]
  rw [Affine.equation_iff, a₁_quadraticTwistAt, a₃_quadraticTwistAt, a₂_quadraticTwistAt,
    a₄_quadraticTwistAt, a₆_quadraticTwistAt]
  linear_combination 16 * E.Ψ₂Sq.eval t ^ 2 * E.ψ₂.evalEval x y ^ 2 * hs +
    16 * E.Ψ₂Sq.eval t ^ 3 * hx

end CommRing

variable {K : Type*} [Field K] (E : WeierstrassCurve K) (t : K)

/-- If `E` is elliptic and `Ψ₂Sq(t) ≠ 0`, the twist at `t` is elliptic. -/
theorem isElliptic_quadraticTwistAt [E.IsElliptic] [NeZero (2 : K)] {t : K}
    (ht : E.Ψ₂Sq.eval t ≠ 0) : (E.quadraticTwistAt t).IsElliptic :=
  E.isElliptic_quadraticTwistOf _ _ <| by
    rw [show (0 : K) ^ 2 - 4 * -E.Ψ₂Sq.eval t = 2 * 2 * E.Ψ₂Sq.eval t by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) ht

variable {E t}

/-- The point `(4dt, 4d²)`, with `d = Ψ₂Sq(t) ≠ 0`, is a nonsingular point of the twist. -/
theorem nonsingular_quadraticTwistAt [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    (E.quadraticTwistAt t).toAffine.Nonsingular (4 * E.Ψ₂Sq.eval t * t)
      (4 * E.Ψ₂Sq.eval t ^ 2) := by
  rw [Affine.nonsingular_iff', a₁_quadraticTwistAt, a₃_quadraticTwistAt]
  refine ⟨E.equation_quadraticTwistAt t, Or.inr ?_⟩
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [show 2 * (4 * E.Ψ₂Sq.eval t ^ 2) + 0 * (4 * E.Ψ₂Sq.eval t * t) + 0
    = 2 * 2 * 2 * E.Ψ₂Sq.eval t ^ 2 by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) (pow_ne_zero 2 ht)

variable (E) in
/-- **The marked point of the twist**: the point `(4dt, 4d²)` of `E.quadraticTwistAt t`, with
`d = Ψ₂Sq(t) ≠ 0`. It is the point `(t, 1)` of the model `d y² = Ψ₂Sq(x)` of the twist, and over a
square root `s` of `d` it becomes the point of `E` of abscissa `t` with `2y + a₁t + a₃ = s`
(`quadraticTwistAtPointHom_quadraticTwistAtPoint`). -/
noncomputable def quadraticTwistAtPoint [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    (E.quadraticTwistAt t).toAffine.Point :=
  .some _ _ (nonsingular_quadraticTwistAt ht)

/-- The marked point has coordinates `(4dt, 4d²)`, with `d = Ψ₂Sq(t)`. -/
theorem quadraticTwistAtPoint_def [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    E.quadraticTwistAtPoint ht = .some _ _ (nonsingular_quadraticTwistAt ht) :=
  (rfl)

/-- The marked point is not the point at infinity. -/
@[simp]
theorem quadraticTwistAtPoint_ne_zero [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    E.quadraticTwistAtPoint ht ≠ 0 := by
  rw [quadraticTwistAtPoint_def]
  exact Affine.Point.some_ne_zero _

section SquareRoot

variable {F : Type*} [Field F] [Algebra K F] [NeZero (2 : K)] {s : F}

private theorem two_ne_zero_and_ne_zero_of_sq_eq (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) : (2 : F) ≠ 0 ∧ s ≠ 0 := by
  refine ⟨?_, fun h ↦ ht ?_⟩
  · rw [← map_ofNat (algebraMap K F)]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  · rwa [h, zero_pow two_ne_zero, eq_comm, map_eq_zero] at hs

variable (E t) in
/-- The change of variables from `E` to its twist at `t` over a square root `s` of `Ψ₂Sq(t)`: the
inverse of `quadraticTwistOfVariableChange` with scaling `2s`, which undoes the twist by
`(0, -s²)`. It completes the square, `y ↦ y - (a₁x + a₃) / 2`, and rescales by `(2s)⁻¹`. -/
noncomputable def quadraticTwistAtVariableChange (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) : VariableChange F :=
  ((E.baseChange F).quadraticTwistOfVariableChange 1 0
    (Units.mk0 (2 * s) (mul_ne_zero (two_ne_zero_and_ne_zero_of_sq_eq ht hs).1
      (two_ne_zero_and_ne_zero_of_sq_eq ht hs).2)) (-s))⁻¹

/-- The `u`-coordinate of `quadraticTwistAtVariableChange`. -/
@[simp]
theorem quadraticTwistAtVariableChange_u (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    ((E.quadraticTwistAtVariableChange t ht hs).u : F) = (2 * s)⁻¹ := by
  simp [quadraticTwistAtVariableChange, VariableChange.inv_def]

/-- The `r`-coordinate of `quadraticTwistAtVariableChange`. -/
@[simp]
theorem quadraticTwistAtVariableChange_r (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.quadraticTwistAtVariableChange t ht hs).r = 0 := by
  simp [quadraticTwistAtVariableChange, VariableChange.inv_def]

/-- The `s`-coordinate of `quadraticTwistAtVariableChange`. -/
@[simp]
theorem quadraticTwistAtVariableChange_s (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.quadraticTwistAtVariableChange t ht hs).s = -(algebraMap K F E.a₁ / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  simp only [quadraticTwistAtVariableChange, VariableChange.inv_def,
    quadraticTwistOfVariableChange_u, quadraticTwistOfVariableChange_s, Units.val_inv_eq_inv_val,
    Units.val_mk0, WeierstrassCurve.baseChange, map_a₁]
  field_simp

/-- The `t`-coordinate of `quadraticTwistAtVariableChange`. -/
@[simp]
theorem quadraticTwistAtVariableChange_t (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.quadraticTwistAtVariableChange t ht hs).t = -(algebraMap K F E.a₃ / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  simp only [quadraticTwistAtVariableChange, VariableChange.inv_def,
    quadraticTwistOfVariableChange_u, quadraticTwistOfVariableChange_r,
    quadraticTwistOfVariableChange_s, quadraticTwistOfVariableChange_t, Units.val_inv_eq_inv_val,
    Units.val_mk0, WeierstrassCurve.baseChange, map_a₃]
  field_simp
  ring

/-- `quadraticTwistAtVariableChange` carries `E` to its twist at `t`. -/
theorem quadraticTwistAtVariableChange_smul (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtVariableChange t ht hs • E.baseChange F =
      (E.quadraticTwistAt t).baseChange F := by
  rw [quadraticTwistAtVariableChange, inv_smul_eq_iff, quadraticTwistAt_def,
    baseChange_quadraticTwistOf, map_zero, map_neg, ← hs, ← neg_sq,
    quadraticTwistOfVariableChange_smul_quadraticTwistOf_zero_neg_sq _ (by simp)]

/-- **The points of `E` over a square root of `Ψ₂Sq(t)`**: if `s² = Ψ₂Sq(t) ≠ 0`, then
`(t, (s - a₁t - a₃) / 2)` is a nonsingular point of `E` over `F`, the image of the marked point of
the twist. -/
theorem nonsingular_baseChange_of_sq_eq (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.baseChange F).toAffine.Nonsingular (algebraMap K F t)
      ((s - algebraMap K F E.a₁ * algebraMap K F t - algebraMap K F E.a₃) / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  have hψ : (E.baseChange F).ψ₂.evalEval (algebraMap K F t)
      ((s - algebraMap K F E.a₁ * algebraMap K F t - algebraMap K F E.a₃) / 2) = s := by
    rw [ψ₂, Affine.evalEval_polynomialY]
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    field_simp
    ring
  refine (Affine.nonsingular_iff' _ _).mpr ⟨(evalEval_ψ₂_sq_eq_iff _ h2).mp ?_, Or.inr ?_⟩
  · rw [hψ, hs, eval_baseChange_Ψ₂Sq]
  · rw [← Affine.evalEval_polynomialY, ← ψ₂, hψ]
    exact hs0

/-- **Points of the twist give points of `E` over a square root of `Ψ₂Sq(t)`**: if `s² = Ψ₂Sq(t)`
and `(x, y)` is a nonsingular point of the twist at `t` over `F`, then
`(x / (2s)², y / (2s)³ - (a₁ x / (2s)² + a₃) / 2)` is a nonsingular point of `E` over `F`. These are
the coordinates of the image of `(x, y)` under the change of variables
`quadraticTwistAtVariableChange`. -/
theorem nonsingular_baseChange_of_nonsingular_quadraticTwistAt (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) {x y : F}
    (h : ((E.quadraticTwistAt t).baseChange F).toAffine.Nonsingular x y) :
    (E.baseChange F).toAffine.Nonsingular (x / (2 * s) ^ 2)
      (y / (2 * s) ^ 3 - (algebraMap K F E.a₁ * (x / (2 * s) ^ 2) + algebraMap K F E.a₃) / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  have h' := (Affine.variableChange_nonsingular (E.baseChange F)
    (E.quadraticTwistAtVariableChange t ht hs) x y).mpr
      ((E.quadraticTwistAtVariableChange_smul ht hs).symm ▸ h)
  rw [quadraticTwistAtVariableChange_u, quadraticTwistAtVariableChange_r,
    quadraticTwistAtVariableChange_s, quadraticTwistAtVariableChange_t] at h'
  convert h' using 1 <;> field_simp <;> ring

section DecidableEq

variable [DecidableEq F]

variable (E t) in
/-- **The twist at `t` is isomorphic to `E` over a square root of `Ψ₂Sq(t)`**: for a field `F`
containing a square root `s` of `Ψ₂Sq(t)`, the isomorphism of the groups of `F`-points induced by
the change of variables `quadraticTwistOfVariableChange` with scaling `2s`, which undoes the twist
by `(0, -s²)`. -/
noncomputable def quadraticTwistAtPointEquiv (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    ((E.quadraticTwistAt t).baseChange F).toAffine.Point ≃+ (E.baseChange F).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (E.quadraticTwistAtVariableChange_smul ht hs).symm).trans
    (Affine.Point.addEquivVariableChange (E.baseChange F)
      (E.quadraticTwistAtVariableChange t ht hs))

/-- `quadraticTwistAtPointEquiv` reads a point of the twist on
`quadraticTwistAtVariableChange • E⁄F` and applies the isomorphism of points of that change of
variables. -/
theorem quadraticTwistAtPointEquiv_apply (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t))
    (P : ((E.quadraticTwistAt t).baseChange F).toAffine.Point) :
    E.quadraticTwistAtPointEquiv t ht hs P =
      Affine.Point.addEquivVariableChange (E.baseChange F)
        (E.quadraticTwistAtVariableChange t ht hs)
        (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
          (E.quadraticTwistAtVariableChange_smul ht hs).symm P) := by
  rw [quadraticTwistAtPointEquiv, AddEquiv.trans_apply]

/-- **What the isomorphism does to a point given by coordinates**: it sends `(x, y)` to
`(x / (2s)², y / (2s)³ - (a₁ x / (2s)² + a₃) / 2)`. -/
@[simp]
theorem quadraticTwistAtPointEquiv_some (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) {x y : F}
    (h : ((E.quadraticTwistAt t).baseChange F).toAffine.Nonsingular x y) :
    E.quadraticTwistAtPointEquiv t ht hs (.some x y h) =
      .some (x / (2 * s) ^ 2)
        (y / (2 * s) ^ 3 - (algebraMap K F E.a₁ * (x / (2 * s) ^ 2) + algebraMap K F E.a₃) / 2)
        (nonsingular_baseChange_of_nonsingular_quadraticTwistAt ht hs h) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  rw [quadraticTwistAtPointEquiv_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (E.quadraticTwistAtVariableChange_smul ht hs).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq,
    quadraticTwistAtVariableChange_u, quadraticTwistAtVariableChange_r,
    quadraticTwistAtVariableChange_s, quadraticTwistAtVariableChange_t]
  constructor <;> field_simp <;> ring

/-- **Changing the square root changes the isomorphism by a sign**: the isomorphism built from
`-s` is the negative of the isomorphism built from `s`. -/
theorem quadraticTwistAtPointEquiv_neg_root_apply (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t))
    (P : ((E.quadraticTwistAt t).baseChange F).toAffine.Point) :
    E.quadraticTwistAtPointEquiv t ht ((neg_sq s).trans hs) P =
      -E.quadraticTwistAtPointEquiv t ht hs P := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, neg_zero]
  · rw [quadraticTwistAtPointEquiv_some, quadraticTwistAtPointEquiv_some, Affine.Point.neg_some,
      Affine.Point.some.injEq, Affine.negY]
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    constructor
    · field_simp
    · field_simp
      ring

/-- **The isomorphism commutes with field homomorphisms**: a `K`-algebra map `f : F → F'` carries
the isomorphism built from `s` to the isomorphism built from `f s`. In particular a
`K`-automorphism of `F` fixing `s` commutes with it, and one sending `s` to `-s` anticommutes with
it (`quadraticTwistAtPointEquiv_neg_root_apply`). -/
@[simp]
theorem map_quadraticTwistAtPointEquiv {F' : Type*} [Field F'] [Algebra K F'] [DecidableEq F']
    (f : F →ₐ[K] F') (ht : E.Ψ₂Sq.eval t ≠ 0) (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t))
    (P : ((E.quadraticTwistAt t).baseChange F).toAffine.Point) :
    Affine.Point.map f (E.quadraticTwistAtPointEquiv t ht hs P) =
      E.quadraticTwistAtPointEquiv t ht (s := f s) (by rw [← map_pow, hs, f.commutes])
        (Affine.Point.map f P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · rw [quadraticTwistAtPointEquiv_some, Affine.Point.map_some, Affine.Point.map_some,
      quadraticTwistAtPointEquiv_some, Affine.Point.some.injEq]
    simp [map_div₀, map_ofNat]

/-- The image of the marked point over `F`, read on the base change `(E.quadraticTwistAt t)⁄F`.
The point `mapAlong` produces lies on `(E.quadraticTwistAt t).map (algebraMap K F)`, which is
`(E.quadraticTwistAt t)⁄F` by the definition of `WeierstrassCurve.baseChange`. -/
private theorem quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtPointEquiv t ht hs (Affine.Point.mapAlong (algebraMap K F)
        (algebraMap K F).injective (E.quadraticTwistAtPoint ht)) =
      .some _ _ (nonsingular_baseChange_of_sq_eq ht hs) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  -- `mapAlong` lands on `(E.quadraticTwistAt t).map (algebraMap K F)`; restate its value on the
  -- base change `(E.quadraticTwistAt t)⁄F`, the same curve, where the coordinate formula applies
  have hmap : (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective
      (E.quadraticTwistAtPoint ht) : ((E.quadraticTwistAt t).baseChange F).toAffine.Point) =
        .some _ _ ((Affine.map_nonsingular _ (algebraMap K F).injective _ _).mpr
          (nonsingular_quadraticTwistAt ht)) := by
    rw [quadraticTwistAtPoint_def, Affine.Point.mapAlong_some]
  rw [hmap]
  refine (quadraticTwistAtPointEquiv_some ht hs _).trans ?_
  rw [Affine.Point.some.injEq]
  simp only [map_mul, map_pow, map_ofNat, ← hs]
  constructor <;> field_simp <;> ring

variable [DecidableEq K]

variable (E t) in
/-- **The twist at `t` maps into `E` over a square root of `Ψ₂Sq(t)`**: the injective homomorphism
from the `K`-points of `E.quadraticTwistAt t` to the `F`-points of `E`, base change to `F`
followed by `quadraticTwistAtPointEquiv`. -/
noncomputable def quadraticTwistAtPointHom (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.quadraticTwistAt t).toAffine.Point →+ (E.baseChange F).toAffine.Point :=
  -- `mapAlongHom` lands on `(E.quadraticTwistAt t).map (algebraMap K F)`, while
  -- `quadraticTwistAtPointEquiv` starts on `(E.quadraticTwistAt t)⁄F`. These are the same curve by
  -- definition: Mathlib defines `WeierstrassCurve.baseChange W F` as `W.map (algebraMap K F)`, so
  -- the composite typechecks by unfolding `baseChange`, with no cast. The statements of
  -- `quadraticTwistAtPointHom_apply`, `quadraticTwistAtPointHom_injective` and
  -- `quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint` use the same identification.
  (E.quadraticTwistAtPointEquiv t ht hs).toAddMonoidHom.comp
    (Affine.Point.mapAlongHom (algebraMap K F) (algebraMap K F).injective)

/-- `quadraticTwistAtPointHom` is base change to `F` followed by `quadraticTwistAtPointEquiv`. -/
theorem quadraticTwistAtPointHom_apply (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) (P : (E.quadraticTwistAt t).toAffine.Point) :
    E.quadraticTwistAtPointHom t ht hs P = E.quadraticTwistAtPointEquiv t ht hs
      (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective P) :=
  congrArg (E.quadraticTwistAtPointEquiv t ht hs) (Affine.Point.mapAlongHom_apply _ _ P)

/-- `quadraticTwistAtPointHom` is injective. -/
theorem quadraticTwistAtPointHom_injective (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    Function.Injective (E.quadraticTwistAtPointHom t ht hs) :=
  (E.quadraticTwistAtPointEquiv t ht hs).injective.comp (Affine.Point.mapAlongHom_injective _ _)

/-- **The marked point becomes the point of `E` of abscissa `t` with `2y + a₁t + a₃ = s`**: over a
square root `s` of `Ψ₂Sq(t)`, the homomorphism `quadraticTwistAtPointHom` sends the marked point to
`(t, (s - a₁t - a₃) / 2)`. -/
theorem quadraticTwistAtPointHom_quadraticTwistAtPoint (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtPointHom t ht hs (E.quadraticTwistAtPoint ht) =
      .some _ _ (nonsingular_baseChange_of_sq_eq ht hs) := by
  rw [quadraticTwistAtPointHom_apply, quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint]

end DecidableEq

end SquareRoot

/-- **Torsion of the marked point is read off the division polynomials of `E` at `t`**: `m` kills
the marked point of the twist at `t` exactly when `ΨSqₘ(t) = 0`. -/
theorem zsmul_quadraticTwistAtPoint_eq_zero_iff [NeZero (2 : K)] [DecidableEq K]
    (ht : E.Ψ₂Sq.eval t ≠ 0) (m : ℤ) :
    m • E.quadraticTwistAtPoint ht = 0 ↔ (E.ΨSq m).eval t = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h4 : 4 * E.Ψ₂Sq.eval t ≠ 0 :=
    mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) ht
  rw [quadraticTwistAtPoint_def, ← zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
    ← eval_ΨSq_eq_zero_iff_zsmul_eq_zero, eval_ΨSq_quadraticTwistAt, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h4)]

section BaseChange

variable {F : Type*} [Field F] [Algebra K F] [DecidableEq K] [DecidableEq F]

variable (E F t) in
/-- **Base change of the points of the twist**: the homomorphism from the `K`-points of the twist
at `t` to the `F`-points of the twist of `E⁄F` at the image of `t`, the point map along
`algebraMap K F` followed by the identification `map_quadraticTwistAt`. -/
noncomputable def quadraticTwistAtBaseChangeHom :
    (E.quadraticTwistAt t).toAffine.Point →+
      ((E.baseChange F).quadraticTwistAt (algebraMap K F t)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (E.map_quadraticTwistAt t F)).toAddMonoidHom.comp
    (Affine.Point.mapAlongHom (algebraMap K F) (algebraMap K F).injective)

/-- `quadraticTwistAtBaseChangeHom` is the point map along `algebraMap K F` followed by the
identification `map_quadraticTwistAt`. -/
theorem quadraticTwistAtBaseChangeHom_apply (P : (E.quadraticTwistAt t).toAffine.Point) :
    E.quadraticTwistAtBaseChangeHom t F P =
      AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
        (E.map_quadraticTwistAt t F)
        (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective P) :=
  congrArg (AddEquiv.cast _) (Affine.Point.mapAlongHom_apply _ _ P)

/-- `quadraticTwistAtBaseChangeHom` is injective. -/
theorem quadraticTwistAtBaseChangeHom_injective :
    Function.Injective (E.quadraticTwistAtBaseChangeHom t F) :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
    (E.map_quadraticTwistAt t F)).injective.comp (Affine.Point.mapAlongHom_injective _ _)

/-- **Base change sends the marked point to the marked point.** -/
theorem quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint [NeZero (2 : K)] [NeZero (2 : F)]
    (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0) :
    E.quadraticTwistAtBaseChangeHom t F (E.quadraticTwistAtPoint ht) =
      (E.baseChange F).quadraticTwistAtPoint ht' := by
  rw [quadraticTwistAtBaseChangeHom_apply, quadraticTwistAtPoint_def, Affine.Point.mapAlong_some,
    AddEquiv.cast_apply, Affine.Point.cast_some (E.map_quadraticTwistAt t F),
    quadraticTwistAtPoint_def, Affine.Point.some.injEq, eval_baseChange_Ψ₂Sq]
  simp only [map_mul, map_pow, map_ofNat, and_self]

end BaseChange

end WeierstrassCurve
