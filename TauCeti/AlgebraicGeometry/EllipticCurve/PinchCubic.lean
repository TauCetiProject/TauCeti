/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import TauCeti.RingTheory.Polynomial.Pinch.Hypersurface
public import TauCeti.RingTheory.Polynomial.Pinch.InfinityChart

/-!
# The quadratic pinching cubic

Pinching the affine line along `q(t) = t ^ 2 + a t + b` gives the affine plane cubic
`V ^ 2 + a U V + b U ^ 2 = U ^ 3` (`TauCeti.quotientPinchRelationAlgEquiv`), parametrised by
`U = q(t)` and `V = t q(t)`. This file records its projective closure as a native Weierstrass
equation: `TauCeti.pinchCubic a b` is the Weierstrass curve with coefficients
`(a₁, a₂, a₃, a₄, a₆) = (a, -b, 0, 0, 0)`, that is

`Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3`.

Its discriminant vanishes for all `a` and `b`, so it is never an elliptic curve: the origin is a
singular point, a node when `q` is separable and a cusp when `q` is a square. The pinched point
is this singular point.

The normalization of the cubic is the projective line. In homogeneous coordinates `[T : U]`, with
`q_h(T, U) = T ^ 2 + a T U + b U ^ 2` the homogenised quadratic, it is the cubic map

`n(T, U) = [U q_h(T, U) : T q_h(T, U) : U ^ 3]`,

which is `[q(t) : t q(t) : 1]` at `[t : 1]` and the point at infinity `[0 : 1 : 0]` at `[1 : 0]`.
Over a reduced ring, such as a field, it never takes the value `0` on a nonzero point.

On the chart `Y ≠ 0`, the equation becomes `Q∞(u) z = u ^ 3` with `Q∞ = 1 + a u + b u ^ 2`
(`TauCeti.pinchCubic_toProjective_equation_infinityChart_iff`), and the ring of this chart is the
localization of `R[u]` away from `Q∞` (`TauCeti.isLocalization_away_pinchInfinityPoly`). The
point at infinity is nonsingular for every `a` and `b` over a field, by Mathlib's
`WeierstrassCurve.Projective.nonsingular_zero`.

Everything except the nonvanishing of `n` holds over an arbitrary commutative ring; that needs
`R` reduced.

## Main definitions

* `TauCeti.pinchCubic a b`: the Weierstrass curve `Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3`.
* `TauCeti.pinchNormalizationTuple a b T U`: the homogeneous coordinates
  `[U q_h : T q_h : U ^ 3]` of the normalization map.

## Main results

* `TauCeti.Δ_pinchCubic`: the discriminant is zero.
* `TauCeti.pinchCubic_toProjective_equation_iff`: the homogeneous equation.
* `TauCeti.pinchCubic_toProjective_equation_infinityChart_iff`: on the chart `Y ≠ 0` the
  equation is `Q∞(u) z = u ^ 3`.
* `TauCeti.pinchCubic_toAffine_equation_iff_eval_pinchRelation`: the affine part is the pinch
  hypersurface `V ^ 2 + a U V + b U ^ 2 = U ^ 3`.
* `TauCeti.pinchCubic_toAffine_equation_eval`: the affine parametrisation `t ↦ (q(t), t q(t))`.
* `TauCeti.equation_pinchNormalizationTuple`: the normalization map lands on the cubic.
* `TauCeti.pinchNormalizationTuple_smul`: it is homogeneous of degree three.
* `TauCeti.pinchNormalizationTuple_eq_zero_iff`: over a reduced ring, in particular a field, it
  vanishes only at `[0 : 0]`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the one-component conductor square and Proposition 3.2).
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] (a b : R)

/-- The **quadratic pinching cubic** `Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3`: the Weierstrass
curve with coefficients `(a, -b, 0, 0, 0)`. Its affine part `y ^ 2 + a x y + b x ^ 2 = x ^ 3` is
the pinch of the affine line along `t ^ 2 + a t + b`. -/
def pinchCubic : WeierstrassCurve R where
  a₁ := a
  a₂ := -b
  a₃ := 0
  a₄ := 0
  a₆ := 0

@[simp] theorem pinchCubic_a₁ : (pinchCubic a b).a₁ = a := by rfl
@[simp] theorem pinchCubic_a₂ : (pinchCubic a b).a₂ = -b := by rfl
@[simp] theorem pinchCubic_a₃ : (pinchCubic a b).a₃ = 0 := by rfl
@[simp] theorem pinchCubic_a₄ : (pinchCubic a b).a₄ = 0 := by rfl
@[simp] theorem pinchCubic_a₆ : (pinchCubic a b).a₆ = 0 := by rfl

@[simp]
theorem map_pinchCubic {S : Type*} [CommRing S] (f : R →+* S) :
    (pinchCubic a b).map f = pinchCubic (f a) (f b) := by
  ext <;> simp

/-- **The pinching cubic is singular**: its discriminant is zero. -/
@[simp]
theorem Δ_pinchCubic : (pinchCubic a b).Δ = 0 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- The homogeneous equation of the pinching cubic. -/
theorem pinchCubic_toProjective_equation_iff (P : Fin 3 → R) :
    (pinchCubic a b).toProjective.Equation P ↔
      P 1 ^ 2 * P 2 + a * P 0 * P 1 * P 2 + b * P 0 ^ 2 * P 2 = P 0 ^ 3 := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.toProjective, pinchCubic_a₁, pinchCubic_a₂, pinchCubic_a₃,
    pinchCubic_a₄, pinchCubic_a₆]
  constructor <;> intro h <;> linear_combination h

/-- **The pinching cubic on the chart `Y ≠ 0`**: at `[u : 1 : z]` its equation is
`Q∞(u) z = u ^ 3`, where `Q∞ = 1 + a u + b u ^ 2`. -/
theorem pinchCubic_toProjective_equation_infinityChart_iff (u z : R) :
    (pinchCubic a b).toProjective.Equation ![u, 1, z] ↔
      (pinchInfinityPoly a b).eval u * z = u ^ 3 := by
  rw [pinchCubic_toProjective_equation_iff, eval_pinchInfinityPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor <;> intro h <;> linear_combination h

/-- **The affine part of the pinching cubic is the pinch hypersurface**: `(x, y)` satisfies the
Weierstrass equation exactly when it is a zero of `TauCeti.pinchRelation a b`,
`V ^ 2 + a U V + b U ^ 2 - U ^ 3`, at `U = x` and `V = y`. -/
theorem pinchCubic_toAffine_equation_iff_eval_pinchRelation (x y : R) :
    (pinchCubic a b).toAffine.Equation x y ↔ MvPolynomial.eval ![x, y] (pinchRelation a b) = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff, pinchRelation_def]
  simp only [WeierstrassCurve.toAffine, pinchCubic_a₁, pinchCubic_a₂, pinchCubic_a₃,
    pinchCubic_a₄, pinchCubic_a₆, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linear_combination h

/-- **The affine parametrisation of the pinching cubic**: `(q(t), t q(t))` lies on it for every
`t`, where `q = t ^ 2 + a t + b`. -/
theorem pinchCubic_toAffine_equation_eval (t : R) :
    (pinchCubic a b).toAffine.Equation ((X ^ 2 + C a * X + C b).eval t)
      (t * (X ^ 2 + C a * X + C b).eval t) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.toAffine, pinchCubic_a₁, pinchCubic_a₂, pinchCubic_a₃,
    pinchCubic_a₄, pinchCubic_a₆, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  ring

/-- The homogeneous coordinates `n(T, U) = [U q_h : T q_h : U ^ 3]` of the normalization of the
pinching cubic, where `q_h = T ^ 2 + a T U + b U ^ 2`. At `[t : 1]` this is
`[q(t) : t q(t) : 1]` (`TauCeti.pinchNormalizationTuple_one_right`), and at `[1 : 0]` it is the
point at infinity `[0 : 1 : 0]` (`TauCeti.pinchNormalizationTuple_one_zero`). -/
def pinchNormalizationTuple (T U : R) : Fin 3 → R :=
  ![U * (T ^ 2 + a * T * U + b * U ^ 2), T * (T ^ 2 + a * T * U + b * U ^ 2), U ^ 3]

@[simp]
theorem pinchNormalizationTuple_apply_zero (T U : R) :
    pinchNormalizationTuple a b T U 0 = U * (T ^ 2 + a * T * U + b * U ^ 2) :=
  (rfl)

@[simp]
theorem pinchNormalizationTuple_apply_one (T U : R) :
    pinchNormalizationTuple a b T U 1 = T * (T ^ 2 + a * T * U + b * U ^ 2) :=
  (rfl)

@[simp]
theorem pinchNormalizationTuple_apply_two (T U : R) :
    pinchNormalizationTuple a b T U 2 = U ^ 3 :=
  (rfl)

/-- **The normalization map lands on the pinching cubic.** -/
@[simp]
theorem equation_pinchNormalizationTuple (T U : R) :
    (pinchCubic a b).toProjective.Equation (pinchNormalizationTuple a b T U) := by
  rw [pinchCubic_toProjective_equation_iff]
  simp only [pinchNormalizationTuple_apply_zero, pinchNormalizationTuple_apply_one,
    pinchNormalizationTuple_apply_two]
  ring

/-- **The normalization map is homogeneous of degree three.** -/
theorem pinchNormalizationTuple_smul (r T U : R) :
    pinchNormalizationTuple a b (r * T) (r * U) = r ^ 3 • pinchNormalizationTuple a b T U := by
  ext i
  fin_cases i <;> simp <;> ring

/-- On the affine line `U = 1`, the normalization map is the parametrisation
`t ↦ [q(t) : t q(t) : 1]`. -/
theorem pinchNormalizationTuple_one_right (t : R) :
    pinchNormalizationTuple a b t 1 =
      ![(X ^ 2 + C a * X + C b).eval t, t * (X ^ 2 + C a * X + C b).eval t, 1] := by
  ext i
  fin_cases i <;> simp

/-- The normalization map sends `[1 : 0]` to the point at infinity `[0 : 1 : 0]`. -/
theorem pinchNormalizationTuple_one_zero : pinchNormalizationTuple a b 1 0 = ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp

/-- **Over a reduced ring, the normalization map vanishes only at `[0 : 0]`**; in particular,
over a field it sends every point of the projective line to a point of the projective plane. -/
theorem pinchNormalizationTuple_eq_zero_iff [IsReduced R] {T U : R} :
    pinchNormalizationTuple a b T U = 0 ↔ T = 0 ∧ U = 0 := by
  refine ⟨fun hn ↦ ?_, fun ⟨hT, hU⟩ ↦ ?_⟩
  · have hU : U = 0 := IsNilpotent.eq_zero ⟨3, by simpa using congrFun hn 2⟩
    exact ⟨IsNilpotent.eq_zero ⟨3, by simpa [hU, ← pow_succ'] using congrFun hn 1⟩, hU⟩
  · ext i
    fin_cases i <;> simp [hT, hU]

end TauCeti
