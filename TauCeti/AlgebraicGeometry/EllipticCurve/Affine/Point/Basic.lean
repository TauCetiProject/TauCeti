/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Coordinates and constructor elimination for affine points

`WeierstrassCurve.Affine.Point` is a two-constructor inductive type: the point at infinity, and an
affine point together with a nonsingularity certificate. Ruling out the first constructor and
naming the data of the second is a step that recurs wherever a point is known to be nonzero.
This file also supplies total coordinate accessors, junk-valued at the point at infinity, so
downstream definitions can read both coordinates without embedding a case split.

The existential form reads best when the point is a compound term such as `n • P`: `obtain` names
the coordinates, the nonsingularity certificate and the identifying equation in one line, with no
separate generalisation to arrange. The accessor form is useful when the coordinates must occur in
a definition, such as evaluation at a translated generic point.

Most coordinate reconstruction results assume the point is nonzero. The descent criterion
`exists_map_eq_iff` handles infinity separately: both accessors are `0` there, and infinity
descends along every field embedding. Nothing here needs ellipticity. The map lemmas need field
hypotheses only because Mathlib's `Point.map` does.

## Main definitions

* `WeierstrassCurve.Affine.Point.xCoord` and
  `WeierstrassCurve.Affine.Point.yCoord`: the two affine coordinates, both `0` at infinity.

## Main results

* `WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero`: a nonzero affine point is `.some`,
  in a form that applies to a compound point.
* `WeierstrassCurve.Affine.Point.exists_eq_some_of_eq`: rewrites the coordinates of a point
  `Q = .some x' y' h` along equations `x' = x`, `y' = y`.
* `WeierstrassCurve.Affine.Point.nonsingular_coords` and
  `WeierstrassCurve.Affine.Point.some_coords`: a nonzero point is `.some` of its accessors.
* `WeierstrassCurve.Affine.Point.eq_of_coords`: nonzero points with equal coordinates are equal.
* `WeierstrassCurve.Affine.Point.xCoord_eq_xCoord_iff`: nonzero points have equal
  `x`-coordinates exactly when they are equal or opposite.
* `WeierstrassCurve.Affine.Point.card_filter_xRep_le_two`: at most two points of a `Finset`
  share a value of Mathlib's `Point.xRep`.
* `WeierstrassCurve.Affine.Point.xCoord_map` and
  `WeierstrassCurve.Affine.Point.yCoord_map`: the accessors commute with `Point.map`.
* `WeierstrassCurve.Affine.Point.map_eq_self_iff`: a field endomorphism fixes a point exactly
  when it fixes both coordinates.
* `WeierstrassCurve.Affine.Point.exists_map_eq_iff`: a point descends along a field embedding
  exactly when both coordinates do.
* `WeierstrassCurve.Affine.Point.cast_zero` and `WeierstrassCurve.Affine.Point.cast_some`:
  transport along an equality of curves, as in `AddEquiv.cast` and `Equiv.cast`, fixes the
  point at infinity and keeps the coordinates of a point.
* `WeierstrassCurve.Affine.Point.xCoord_cast` and `WeierstrassCurve.Affine.Point.yCoord_cast`:
  the coordinate accessors are unchanged by that transport.

The coordinate accessors let regular functions be evaluated at translates of the generic point.
These evaluations define the pullback of translation on the curve's function field.

## Provenance

Not a port: Mathlib carries `Point.xRep`, the projective representative of the `x`-coordinate
map to `ℙ¹`, but that object intentionally identifies `±P` and records no `y`-coordinate.
-/

public section

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W : _root_.WeierstrassCurve.Affine R}

/-- The `x`-coordinate of a point, taken to be `0` at the point at infinity. -/
def xCoord : W.Point → R
  | 0 => 0
  | .some x _ _ => x

/-- The `y`-coordinate of a point, taken to be `0` at the point at infinity. -/
def yCoord : W.Point → R
  | 0 => 0
  | .some _ y _ => y

@[simp]
theorem xCoord_zero : xCoord (0 : W.Point) = 0 := (rfl)

@[simp]
theorem yCoord_zero : yCoord (0 : W.Point) = 0 := (rfl)

@[simp]
theorem xCoord_some {x y : R} (h : W.Nonsingular x y) : xCoord (.some x y h) = x := (rfl)

@[simp]
theorem yCoord_some {x y : R} (h : W.Nonsingular x y) : yCoord (.some x y h) = y := (rfl)

/-- **The coordinates of a nonzero point are a nonsingular solution of the equation.** -/
theorem nonsingular_coords {P : W.Point} (hP : P ≠ 0) : W.Nonsingular (xCoord P) (yCoord P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact h

/-- **A nonzero point is `Point.some` of its two coordinates.** -/
theorem some_coords {P : W.Point} (hP : P ≠ 0) :
    _root_.WeierstrassCurve.Affine.Point.some (xCoord P) (yCoord P)
      (nonsingular_coords hP) = P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => (rfl)

/-- **A nonzero affine point is `.some`.** The case split on `Affine.Point`'s two constructors,
packaged as an existential: one `obtain` yields the coordinates, the nonsingularity certificate,
and the equation identifying the point with `.some` of them — the last being what consumers go on
to rewrite with. -/
theorem exists_eq_some_of_ne_zero {P : W.Point} (hP : P ≠ 0) :
    ∃ x y, ∃ hns : W.Nonsingular x y, P = .some _ _ hns :=
  ⟨_, _, nonsingular_coords hP, (some_coords hP).symm⟩

/-- A point equal to `(x', y')` is the affine point `(x, y)` whenever `x' = x` and `y' = y`; the
nonsingularity proof is transported along the equations. This lets a computation of a point's
coordinates choose the normal form in which they are stated. -/
theorem exists_eq_some_of_eq {Q : W.Point} {x y x' y' : R} {h : W.Nonsingular x' y'}
    (hQ : Q = .some x' y' h) (hx : x' = x) (hy : y' = y) :
    ∃ h : W.Nonsingular x y, Q = .some x y h := by
  subst hx hy
  exact ⟨h, hQ⟩

/-- **Two nonzero points with the same two affine coordinates are equal.** -/
theorem eq_of_coords {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : xCoord P = xCoord Q) (hy : yCoord P = yCoord Q) : P = Q := by
  rw [← some_coords hP, ← some_coords hQ]
  simp only [hx, hy]

@[simp]
theorem xCoord_neg (P : W.Point) : xCoord (-P) = xCoord P := by
  cases P <;> simp [← Point.zero_def]

/-- **The `y`-coordinate of the negation of a nonzero point.** -/
@[simp]
theorem yCoord_neg {P : W.Point} (hP : P ≠ 0) :
    yCoord (-P) = W.negY (xCoord P) (yCoord P) := by
  obtain ⟨x, y, h, rfl⟩ := exists_eq_some_of_ne_zero hP
  simp

/-- **Two nonzero points have the same `x`-coordinate exactly when they are equal or opposite**,
over a field. -/
theorem xCoord_eq_xCoord_iff {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Affine F}
    {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) : xCoord P = xCoord Q ↔ P = Q ∨ P = -Q := by
  conv_rhs => rw [← some_coords hP, ← some_coords hQ]
  exact X_eq_iff

open Finset in
/-- **At most two points of a `Finset` share an abscissa**, over a field: Mathlib's `Point.xRep`
determines a point up to sign. -/
theorem card_filter_xRep_le_two {F : Type*} [Field F] [DecidableEq F]
    {W : _root_.WeierstrassCurve.Affine F} (s : Finset W.Point) (b : Fin 2 → F) :
    #{P ∈ s | P.xRep = b} ≤ 2 := by
  rcases eq_empty_or_nonempty {P ∈ s | P.xRep = b} with h | ⟨Q, hQ⟩
  · simp [h]
  · -- every point of the fibre is `Q` or `-Q`
    have hsub : {P ∈ s | P.xRep = b} ⊆ {Q, -Q} := fun P hP ↦ by
      simpa using xRep_eq_xRep_iff.mp ((mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm)
    exact (card_le_card hsub).trans card_le_two

variable {S F K : Type*} [CommRing S] [Field F] [Field K] [Algebra R S] [Algebra R F]
  [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [DecidableEq F] [DecidableEq K]

/-- **The `x`-coordinate commutes with `Point.map`.** The point at infinity needs no exception:
both sides are `0` there. -/
@[simp]
theorem xCoord_map (f : F →ₐ[S] K) (P : (W⁄F).toAffine.Point) :
    xCoord (Point.map f P) = f (xCoord P) := by
  cases P <;> simp [← Point.zero_def, Point.map_some]

/-- **The `y`-coordinate commutes with `Point.map`.** -/
@[simp]
theorem yCoord_map (f : F →ₐ[S] K) (P : (W⁄F).toAffine.Point) :
    yCoord (Point.map f P) = f (yCoord P) := by
  cases P <;> simp [← Point.zero_def, Point.map_some]

/-- **An endomorphism of the field fixes a point exactly when it fixes both coordinates.** The
point at infinity also satisfies the criterion, since its coordinate accessors are zero. -/
theorem map_eq_self_iff (f : F →ₐ[S] F) (P : (W⁄F).toAffine.Point) :
    Point.map f P = P ↔ f (xCoord P) = xCoord P ∧ f (yCoord P) = yCoord P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h => simp [Point.map_some]

/-- A point descends along a field embedding exactly when both coordinates lie in its image.
The point at infinity also satisfies the criterion, since its coordinate accessors are zero. -/
@[simp]
theorem exists_map_eq_iff (P : (W⁄K).toAffine.Point) (f : F →ₐ[S] K) :
    (∃ Q : (W⁄F).toAffine.Point, Point.map f Q = P) ↔
      xCoord P ∈ Set.range f ∧ yCoord P ∈ Set.range f := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨⟨xCoord Q, (xCoord_map f Q).symm⟩, ⟨yCoord Q, (yCoord_map f Q).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    by_cases hP : P = 0
    · exact ⟨0, (Point.map_zero f).trans hP.symm⟩
    have hns : (W⁄F).toAffine.Nonsingular x y :=
      (W.baseChange_nonsingular f.injective x y).mp
        (by simpa only [hx, hy] using nonsingular_coords hP)
    refine ⟨some x y hns, ?_⟩
    rw [Point.map_some]
    exact eq_of_coords (by simp) hP hx hy

section Cast

/-- Transport of affine points along an equality of Weierstrass curves fixes the point at
infinity. Mathlib's `AddEquiv.cast` and `Equiv.cast` both reduce to this `cast`. -/
lemma cast_zero {V V' : WeierstrassCurve R} (h : V = V') :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) 0 = 0 := by
  subst h; rfl

/-- Transport of affine points along an equality of Weierstrass curves keeps the coordinates of
a point. Mathlib's `AddEquiv.cast` and `Equiv.cast` both reduce to this `cast`. It is used by
the variable-change and quadratic-twist point isomorphisms and by the base-change point map
`WeierstrassCurve.Affine.pointMap` (`Affine/BaseChange.lean`). -/
lemma cast_some {V V' : WeierstrassCurve R} (h : V = V') {x y : R}
    (hns : V.toAffine.Nonsingular x y) :
    cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) (some x y hns)
      = some x y (h ▸ hns) := by
  subst h; rfl

/-- Transport of affine points along an equality of Weierstrass curves keeps the `x`-coordinate,
the point at infinity included. Mathlib's `AddEquiv.cast` and `Equiv.cast` both reduce to this
`cast`. -/
lemma xCoord_cast {V V' : WeierstrassCurve R} (h : V = V') (P : V.toAffine.Point) :
    xCoord (cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) P) = xCoord P := by
  subst h; rfl

/-- Transport of affine points along an equality of Weierstrass curves keeps the `y`-coordinate,
the point at infinity included. Mathlib's `AddEquiv.cast` and `Equiv.cast` both reduce to this
`cast`. -/
lemma yCoord_cast {V V' : WeierstrassCurve R} (h : V = V') (P : V.toAffine.Point) :
    yCoord (cast (congrArg (fun V : WeierstrassCurve R ↦ V.toAffine.Point) h) P) = yCoord P := by
  subst h; rfl

end Cast

end WeierstrassCurve.Affine.Point
