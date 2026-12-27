/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic

/-!
# Weierstrass curves with an ordered pair of points

A framed Weierstrass curve over a commutative ring `R` is a Weierstrass curve `W` together with an
ordered pair `(P, Q)` of elements of its point group `W⟮R⟯`
(`TauCeti.FramedWeierstrassCurve`). Changes of variables act on framed curves as on pointed
curves, moving both points at once: `C` sends `(W, P, Q)` to `(C • W, P', Q')`, where `P'` and
`Q'` are the points of `C • W` that the change of variables carries to `P` and `Q`. The orbits
are therefore the isomorphism classes of framed curves, an isomorphism of Weierstrass curves being
required to carry the first point to the first point and the second to the second.

Over a field in which `N` is invertible, a pair `(P, Q)` of `N`-torsion points of an elliptic curve
whose Weil pairing is a primitive `N`-th root of unity is a basis of `E[N]`, so it is a full
level-`N` structure. The sub-action of the frames with prescribed Weil pairing is
`TauCeti.FramedWeierstrassCurve.weilPairingEq`, in
`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Framed`.

Forgetting one of the two points gives a pointed curve, and both forgetful maps commute with
changes of variables (`TauCeti.FramedWeierstrassCurve.toPointedFst_smul` and
`TauCeti.FramedWeierstrassCurve.toPointedSnd_smul`). A framed curve is determined by its two
pointed curves (`TauCeti.FramedWeierstrassCurve.ext_toPointed`), which lets statements about
changes of variables on framed curves be reduced to the pointed case.

## Main definitions

* `TauCeti.FramedWeierstrassCurve R`: a Weierstrass curve over `R` with an ordered pair of points.
* `TauCeti.FramedWeierstrassCurve.instMulActionVariableChange`: the action of changes of variables.
* `TauCeti.FramedWeierstrassCurve.toPointedFst`, `TauCeti.FramedWeierstrassCurve.toPointedSnd`:
  the pointed curves obtained by retaining one of the two points.
-/

public section

namespace TauCeti

open WeierstrassCurve WeierstrassCurve.Affine.Point

/-- A **framed Weierstrass curve** over `R`: a Weierstrass curve together with an ordered pair of
points of its point group. -/
structure FramedWeierstrassCurve (R : Type*) [CommRing R] where
  /-- The underlying Weierstrass curve. -/
  curve : WeierstrassCurve R
  /-- The first point of the frame. -/
  fst : curve.toAffine.Point
  /-- The second point of the frame. -/
  snd : curve.toAffine.Point

namespace FramedWeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The pointed curve obtained from a framed curve by retaining its first point. -/
def toPointedFst (X : FramedWeierstrassCurve R) : PointedWeierstrassCurve R :=
  ⟨X.curve, X.fst⟩

/-- The pointed curve obtained from a framed curve by retaining its second point. -/
def toPointedSnd (X : FramedWeierstrassCurve R) : PointedWeierstrassCurve R :=
  ⟨X.curve, X.snd⟩

/-- The defining equation of `TauCeti.FramedWeierstrassCurve.toPointedFst`. -/
theorem toPointedFst_def (X : FramedWeierstrassCurve R) : X.toPointedFst = ⟨X.curve, X.fst⟩ :=
  (rfl)

/-- The defining equation of `TauCeti.FramedWeierstrassCurve.toPointedSnd`. -/
theorem toPointedSnd_def (X : FramedWeierstrassCurve R) : X.toPointedSnd = ⟨X.curve, X.snd⟩ :=
  (rfl)

@[simp]
theorem toPointedFst_curve (X : FramedWeierstrassCurve R) : X.toPointedFst.curve = X.curve :=
  (rfl)

@[simp]
theorem toPointedSnd_curve (X : FramedWeierstrassCurve R) : X.toPointedSnd.curve = X.curve :=
  (rfl)

@[simp]
theorem toPointedFst_mk (W : WeierstrassCurve R) (P Q : W.toAffine.Point) :
    (⟨W, P, Q⟩ : FramedWeierstrassCurve R).toPointedFst = ⟨W, P⟩ :=
  (rfl)

@[simp]
theorem toPointedSnd_mk (W : WeierstrassCurve R) (P Q : W.toAffine.Point) :
    (⟨W, P, Q⟩ : FramedWeierstrassCurve R).toPointedSnd = ⟨W, Q⟩ :=
  (rfl)

/-- A framed curve is determined by the pointed curves obtained by retaining either point. -/
theorem ext_toPointed {X Y : FramedWeierstrassCurve R} (h₁ : X.toPointedFst = Y.toPointedFst)
    (h₂ : X.toPointedSnd = Y.toPointedSnd) : X = Y := by
  obtain ⟨W, P, Q⟩ := X
  obtain ⟨W', P', Q'⟩ := Y
  obtain ⟨rfl, hP⟩ := PointedWeierstrassCurve.mk.inj h₁
  obtain ⟨-, hQ⟩ := PointedWeierstrassCurve.mk.inj h₂
  exact (mk.injEq _ _ _ _ _ _).mpr ⟨rfl, hP, hQ⟩

/-- Framed curves with the same underlying curve are equal exactly when their first points and
their second points are. -/
theorem mk_inj {W : WeierstrassCurve R} {P Q P' Q' : W.toAffine.Point} :
    (⟨W, P, Q⟩ : FramedWeierstrassCurve R) = ⟨W, P', Q'⟩ ↔ P = P' ∧ Q = Q' := by
  simp

/-- A framed curve whose curve is `W` has the form `(W, P, Q)`. -/
theorem exists_eq_mk {X : FramedWeierstrassCurve R} {W : WeierstrassCurve R}
    (h : X.curve = W) : ∃ P Q : W.toAffine.Point, X = ⟨W, P, Q⟩ := by
  cases X
  subst h
  exact ⟨_, _, rfl⟩

/-- Changes of variables act on framed curves: `C` sends `(W, P, Q)` to `(C • W, P', Q')`, where
`P'` and `Q'` are the points of `C • W` that `(x, y) ↦ (u²x + r, u³y + u²sx + t)` carries to `P`
and `Q`. -/
instance instSMulVariableChange : SMul (VariableChange R) (FramedWeierstrassCurve R) where
  smul C X := ⟨C • X.curve, (equivVariableChange X.curve C).symm X.fst,
    (equivVariableChange X.curve C).symm X.snd⟩

variable (C : VariableChange R) (X : FramedWeierstrassCurve R)

@[simp]
theorem smul_curve : (C • X).curve = C • X.curve := rfl

theorem smul_fst : (C • X).fst = (equivVariableChange X.curve C).symm X.fst := rfl

theorem smul_snd : (C • X).snd = (equivVariableChange X.curve C).symm X.snd := rfl

/-- A change of variables acts on a framed curve `(W, P, Q)` by `(C • W, P', Q')`, with `P'` and
`Q'` the points of `C • W` carried to `P` and `Q`. -/
theorem smul_mk (W : WeierstrassCurve R) (P Q : W.toAffine.Point) :
    C • (⟨W, P, Q⟩ : FramedWeierstrassCurve R) =
      ⟨C • W, (equivVariableChange W C).symm P, (equivVariableChange W C).symm Q⟩ :=
  (rfl)

/-- Retaining the first point commutes with changes of variables. -/
@[simp]
theorem toPointedFst_smul : (C • X).toPointedFst = C • X.toPointedFst :=
  (rfl)

/-- Retaining the second point commutes with changes of variables. -/
@[simp]
theorem toPointedSnd_smul : (C • X).toPointedSnd = C • X.toPointedSnd :=
  (rfl)

/-- **Changes of variables act on framed curves**, the action of `C * C'` being that of `C'`
followed by that of `C`. -/
instance instMulActionVariableChange :
    MulAction (VariableChange R) (FramedWeierstrassCurve R) where
  one_smul X := ext_toPointed (by rw [toPointedFst_smul, one_smul])
    (by rw [toPointedSnd_smul, one_smul])
  mul_smul C C' X := ext_toPointed (by simp only [toPointedFst_smul, mul_smul])
    (by simp only [toPointedSnd_smul, mul_smul])

end FramedWeierstrassCurve

end TauCeti
