/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Marked Weierstrass equations as level structures

Let `K` be a commutative ring and `N ≥ 1`. A `μ_N`-marked Weierstrass curve `(W, α)` over a
`K`-algebra `A` is the same as an elliptic Weierstrass equation `W` over `A` with a structure of the
moduli problem `multiplicativeLevel` on its elliptic curve, as an object of `Ell/K`. This file gives
the two directions and shows that they are compatible with pullback.

## Main definitions

* `TauCeti.MuMarkedWeierstrassCurve.level`: the level structure given by the marking.
* `TauCeti.MuMarkedWeierstrassCurve.ofLevel`: the marked equation given by an equation and a level
  structure.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.level_pullback`: the level structure of a pullback of a marked
  equation is the pullback of its level structure.
* `TauCeti.MuMarkedWeierstrassCurve.ofLevel_map`: the pullback of level structures along an arrow
  between equations is base change followed by a change of variables.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.ModuliProblem AlgebraicGeometry.EllObj

noncomputable section

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N]

namespace MuMarkedWeierstrassCurve

variable {A : Type u} [CommRing A] [Algebra K A]

variable (K) in
/-- The multiplicative level structure on the elliptic curve of a marked equation given by its
marking. -/
def level (X : MuMarkedWeierstrassCurve A N) :
    (multiplicativeLevel (Spec (.of K)) N).obj (op (X.curve.toEllObjOver K)) :=
  (multiplicativeLevelEquiv (X.curve.toEllObjOver K)).symm
    ⟨X.marking, X.isMonHom, X.isClosedImmersion⟩

-- The body is exposed since the statements of `ofLevel_marking` and `level_ofLevel` typecheck only
-- if the curve of `ofLevel W α` unfolds to `W`.
/-- The marked equation given by an equation `W` and a multiplicative level structure on its
elliptic curve. -/
@[expose, simps curve marking]
def ofLevel (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    MuMarkedWeierstrassCurve A N where
  curve := W
  marking := (multiplicativeLevelEquiv _ α).val
  isMonHom := (multiplicativeLevelEquiv _ α).property.1
  isClosedImmersion := (multiplicativeLevelEquiv _ α).property.2

/-- The marking recovered from the level structure of a marked equation. -/
@[simp]
theorem multiplicativeLevelEquiv_level (X : MuMarkedWeierstrassCurve A N) :
    (multiplicativeLevelEquiv (X.curve.toEllObjOver K) (X.level K)).val = X.marking := by
  simp [level]

/-- A marked equation is recovered from its level structure. -/
@[simp]
theorem ofLevel_level (X : MuMarkedWeierstrassCurve A N) : ofLevel X.curve (X.level K) = X := by
  simp [ofLevel, level]

/-- A level structure is recovered from its marked equation. -/
@[simp]
theorem level_ofLevel (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    (ofLevel W α).level K = α :=
  (multiplicativeLevelEquiv (W.toEllObjOver K)).symm_apply_apply α

/-- A level structure on the curve of `W` is determined by its marked equation. -/
theorem ofLevel_injective (W : WeierstrassCurve A) [W.IsElliptic] :
    Function.Injective (ofLevel (K := K) (N := N) W) := fun _ _ h ↦ by
  simp only [ofLevel, mk_inj] at h
  exact (multiplicativeLevelEquiv _).injective (Subtype.ext h)

-- The curve of `X.pullback V _ _` is `V` by unfolding, so both sides are level structures on `V`.
/-- The level structure of the pullback of a marked equation along an arrow `f` of `Ell/K` is the
pullback of its level structure along `f`. -/
theorem level_pullback {A' : Type u} [CommRing A'] [Algebra K A'] (X : MuMarkedWeierstrassCurve A N)
    {V : WeierstrassCurve A'} [V.IsElliptic] (f : V.toEllObjOver K ⟶ X.curve.toEllObjOver K) :
    (X.pullback V f.isPullback f.zero_total).level K =
      (multiplicativeLevel (Spec (.of K)) N).map f.op (X.level K) := by
  refine (multiplicativeLevelEquiv (V.toEllObjOver K)).injective (Subtype.ext ?_)
  rw [multiplicativeLevelEquiv_map, multiplicativeLevelEquiv_level]
  exact (multiplicativeLevelEquiv_level (K := K) (X.pullback V f.isPullback f.zero_total)).trans
    (X.pullback_marking f.isPullback f.zero_total)

/-- **Pullback of level structures between equations.** The pullback of a level structure `α` on the
curve of `W` along the arrow given by `φ : A →ₐ[K] A'` and a change of variables `C` is the base
change of `(W, α)` along `φ`, followed by `C`. -/
@[simp]
theorem ofLevel_map {A' : Type u} [CommRing A'] [Algebra K A'] {W : WeierstrassCurve A}
    [W.IsElliptic] {V : WeierstrassCurve A'} [V.IsElliptic] {φ : A →ₐ[K] A'}
    {C : VariableChange A'} (hC : C • W.map (φ : A →+* A') = V)
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    ofLevel V ((multiplicativeLevel (Spec (.of K)) N).map (equationArrow (φ : A →+* A') C hC
      (Spec.map_algHom_comp_map_algebraMap φ)).op α) = C • (ofLevel W α).map φ := by
  let f := equationArrow (φ : A →+* A') C hC (Spec.map_algHom_comp_map_algebraMap φ)
  have h : f.total ≫ W.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ projModelHom (φ : A →+* A') C hC := by simp [f]
  have hα := level_pullback (K := K) (ofLevel W α) f
  rw [level_ofLevel] at hα
  -- the curve of the pullback is `V` by unfolding; rewriting it with `pullback_curve` would change
  -- the type of the level structure
  exact (congrArg (ofLevel V) hα.symm).trans ((ofLevel_level _).trans
    ((ofLevel W α).pullback_eq_smul_map f.isPullback f.zero_total hC h))

end MuMarkedWeierstrassCurve

end

end TauCeti
