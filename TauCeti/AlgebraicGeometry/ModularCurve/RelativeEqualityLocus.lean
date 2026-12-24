/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

/-!
# The open locus of equality of two unramified level structures

If the moduli problem over an elliptic curve is represented by an unramified
scheme, the base changes on which two structures agree are precisely the maps
into an open subscheme of the base.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} (D : P.RelRepData) (X : EllObj B)

/-- Two relatively representable level structures agree after base change exactly on
the maps with image in an open subset, whenever the representing scheme is unramified
over the base. -/
theorem exists_open_map_eq_iff [FormallyUnramified (D.rep X).hom]
    [LocallyOfFiniteType (D.rep X).hom] (a c : P.obj (op X)) :
    ∃ U : X.base.Opens, ∀ {T : Scheme.{u}} (f : T ⟶ X.base),
      P.map (X.baseChangeFunctorHom (Over.mk f)).op a =
        P.map (X.baseChangeFunctorHom (Over.mk f)).op c ↔ Set.range f ⊆ U := by
  let S := Over.mk (𝟙 X.base)
  let R := D.representableBy X
  let s (a : P.obj (op X)) : S ⟶ D.rep X :=
    R.homEquiv.symm (P.map (X.baseChangeFunctorHom S).op a)
  let t {T : Scheme.{u}} (f : T ⟶ X.base) : Over.mk f ⟶ S := Over.homMk f (by simp [S])
  have hequiv {T : Scheme.{u}} (f : T ⟶ X.base) (a : P.obj (op X)) :
      R.homEquiv (t f ≫ s a) = P.map (X.baseChangeFunctorHom (Over.mk f)).op a := by
    rw [R.homEquiv_comp]
    have hs : R.homEquiv (s a) = P.map (X.baseChangeFunctorHom S).op a :=
      R.homEquiv.apply_symm_apply _
    calc
      _ = (P.fibre X).map (t f).op (P.map (X.baseChangeFunctorHom S).op a) :=
        congrArg ((P.fibre X).map (t f).op) hs
      _ = _ := ?_
    change P.map (X.baseChangeFunctor.map (t f)).op (P.map (X.baseChangeFunctorHom S).op a) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
  let e := equalizer.ι (s a) (s c)
  have he : e.left = (equalizer (s a) (s c)).hom :=
    (Category.comp_id e.left).symm.trans (Over.w e)
  refine ⟨e.left.opensRange, fun {T} f ↦ ?_⟩
  have htf : P.map (X.baseChangeFunctorHom (Over.mk f)).op a =
      P.map (X.baseChangeFunctorHom (Over.mk f)).op c ↔ t f ≫ s a = t f ≫ s c :=
    ⟨fun h ↦ R.homEquiv.injective ((hequiv f a).trans (h.trans (hequiv f c).symm)),
      fun h ↦ (hequiv f a).symm.trans ((congrArg R.homEquiv h).trans (hequiv f c))⟩
  rw [htf]
  constructor
  · intro h
    let l := equalizer.lift (t f) h
    have hl : l.left ≫ e.left = f := congrArg Over.Hom.left (equalizer.lift_ι (t f) h)
    rw [← hl]
    rintro _ ⟨x, rfl⟩
    exact ⟨l.left x, rfl⟩
  · intro h
    let l := IsOpenImmersion.lift e.left f h
    have hl : l ≫ e.left = f := IsOpenImmersion.lift_fac e.left f h
    let k : Over.mk f ⟶ equalizer (s a) (s c) := Over.homMk l (he ▸ hl)
    have hk : k ≫ e = t f := Over.OverMorphism.ext hl
    rw [← hk, Category.assoc, Category.assoc, equalizer.condition]

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
