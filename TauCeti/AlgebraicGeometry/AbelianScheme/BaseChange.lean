/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.CommGrp
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Endomorphism
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Base change of commutative abelian schemes and their global functions

A commutative group scheme over `S` is a commutative group object of `Over S`, and an action of
a commutative ring `O` on it is a ring homomorphism from `O` to its endomorphism ring, which is
a ring because commutative group objects form a preadditive category
(`CategoryTheory.CommGrp.instPreadditive`). This file shows that both pass to base change along
any `f : T ⟶ S`:

* `TauCeti.AlgebraicGeometry.AbelianScheme.isCommMonObj_baseChange`: the base change of a
  commutative abelian scheme is commutative, and its commutative group object is the image of
  that of `A` under the pullback functor
  (`TauCeti.AlgebraicGeometry.AbelianScheme.commGrpMk_baseChange_toOver`);
* an action `ρ : O →+* End (CommGrp.mk A.toOver)` induces the action
  `(TauCeti.GroupScheme.endBaseChange f A.toOver).comp ρ` on the base change, where
  `TauCeti.GroupScheme.endBaseChange` is base change as a ring homomorphism of endomorphism rings
  of commutative group schemes; its target is `End (CommGrp.mk (A.baseChange f).toOver)` by
  definition. The base change of an equivariant homomorphism is equivariant
  (`TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange_comp_map`).

It also shows that the regular functions on the base change `A ×_K T` of an abelian scheme `A` over
a field `K` are the regular functions on `T`
(`TauCeti.AlgebraicGeometry.AbelianScheme.isIso_app_baseChange_toOver_hom`), and that a regular
function on the base change `A ×_K T` of an abelian scheme `A` over a field `K` takes equal values
at any two points of `A ×_K T` with the same image in `T`
(`TauCeti.AlgebraicGeometry.AbelianScheme.appTop_eq_of_comp_snd_eq`). This is the case of
`TauCeti.AlgebraicGeometry.appTop_eq_of_comp_snd_eq`, for quasi-compact quasi-separated schemes over
a field with constant global functions: the structure morphism of `A` is proper, and smooth with
geometrically connected fibres, hence geometrically integral, so the global functions of `A` are
constant (`AlgebraicGeometry.Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral`).

## References

* The statements follow the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.ModuleObj`, `New.IsAbelianScheme`,
  `New.Variety.hasConstFunctions_of_isPullback`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Obj

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianScheme

universe u

variable {S T : Scheme.{u}}

/-- The base change of a commutative abelian scheme is commutative. -/
instance isCommMonObj_baseChange (A : AbelianScheme S) [IsCommMonObj A.toOver] (f : T ⟶ S) :
    IsCommMonObj (A.baseChange f).toOver :=
  inferInstanceAs (IsCommMonObj ((Over.pullback f).obj A.toOver))

/-- The commutative group object underlying the base change of a commutative abelian scheme is
the image of the commutative group object of `A` under the pullback functor on commutative group
objects. -/
lemma commGrpMk_baseChange_toOver (A : AbelianScheme S) [IsCommMonObj A.toOver] (f : T ⟶ S) :
    CommGrp.mk (A.baseChange f).toOver = (Over.pullback f).mapCommGrp.obj (CommGrp.mk A.toOver) :=
  (rfl)

section Hom

variable {A B : AbelianScheme S} [IsCommMonObj A.toOver] [IsCommMonObj B.toOver] (s : T ⟶ S)

/-- Base change of homomorphisms of commutative abelian schemes is the pullback functor on
commutative group objects. -/
theorem homEquivCommGrp_baseChangeFunctor_map (u : A ⟶ B) :
    homEquivCommGrp (A.baseChange s) (B.baseChange s) ((baseChangeFunctor s).map u) =
      (Over.pullback s).mapCommGrp.map (homEquivCommGrp A B u) :=
  -- The two sides are morphisms between the same objects by `commGrpMk_baseChange_toOver`, which
  -- holds by definition but not reducibly, so `rw` does not apply across this identification.
  CommGrp.hom_ext _ _ <| (homEquivCommGrp_apply_hom_hom_hom _).trans <|
    (toOverHom_baseChangeFunctor_map s u).trans <|
      (congrArg (Over.pullback s).map (homEquivCommGrp_apply_hom_hom_hom u).symm).trans
        ((Over.pullback s).mapCommGrp_map_hom_hom_hom _).symm

/-- The pullback functor on commutative group objects takes a commutative square of homomorphisms of
commutative abelian schemes to a commutative square, whose objects are here written as the
commutative group objects of the base changes. -/
theorem mapCommGrp_map_comp_eq_comp_of_eq {C D : AbelianScheme S} [IsCommMonObj C.toOver]
    [IsCommMonObj D.toOver] {a : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver}
    {b : CommGrp.mk B.toOver ⟶ CommGrp.mk D.toOver} {c : CommGrp.mk A.toOver ⟶ CommGrp.mk C.toOver}
    {d : CommGrp.mk C.toOver ⟶ CommGrp.mk D.toOver} (h : a ≫ b = c ≫ d) :
    CategoryStruct.comp (X := CommGrp.mk (A.baseChange s).toOver)
        (Y := CommGrp.mk (B.baseChange s).toOver) (Z := CommGrp.mk (D.baseChange s).toOver)
        ((Over.pullback s).mapCommGrp.map a) ((Over.pullback s).mapCommGrp.map b) =
      CategoryStruct.comp (Y := CommGrp.mk (C.baseChange s).toOver)
        ((Over.pullback s).mapCommGrp.map c) ((Over.pullback s).mapCommGrp.map d) :=
  -- `CommGrp.mk (A.baseChange s).toOver` is the image of `CommGrp.mk A.toOver` under
  -- `(Over.pullback s).mapCommGrp` by definition (`commGrpMk_baseChange_toOver`), but not
  -- reducibly, so `rw` with `Functor.map_comp` does not apply to these composites.
  (Functor.map_comp _ _ _).symm.trans
    ((congrArg (Over.pullback s).mapCommGrp.map h).trans (Functor.map_comp _ _ _))

/-- The base change of an equivariant homomorphism is equivariant for the actions on the base
changes. -/
theorem endBaseChange_comp_map {R : Type*} [Semiring R] {ρ : R →+* End (CommGrp.mk A.toOver)}
    {τ : R →+* End (CommGrp.mk B.toOver)} (u : A ⟶ B)
    (hu : ∀ r, (ρ r).asHom ≫ homEquivCommGrp A B u = homEquivCommGrp A B u ≫ (τ r).asHom) (r : R) :
    (((GroupScheme.endBaseChange s A.toOver).comp ρ) r).asHom ≫
        homEquivCommGrp (A.baseChange s) (B.baseChange s) ((baseChangeFunctor s).map u) =
      homEquivCommGrp (A.baseChange s) (B.baseChange s) ((baseChangeFunctor s).map u) ≫
        (((GroupScheme.endBaseChange s B.toOver).comp τ) r).asHom := by
  rw [RingHom.comp_apply, RingHom.comp_apply, GroupScheme.endBaseChange_apply_asHom,
    GroupScheme.endBaseChange_apply_asHom, homEquivCommGrp_baseChangeFunctor_map]
  exact mapCommGrp_map_comp_eq_comp_of_eq s (hu r)

end Hom

/-- For an abelian scheme `A` over a field `K` and a scheme `T` over `K`, the functions on `A_T`
over an open subset `U` of `T` are the functions on `U`. -/
theorem isIso_app_baseChange_toOver_hom {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
    {T : Scheme.{u}} (q : T ⟶ Spec (.of K)) (U : T.Opens) :
    IsIso ((A.baseChange q).toOver.hom.app U) :=
  have : IsIso A.toOver.hom.appTop :=
    A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  isIso_app_of_isPullback_of_isIso_appTop (A.isPullback_baseChangeπ q) U

/-- **Regular functions on the base change of an abelian scheme over a field are constant along
the fibres.** For an abelian scheme `A` over a field `K` and a scheme `T` over `K`, a regular
function on `A ×_K T` takes equal values at any two points with the same image in `T`. -/
theorem appTop_eq_of_comp_snd_eq {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
    {T Y : Scheme.{u}} (g : T ⟶ Spec (.of K)) {u v : Y ⟶ pullback A.toOver.hom g}
    (h : u ≫ pullback.snd A.toOver.hom g = v ≫ pullback.snd A.toOver.hom g)
    (φ : Γ(pullback A.toOver.hom g, ⊤)) : u.appTop φ = v.appTop φ :=
  have : IsIso A.toOver.hom.appTop :=
    A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  AlgebraicGeometry.appTop_eq_of_comp_snd_eq A.toOver.hom g h φ

end AbelianScheme

end AlgebraicGeometry

end TauCeti
