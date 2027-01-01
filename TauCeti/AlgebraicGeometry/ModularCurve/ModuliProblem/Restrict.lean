/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.ChangeOfBase
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.CategoryTheory.Adjunction.Representable
import TauCeti.CategoryTheory.Yoneda

/-!
# Restriction of moduli problems along a morphism of base schemes

Let `p : B' ⟶ B` be a morphism of schemes. A moduli problem `𝒫` over `Ell/B` restricts to the
moduli problem `(E/S) ↦ 𝒫(E/S)` over `Ell/B'` (`ModuliProblem.restrict`), where `S` is regarded as
a `B`-scheme through `p`. If `𝒫` is relatively representable, so is its restriction, by the same
schemes (`RelRepData.restrict`), and if `𝒫` is represented by an object `U` of `Ell/B`, then its
restriction is represented by the base change of `U` (`ModuliProblem.restrictRepresentableBy`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.restrict P p`: the restriction to `Ell/B'`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.restrictCompIso`: restriction along a composite of two
  morphisms is the composite of the two restrictions.
* `TauCeti.AlgebraicGeometry.ModuliProblem.restrictAction`: the action on the restriction induced by
  an action on `𝒫`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.restrict`: relative-representability data of
  the restriction.
* `TauCeti.AlgebraicGeometry.ModuliProblem.restrictRepresentableBy`: the restriction of a problem
  represented by `U` is represented by the base change of `U`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §4.13: moduli problems and
  extension of scalars.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry

variable {B B' : Scheme.{u}}

namespace ModuliProblem

/-- The **restriction** of a moduli problem over `Ell/B` along `p : B' ⟶ B`: the level structures on
an elliptic curve over a `B'`-scheme `S` are those over `S ⟶ B' ⟶ B`. -/
abbrev restrict (P : ModuliProblem B) (p : B' ⟶ B) : ModuliProblem B' :=
  (EllObj.map p).op ⋙ P

variable {P : ModuliProblem B} (p : B' ⟶ B)

/-- The presheaf on `Sch/S` attached to the restriction of `P` and an object `(E/S)` of `Ell/B'` is
the one attached to `P` and `(E/S)`. -/
noncomputable def restrictFibreIso (P : ModuliProblem B) (X : EllObj B') :
    (P.restrict p).fibre X ≅ P.fibre ((EllObj.map p).obj X) :=
  Functor.isoWhiskerRight (NatIso.op (X.baseChangeFunctorCompMapIso p)).symm P

/-- The components of `restrictFibreIso` are the maps of `P` along the components of
`EllObj.baseChangeFunctorCompMapIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictFibreIso_hom_app (P : ModuliProblem B) (X : EllObj B') (T : (Over X.base)ᵒᵖ) :
    (P.restrictFibreIso p X).hom.app T =
      P.map ((X.baseChangeFunctorCompMapIso p).inv.app T.unop).op :=
  (rfl)

/-- The components of the inverse of `restrictFibreIso` are the maps of `P` along the components of
`EllObj.baseChangeFunctorCompMapIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictFibreIso_inv_app (P : ModuliProblem B) (X : EllObj B') (T : (Over X.base)ᵒᵖ) :
    (P.restrictFibreIso p X).inv.app T =
      P.map ((X.baseChangeFunctorCompMapIso p).hom.app T.unop).op :=
  (rfl)

/-- Restriction along `p : B' ⟶ B` and then along `q : B'' ⟶ B'` is restriction along their
composite `r`. -/
def restrictCompIso (P : ModuliProblem B) {B'' : Scheme.{u}} {q : B'' ⟶ B'} {p : B' ⟶ B}
    {r : B'' ⟶ B} (h : q ≫ p = r) : (P.restrict p).restrict q ≅ P.restrict r :=
  Functor.isoWhiskerRight (NatIso.op (EllObj.mapCompIso h)).symm P

/-- The components of `restrictCompIso` are the maps of `P` along the components of
`EllObj.mapCompIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictCompIso_hom_app (P : ModuliProblem B) {B'' : Scheme.{u}} {q : B'' ⟶ B'}
    {p : B' ⟶ B} {r : B'' ⟶ B} (h : q ≫ p = r) (X : (EllObj B'')ᵒᵖ) :
    (P.restrictCompIso h).hom.app X = P.map ((EllObj.mapCompIso h).inv.app X.unop).op :=
  (rfl)

/-- The components of the inverse of `restrictCompIso` are the maps of `P` along the components of
`EllObj.mapCompIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictCompIso_inv_app (P : ModuliProblem B) {B'' : Scheme.{u}} {q : B'' ⟶ B'}
    {p : B' ⟶ B} {r : B'' ⟶ B} (h : q ≫ p = r) (X : (EllObj B'')ᵒᵖ) :
    (P.restrictCompIso h).inv.app X = P.map ((EllObj.mapCompIso h).hom.app X.unop).op :=
  (rfl)

/-- Let `s` be a level structure on `Y`. Pulling it back to the base change of `Y`, and then along
an arrow `k` of `Ell/B'` to this base change, is pulling it back along the composite of `k` with the
projection to `Y`. -/
theorem restrict_map_pullbackHom {X : EllObj B'} {Y : EllObj B} (k : X ⟶ Y.pullback p)
    (s : P.obj (op Y)) :
    (P.restrict p).map k.op (P.map (Y.pullbackHom p).op s) =
      P.map ((EllObj.map p).map k ≫ Y.pullbackHom p).op s := by
  rw [op_comp, Functor.map_comp_apply]
  -- `(P.restrict p).map k.op` is `P.map ((EllObj.map p).map k).op` by definition of `restrict`
  rfl

/-- Let `k` be the arrow to the base change of `Y` which corresponds to an arrow `f` to `Y`. The
pullback along `k` of the level structure which `s` induces on the base change is the pullback of
`s` along `f`. -/
theorem restrict_map_pullbackHomEquiv_symm {X : EllObj B'} {Y : EllObj B}
    (f : (EllObj.map p).obj X ⟶ Y) (s : P.obj (op Y)) :
    (P.restrict p).map ((EllObj.pullbackHomEquiv p X Y).symm f).op
        (P.map (Y.pullbackHom p).op s) = P.map f.op s := by
  rw [restrict_map_pullbackHom, EllObj.map_pullbackHomEquiv_symm_comp_pullbackHom]

/-- An action of `H` on a moduli problem over `Ell/B` induces an action on its restriction. -/
def restrictAction {H : Type w} [Monoid H] (ρ : H →* Aut P) : H →* Aut (P.restrict p) :=
  (((Functor.whiskeringLeft _ _ _).obj (EllObj.map p).op).mapAut P).comp ρ

/-- An element acts on the restriction of `P` by the restriction of its action on `P`. -/
@[simp]
theorem restrictAction_asIso_hom {H : Type w} [Monoid H] (ρ : H →* Aut P) (h : H) :
    (restrictAction p ρ h).asIso.hom = Functor.whiskerLeft (EllObj.map p).op (ρ h).asIso.hom :=
  (rfl)

/-- The inverse of an element acts on the restriction of `P` by the restriction of the inverse of
its action on `P`. -/
@[simp]
theorem restrictAction_asIso_inv {H : Type w} [Monoid H] (ρ : H →* Aut P) (h : H) :
    (restrictAction p ρ h).asIso.inv = Functor.whiskerLeft (EllObj.map p).op (ρ h).asIso.inv :=
  (rfl)

/-- The restriction of a relatively representable problem is relatively representable, by the same
schemes. -/
-- This is exposed because `restrict_representableBy` below and the lemmas on the morphisms of
-- representing schemes (`RelRepData.mapRep_restrict`, `RelRepData.schemeAction_restrict`) only
-- typecheck if `(D.restrict p).rep X` unfolds to `D.rep ((EllObj.map p).obj X)`.
@[expose]
noncomputable def RelRepData.restrict (D : P.RelRepData) : (P.restrict p).RelRepData where
  rep X := D.rep ((EllObj.map p).obj X)
  representableBy X := (D.representableBy _).ofIso (P.restrictFibreIso p X).symm

/-- The restriction of a problem is represented by the same schemes. -/
@[simp]
theorem RelRepData.restrict_rep (D : P.RelRepData) (X : EllObj B') :
    (D.restrict p).rep X = D.rep ((EllObj.map p).obj X) :=
  (rfl)

/-- The bijections which exhibit the schemes representing `P` as representing its restriction are
those for `P`, transported along `restrictFibreIso`. -/
theorem RelRepData.restrict_representableBy (D : P.RelRepData) (X : EllObj B') :
    (D.restrict p).representableBy X =
      (D.representableBy _).ofIso (P.restrictFibreIso p X).symm :=
  (rfl)

/-- A property of all the structure morphisms of a relatively representable problem passes to its
restriction. -/
theorem RelRepData.HasProperty.restrict {D : P.RelRepData} {W : MorphismProperty Scheme.{u}}
    (h : D.HasProperty W) : (D.restrict p).HasProperty W :=
  (hasProperty_iff _).2 fun X ↦ by
    rw [D.restrict_rep]
    exact (hasProperty_iff _).1 h ((EllObj.map p).obj X)

/-- **Representing objects commute with change of the base scheme.** If `P` is represented by the
object `U` of `Ell/B`, then its restriction to `Ell/B'` along `p : B' ⟶ B` is represented by the
base change of `U` along `p`. An arrow `k` to this base change corresponds to the level structure
classified by the composite of `k` with the projection to `U`. -/
noncomputable def restrictRepresentableBy {U : EllObj B} (R : P.RepresentableBy U) :
    (P.restrict p).RepresentableBy (U.pullback p) :=
  -- `U.pullback p` is `(EllObj.pullbackFunctor p).obj U` by definition
  (EllObj.mapPullbackAdj p).representableByComp R

/-- The bijection of `restrictRepresentableBy` sends an arrow to the level structure classified by
its composite with the projection of the base change. -/
@[simp]
theorem restrictRepresentableBy_homEquiv {U : EllObj B} (R : P.RepresentableBy U) {X : EllObj B'}
    (k : X ⟶ U.pullback p) :
    (restrictRepresentableBy p R).homEquiv k =
      R.homEquiv ((EllObj.map p).map k ≫ U.pullbackHom p) :=
  (Adjunction.representableByComp_homEquiv_apply _ _ _).trans <| congrArg R.homEquiv <| by
    rw [EllObj.mapPullbackAdj_homEquiv]
    -- the inverse of `(pullbackHomEquiv p X U).symm` is `pullbackHomEquiv p X U` by definition;
    -- `Equiv.symm_symm` does not rewrite here, as the target is typed as
    -- `(pullbackFunctor p).obj U`
    exact EllObj.pullbackHomEquiv_apply p k

/-- Let `P` be represented by `U`, and let `e` identify its restriction along `p` with a problem
`P'` over `Ell/B'`. If an arrow `k` to the base change of `U` classifies a `P'`-structure, then its
composite with the projection to `U` classifies the corresponding `P`-structure. -/
theorem homEquiv_map_comp_pullbackHom {U : EllObj B} (R : P.RepresentableBy U)
    {P' : ModuliProblem B'} (e : P.restrict p ≅ P') {X : EllObj B'} (k : X ⟶ U.pullback p) :
    R.homEquiv ((EllObj.map p).map k ≫ U.pullbackHom p) =
      e.inv.app (op X) (((restrictRepresentableBy p R).ofIso e).homEquiv k) := by
  rw [Functor.RepresentableBy.ofIso_homEquiv_apply, restrictRepresentableBy_homEquiv]
  exact (Iso.hom_inv_id_app_apply e (op X) _).symm

end ModuliProblem

end TauCeti.AlgebraicGeometry
