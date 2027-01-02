/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.CompositeRestriction

/-!
# Direct images of torsors on big sites

Let `J` be a topology on schemes, `f : Y ⟶ X` a morphism of schemes, and `G` a sheaf of groups on
the big `J`-site of `Y`. Its direct image `f_* G`, whose sections over `T` are `G(T ×_X Y)`, is the
Weil restriction of `G` along `f`. If base change along `f` preserves locally nonempty sheaves, for
instance if `f` is finite étale and `J` is the étale or the fppf topology
(`TauCeti.AlgebraicGeometry.FiniteEtale.Pushforward`), then `Q ↦ f_* Q` is a functor from
`G`-torsors on `Y` to `f_* G`-torsors on `X`. It is an equivalence if moreover presheaves of sets on
the big `J`-site of `Y` have sheafifications (`HasWeakSheafify`) and the morphisms which become
isomorphisms after sheafification are the locally bijective ones (`WEqualsLocallyBijective`).

This file also shows that the equivalence is compatible with composition of morphisms, and that it
is the identity when `f` is. Its compatibility with base change in `X`, and the resulting bijection
on isomorphisms over a base change, such as the modifications away from a closed subscheme, hold on
the slices of any site with pullbacks. They are
`CategoryTheory.Sheaf.Torsor.overPushforwardBaseChangeIso` and
`CategoryTheory.Sheaf.Torsor.overPushforwardIsoEquiv`, and apply to `f.torsorPushforward J G`, which
is the restriction of torsors along `Over.pullback f`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.torsorPushforward`: the direct image functor on torsors.
* `AlgebraicGeometry.Scheme.Hom.torsorPushforwardEquivalence`: it is an equivalence.
* `AlgebraicGeometry.Scheme.Hom.torsorPushforwardCompIso` and
  `AlgebraicGeometry.Scheme.torsorPushforwardIdIso`: direct images along composites and identities.

## References

* [Stacks Project, Section 21.4](https://stacks.math.columbia.edu/tag/03AG), for torsors under a
  sheaf of groups.
-/

public section

open CategoryTheory Limits Opposite

universe w u

namespace AlgebraicGeometry.Scheme

variable (J : GrothendieckTopology Scheme.{u}) {X Y : Scheme.{u}} (f : Y ⟶ X)
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (J.over X) (J.over Y)]

/-- The direct image of torsors along `f : Y ⟶ X` on big `J`-sites: it sends a `G`-torsor `Q` on `Y`
to the `f_* G`-torsor `T ↦ Q(T ×_X Y)` on `X`. -/
noncomputable abbrev Hom.torsorPushforward (G : Sheaf (J.over Y) GrpCat.{w}) :
    Sheaf.Torsor G ⥤ Sheaf.Torsor ((f.bigPushforward J GrpCat.{w}).obj G) :=
  Sheaf.Torsor.restrictFunctor (J.over X) (Over.pullback f) G

/-- **Torsors under a Weil restriction.** If base change along `f : Y ⟶ X` preserves locally
nonempty sheaves, for instance if `f` is finite étale and `J` is the étale or the fppf topology, the
direct image is an equivalence from `G`-torsors on `Y` to `f_* G`-torsors on `X`. This assumes that
presheaves of sets on the big `J`-site of `Y` have sheafifications and that the morphisms which
become isomorphisms after sheafification are the locally bijective ones: they are used to construct
the pullback `P.pullback (𝟙 _)` of an `f_* G`-torsor `P` to a `G`-torsor, which is a sheafification.
The direct image of that pullback is isomorphic to `P` by `Sheaf.Torsor.restrictPullbackIso`, and
the pullback of the direct image of a `G`-torsor `Q` is isomorphic to `Q` by
`Sheaf.Torsor.pullbackRestrictIso`. -/
noncomputable def Hom.torsorPushforwardEquivalence [HasWeakSheafify (J.over Y) (Type w)]
    [(J.over Y).WEqualsLocallyBijective (Type w)] (G : Sheaf (J.over Y) GrpCat.{w}) :
    Sheaf.Torsor G ≌ Sheaf.Torsor ((f.bigPushforward J GrpCat.{w}).obj G) :=
  (f.torsorPushforward J G).asEquivalence

@[simp]
theorem Hom.torsorPushforwardEquivalence_functor [HasWeakSheafify (J.over Y) (Type w)]
    [(J.over Y).WEqualsLocallyBijective (Type w)] (G : Sheaf (J.over Y) GrpCat.{w}) :
    (f.torsorPushforwardEquivalence J G).functor = f.torsorPushforward J G :=
  (rfl)

section Comp

variable {Z : Scheme.{u}} (g : Z ⟶ Y)
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback g) (J.over Y) (J.over Z)]

/-- Direct images of torsors along `g : Z ⟶ Y` and then along `f : Y ⟶ X` are direct images along
`g ≫ f`, once the groups `f_* (g_* G)` and `(g ≫ f)_* G` are identified. -/
noncomputable def Hom.torsorPushforwardCompIso (G : Sheaf (J.over Z) GrpCat.{w}) :
    letI := Functor.PreservesLocallyNonempty.overPullback_comp.{w} J f g
    g.torsorPushforward J G ⋙ f.torsorPushforward J _ ⋙
        Sheaf.Torsor.ofIsoFunctor ((Functor.sheafPushforwardContinuousComp'
          (Over.pullbackComp g f).symm GrpCat.{w} (J.over X) (J.over Y) (J.over Z)).app G) ≅
      (g ≫ f).torsorPushforward J G :=
  Sheaf.Torsor.restrictFunctorCompIso (J.over X) (J.over Y) (Over.pullbackComp g f).symm G

/-- Over `T`, the comparison of direct images along a composite restricts the sections of `Q` along
the identification `T ×_X Z ≅ (T ×_X Y) ×_Y Z` of schemes over `Z`. -/
@[simp]
theorem Hom.torsorPushforwardCompIso_hom_app_hom_hom_app {G : Sheaf (J.over Z) GrpCat.{w}}
    (Q : Sheaf.Torsor G) (T : (Over X)ᵒᵖ) :
    ((f.torsorPushforwardCompIso J g G).hom.app Q).hom.hom.app T =
      Q.sheaf.obj.map ((Over.pullbackComp g f).hom.app T.unop).op :=
  Sheaf.Torsor.restrictFunctorCompIso_hom_app_hom_hom_app _ _ (Over.pullbackComp g f).symm G Q T

/-- Over `T`, the inverse of the comparison of direct images along a composite restricts the
sections of `Q` along the identification `(T ×_X Y) ×_Y Z ≅ T ×_X Z` of schemes over `Z`. -/
@[simp]
theorem Hom.torsorPushforwardCompIso_inv_app_hom_hom_app {G : Sheaf (J.over Z) GrpCat.{w}}
    (Q : Sheaf.Torsor G) (T : (Over X)ᵒᵖ) :
    ((f.torsorPushforwardCompIso J g G).inv.app Q).hom.hom.app T =
      Q.sheaf.obj.map ((Over.pullbackComp g f).inv.app T.unop).op :=
  Sheaf.Torsor.restrictFunctorCompIso_inv_app_hom_hom_app _ _ (Over.pullbackComp g f).symm G Q T

end Comp

/-- The direct image of torsors along the identity of `X` is the identity, once the groups
`(𝟙 X)_* G` and `G` are identified. -/
noncomputable def torsorPushforwardIdIso (G : Sheaf (J.over X) GrpCat.{w}) :
    Hom.torsorPushforward J (𝟙 X) G ⋙ Sheaf.Torsor.ofIsoFunctor
        ((Functor.sheafPushforwardContinuousId' Over.pullbackId GrpCat.{w} (J.over X)).app G) ≅
      𝟭 _ :=
  Sheaf.Torsor.restrictFunctorIdIso (J.over X) Over.pullbackId G

/-- Over `T`, the comparison of the direct image along the identity of `X` with the identity
restricts the sections of `Q` along the identification `T ≅ T ×_X X` of schemes over `X`. -/
@[simp]
theorem torsorPushforwardIdIso_hom_app_hom_hom_app {G : Sheaf (J.over X) GrpCat.{w}}
    (Q : Sheaf.Torsor G) (T : (Over X)ᵒᵖ) :
    ((torsorPushforwardIdIso J G).hom.app Q).hom.hom.app T =
      Q.sheaf.obj.map (Over.pullbackId.inv.app T.unop).op :=
  Sheaf.Torsor.restrictFunctorIdIso_hom_app_hom_hom_app _ Over.pullbackId G Q T

/-- Over `T`, the inverse of the comparison of the direct image along the identity of `X` with the
identity restricts the sections of `Q` along the projection `T ×_X X ≅ T` of schemes over `X`. -/
@[simp]
theorem torsorPushforwardIdIso_inv_app_hom_hom_app {G : Sheaf (J.over X) GrpCat.{w}}
    (Q : Sheaf.Torsor G) (T : (Over X)ᵒᵖ) :
    ((torsorPushforwardIdIso J G).inv.app Q).hom.hom.app T =
      Q.sheaf.obj.map (Over.pullbackId.hom.app T.unop).op :=
  Sheaf.Torsor.restrictFunctorIdIso_inv_app_hom_hom_app _ Over.pullbackId G Q T

end AlgebraicGeometry.Scheme
