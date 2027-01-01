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

This file also shows that the equivalence is compatible with base change in `X` and with
composition of morphisms, and that it is the identity when `f` is. Compatibility with base change
yields a bijection between the isomorphisms of two `G`-torsors over the preimage `Y'` of `X'`, for a
morphism `X' ⟶ X` such as an open immersion, and the isomorphisms of their direct images over `X'`.
For this bijection the conditions are needed for `Y' ⟶ X'` too, those on sheafification for the big
site of `Y'` only.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.torsorPushforward`: the direct image functor on torsors.
* `AlgebraicGeometry.Scheme.Hom.torsorPushforwardEquivalence`: it is an equivalence.
* `AlgebraicGeometry.Scheme.Hom.torsorPushforwardCompIso` and
  `AlgebraicGeometry.Scheme.torsorPushforwardIdIso`: direct images along composites and identities.
* `AlgebraicGeometry.Scheme.torsorPushforwardBaseChangeIso`: compatibility with base change.
* `AlgebraicGeometry.Scheme.torsorPushforwardIsoEquiv`: the bijection on isomorphisms over a base
  change.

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
become isomorphisms after sheafification are the locally bijective ones: the quasi-inverse is the
pullback of torsors, which is a sheafification. -/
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

section BaseChange

variable {X' Y' : Scheme.{u}} {f} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} {g : X' ⟶ X}
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback f') (J.over X') (J.over Y')]

/-- **Direct images of torsors commute with base change.** For a cartesian square with sides
`f : Y ⟶ X` and `g : X' ⟶ X`, and a sheaf of groups `G` on `Y`, the restriction to `X'` of the
direct image of a `G`-torsor along `f` is the direct image along `f' : Y' ⟶ X'` of its restriction
to `Y'`. The groups are identified by `bigPushforwardBaseChangeIso`. -/
noncomputable def torsorPushforwardBaseChangeIso (sq : IsPullback f' g' g f)
    (G : Sheaf (J.over Y) GrpCat.{w}) :
    f.torsorPushforward J G ⋙
        Sheaf.Torsor.restrictFunctor (J.over X') (Over.map g) _ ⋙
          Sheaf.Torsor.ofIsoFunctor ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G) ≅
      Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G ⋙ f'.torsorPushforward J _ :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  -- Restricting twice is restricting along the composite functor, by definition.
  let i := Sheaf.Torsor.restrictFunctorIso (J.over X') sq.overPullbackCompMapIso.symm
    ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G) (by ext; simp)
  NatIso.ofComponents (fun Q ↦ i.app Q) fun φ ↦
    (congrArg (fun ψ ↦ (Sheaf.Torsor.ofIsoFunctor _).map ψ ≫ _)
      (Sheaf.Torsor.restrictMap_restrictMap _ _ _ _ φ)).trans ((i.hom.naturality φ).trans
        (congrArg (_ ≫ ·) (Sheaf.Torsor.restrictMap_restrictMap _ _ _ _ φ).symm))

/-- Over `T`, the base change isomorphism for `Q` restricts the sections of `Q` along the
identification `T ×_X' Y' ≅ T ×_X Y` of schemes over `Y`. -/
@[simp]
theorem torsorPushforwardBaseChangeIso_hom_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Sheaf.Torsor G) (T : (Over X')ᵒᵖ) :
    ((torsorPushforwardBaseChangeIso J sq G).hom.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  Sheaf.Torsor.restrictFunctorIso_hom_app_hom_hom_app (J.over X') sq.overPullbackCompMapIso.symm
    ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G) (by ext; simp) Q T

/-- Over `T`, the inverse of the base change isomorphism for `Q` restricts the sections of `Q` along
the identification `T ×_X Y ≅ T ×_X' Y'` of schemes over `Y`. -/
@[simp]
theorem torsorPushforwardBaseChangeIso_inv_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Sheaf.Torsor G) (T : (Over X')ᵒᵖ) :
    ((torsorPushforwardBaseChangeIso J sq G).inv.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.inv.app T.unop).op :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  Sheaf.Torsor.restrictFunctorIso_inv_app_hom_hom_app (J.over X') sq.overPullbackCompMapIso.symm
    ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G) (by ext; simp) Q T

section IsoEquiv

variable [HasWeakSheafify (J.over Y') (Type w)] [(J.over Y').WEqualsLocallyBijective (Type w)]
  (sq : IsPullback f' g' g f) {G : Sheaf (J.over Y) GrpCat.{w}}

/-- Let `f' : Y' ⟶ X'` be the base change of `f : Y ⟶ X` along `g : X' ⟶ X`, and let `Q` and `R` be
`G`-torsors on `Y`. The isomorphisms between the restrictions of `Q` and `R` to `Y'` correspond to
the isomorphisms between the restrictions of `f_* Q` and `f_* R` to `X'`. When `g` is the inclusion
of an open subscheme, these are the modifications of `Q` into `R` along the preimage of its
complement and the modifications of `f_* Q` into `f_* R` along its complement. The conditions on
sheafification are needed for the big site of `Y'`, as the direct image along `f'` has to be fully
faithful. -/
noncomputable def torsorPushforwardIsoEquiv (Q R : Sheaf.Torsor G) :
    ((Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
        (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj R) ≃
      ((Sheaf.Torsor.restrictFunctor (J.over X') (Over.map g) _).obj
          ((f.torsorPushforward J G).obj Q) ≅
        (Sheaf.Torsor.restrictFunctor (J.over X') (Over.map g) _).obj
          ((f.torsorPushforward J G).obj R)) :=
  ((Functor.FullyFaithful.ofFullyFaithful (f'.torsorPushforward J _)).isoEquiv.trans
    (((torsorPushforwardBaseChangeIso J sq G).app Q).isoCongr
      ((torsorPushforwardBaseChangeIso J sq G).app R)).symm).trans
    (Sheaf.Torsor.congr
      ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G)).fullyFaithfulFunctor.isoEquiv.symm

/-- The isomorphism of restrictions of direct images attached to `φ` is the direct image of `φ`
along `f'`, through the base change isomorphisms. -/
theorem ofIsoFunctor_mapIso_torsorPushforwardIsoEquiv {Q R : Sheaf.Torsor G}
    (φ : (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
      (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj R) :
    (Sheaf.Torsor.ofIsoFunctor ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G)).mapIso
        (torsorPushforwardIsoEquiv J sq Q R φ) =
      (torsorPushforwardBaseChangeIso J sq G).app Q ≪≫ (f'.torsorPushforward J _).mapIso φ ≪≫
        ((torsorPushforwardBaseChangeIso J sq G).app R).symm :=
  (Sheaf.Torsor.congr ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G)
    ).fullyFaithfulFunctor.isoEquiv.apply_symm_apply _

/-- The bijection `torsorPushforwardIsoEquiv` is compatible with composition of isomorphisms. -/
@[simp]
theorem torsorPushforwardIsoEquiv_trans {P Q R : Sheaf.Torsor G}
    (φ : (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj P ≅
      (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj Q)
    (ψ : (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
      (Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).obj R) :
    torsorPushforwardIsoEquiv J sq P R (φ ≪≫ ψ) =
      torsorPushforwardIsoEquiv J sq P Q φ ≪≫ torsorPushforwardIsoEquiv J sq Q R ψ := by
  refine (Sheaf.Torsor.congr ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G)
    ).fullyFaithfulFunctor.isoEquiv.injective ?_
  refine (ofIsoFunctor_mapIso_torsorPushforwardIsoEquiv J sq _).trans ?_
  refine Eq.trans ?_ (Functor.mapIso_trans _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· ≪≫ ·) (ofIsoFunctor_mapIso_torsorPushforwardIsoEquiv J sq _)
    (ofIsoFunctor_mapIso_torsorPushforwardIsoEquiv J sq _)).symm
  rw [Functor.mapIso_trans]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The bijection `torsorPushforwardIsoEquiv` sends the restriction to `Y'` of an isomorphism
`θ : Q ≅ R` to the restriction to `X'` of its direct image. -/
@[simp]
theorem torsorPushforwardIsoEquiv_mapIso {Q R : Sheaf.Torsor G} (θ : Q ≅ R) :
    torsorPushforwardIsoEquiv J sq Q R
        ((Sheaf.Torsor.restrictFunctor (J.over Y') (Over.map g') G).mapIso θ) =
      (Sheaf.Torsor.restrictFunctor (J.over X') (Over.map g) _).mapIso
        ((f.torsorPushforward J G).mapIso θ) := by
  refine (Sheaf.Torsor.congr ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G)
    ).fullyFaithfulFunctor.isoEquiv.injective ?_
  refine (ofIsoFunctor_mapIso_torsorPushforwardIsoEquiv J sq _).trans (Iso.ext ?_)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  exact ((torsorPushforwardBaseChangeIso J sq G).hom.naturality θ.hom).symm

end IsoEquiv

end BaseChange
end AlgebraicGeometry.Scheme
