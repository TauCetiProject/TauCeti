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
(`TauCeti.AlgebraicGeometry.FiniteEtale.Pushforward`), then `Q ↦ f_* Q` is an equivalence between
`G`-torsors on `Y` and `f_* G`-torsors on `X`.

This file also shows that the equivalence is compatible with base change in `X` and with
composition of morphisms, and that it is the identity when `f` is. Compatibility with base change
yields a bijection between the isomorphisms of two `G`-torsors over the preimage of `X'`, for a
morphism `X' ⟶ X` such as an open immersion, and the isomorphisms of their direct images over `X'`.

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
direct image is an equivalence from `G`-torsors on `Y` to `f_* G`-torsors on `X`.

The body is exposed so that its functor is `f.torsorPushforward J G` by definition: functors built
from it are compared object by object through that functor. -/
@[expose]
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

/-- If base change along `f` and base change along `g` preserve locally nonempty sheaves, so does
base change along `g ≫ f`. -/
theorem Hom.preservesLocallyNonempty_overPullback_comp :
    Functor.PreservesLocallyNonempty.{w} (Over.pullback (g ≫ f)) (J.over X) (J.over Z) :=
  have := Functor.PreservesLocallyNonempty.comp.{w} (Over.pullback f) (Over.pullback g) (J.over X)
    (J.over Y) (J.over Z)
  .of_iso (Over.pullbackComp g f).symm

variable [Functor.PreservesLocallyNonempty.{w} (Over.pullback (g ≫ f)) (J.over X) (J.over Z)]

/-- Direct images of torsors along `g : Z ⟶ Y` and then along `f : Y ⟶ X` are direct images along
`g ≫ f`, once the groups `f_* (g_* G)` and `(g ≫ f)_* G` are identified. -/
noncomputable def Hom.torsorPushforwardCompIso (G : Sheaf (J.over Z) GrpCat.{w}) :
    g.torsorPushforward J G ⋙ f.torsorPushforward J _ ⋙
        Sheaf.Torsor.ofIsoFunctor ((Functor.sheafPushforwardContinuousComp'
          (Over.pullbackComp g f).symm GrpCat.{w} (J.over X) (J.over Y) (J.over Z)).app G) ≅
      (g ≫ f).torsorPushforward J G :=
  Sheaf.Torsor.restrictFunctorCompIso (J.over X) (J.over Y) (Over.pullbackComp g f).symm G

end Comp

/-- Base change along an identity preserves locally nonempty sheaves. -/
instance : Functor.PreservesLocallyNonempty.{w} (Over.pullback (𝟙 X)) (J.over X) (J.over X) :=
  .of_iso Over.pullbackId.symm

/-- The direct image of torsors along the identity of `X` is the identity, once the groups
`(𝟙 X)_* G` and `G` are identified. -/
noncomputable def torsorPushforwardIdIso (G : Sheaf (J.over X) GrpCat.{w}) :
    Hom.torsorPushforward J (𝟙 X) G ⋙ Sheaf.Torsor.ofIsoFunctor
        ((Functor.sheafPushforwardContinuousId' Over.pullbackId GrpCat.{w} (J.over X)).app G) ≅
      𝟭 _ :=
  Sheaf.Torsor.restrictFunctorIdIso (J.over X) Over.pullbackId G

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
  NatIso.ofComponents
    (fun Q ↦ Sheaf.Torsor.isoMk ((bigPushforwardBaseChangeIso J (Type w) sq).app Q.sheaf)
      fun T h p ↦ by
        have hQ (q) : ((bigPushforwardBaseChangeIso J (Type w) sq).hom.app Q.sheaf).hom.app T q =
            Q.sheaf.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op q :=
          ConcreteCategory.congr_hom
            (bigPushforwardBaseChangeIso_hom_app_hom_app J (Type w) sq Q.sheaf T) q
        refine (hQ _).trans ((Q.map_smul _ _ p).trans (congrArg₂ (· • ·) ?_ (hQ p).symm))
        -- The group acts through the inverse of the base change isomorphism, which cancels.
        exact (ConcreteCategory.congr_hom
          (bigPushforwardBaseChangeIso_hom_app_hom_app J GrpCat.{w} sq G T) _).symm.trans
            (congrArg (fun ψ ↦ ψ.hom.app T h)
              ((bigPushforwardBaseChangeIso J GrpCat.{w} sq).app G).inv_hom_id))
    fun φ ↦ Sheaf.Torsor.isoMk_hom_naturality _ _ _ _ (by
      rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, Sheaf.Torsor.ofIsoFunctor_map_hom,
        Sheaf.Torsor.restrictFunctor_map, Sheaf.Torsor.restrictFunctor_map,
        Sheaf.Torsor.restrictFunctor_map, Sheaf.Torsor.restrictFunctor_map]
      refine (congrArg (· ≫ _) ((Sheaf.Torsor.restrictMap_hom _ _ _).trans
        (congrArg _ (Sheaf.Torsor.restrictMap_hom _ _ _)))).trans (Eq.trans ?_
          (congrArg (_ ≫ ·) ((Sheaf.Torsor.restrictMap_hom _ _ _).trans
            (congrArg _ (Sheaf.Torsor.restrictMap_hom _ _ _))).symm))
      exact (bigPushforwardBaseChangeIso J (Type w) sq).hom.naturality φ.hom)

/-- Over `T`, the base change isomorphism for `Q` restricts the sections of `Q` along the
identification `T ×_X' Y' ≅ T ×_X Y` of schemes over `Y`. -/
@[simp]
theorem torsorPushforwardBaseChangeIso_hom_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Sheaf.Torsor G) (T : (Over X')ᵒᵖ) :
    ((torsorPushforwardBaseChangeIso J sq G).hom.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op := by
  have h : ((torsorPushforwardBaseChangeIso J sq G).hom.app Q).hom =
      (bigPushforwardBaseChangeIso J (Type w) sq).hom.app Q.sheaf :=
    Sheaf.Torsor.isoMk_hom_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app T) h).trans
    (bigPushforwardBaseChangeIso_hom_app_hom_app J (Type w) sq Q.sheaf T)

/-- Over `T`, the inverse of the base change isomorphism for `Q` restricts the sections of `Q` along
the identification `T ×_X Y ≅ T ×_X' Y'` of schemes over `Y`. -/
@[simp]
theorem torsorPushforwardBaseChangeIso_inv_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Sheaf.Torsor G) (T : (Over X')ᵒᵖ) :
    ((torsorPushforwardBaseChangeIso J sq G).inv.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.inv.app T.unop).op := by
  have h : ((torsorPushforwardBaseChangeIso J sq G).inv.app Q).hom =
      (bigPushforwardBaseChangeIso J (Type w) sq).inv.app Q.sheaf :=
    Sheaf.Torsor.isoMk_inv_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app T) h).trans
    (bigPushforwardBaseChangeIso_inv_app_hom_app J (Type w) sq Q.sheaf T)

section IsoEquiv

variable [HasWeakSheafify (J.over Y') (Type w)] [(J.over Y').WEqualsLocallyBijective (Type w)]
  (sq : IsPullback f' g' g f) {G : Sheaf (J.over Y) GrpCat.{w}}

/-- Let `f' : Y' ⟶ X'` be the base change of `f : Y ⟶ X` along `g : X' ⟶ X`, and let `Q` and `R` be
`G`-torsors on `Y`. The isomorphisms between the restrictions of `Q` and `R` to `Y'` correspond to
the isomorphisms between the restrictions of `f_* Q` and `f_* R` to `X'`. When `g` is the inclusion
of an open subscheme, these are the modifications of `Q` into `R` along the preimage of its
complement and the modifications of `f_* Q` into `f_* R` along its complement. -/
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
