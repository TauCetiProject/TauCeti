/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.CompositeRestriction
public import TauCeti.CategoryTheory.Sites.Over.Pullback

/-!
# Base change for direct images of torsors on slice sites

Let `(C, J)` be a site with pullbacks, `f : Y ⟶ X` a morphism of `C`, and `G` a sheaf of groups on
the slice site over `Y`. If base change along `f` preserves locally nonempty sheaves, restriction of
torsors along `Over.pullback f` is the direct image functor `Q ↦ f_* Q` from `G`-torsors to
`f_* G`-torsors, where the sections of `f_* Q` over `T` are `Q(T ×_X Y)`.

This file shows that direct images of torsors commute with restriction along every base change
`X' ⟶ X`. This yields a bijection between the isomorphisms of two `G`-torsors over the preimage `Y'`
of `X'` and the isomorphisms of their direct images over `X'`. For this bijection the direct image
along `Y' ⟶ X'` has to be fully faithful, which is known if presheaves of sets on the slice site
over `Y'` have sheafifications (`HasWeakSheafify`) and the morphisms which become isomorphisms after
sheafification are the locally bijective ones (`WEqualsLocallyBijective`).

## Main declarations

* `CategoryTheory.Sheaf.Torsor.overPushforwardBaseChangeIso`: compatibility with base change.
* `CategoryTheory.Sheaf.Torsor.overPushforwardIsoEquiv`: the bijection on isomorphisms over a base
  change.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (J : GrothendieckTopology C)
  {X Y X' Y' : C} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} {g : X' ⟶ X}
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback f) (J.over X) (J.over Y)]
  [Functor.PreservesLocallyNonempty.{w} (Over.pullback f') (J.over X') (J.over Y')]

/-- **Direct images of torsors commute with base change.** For a cartesian square with sides
`f : Y ⟶ X` and `g : X' ⟶ X`, and a sheaf of groups `G` on the slice over `Y`, the restriction to
`X'` of the direct image of a `G`-torsor along `f` is the direct image along `f' : Y' ⟶ X'` of its
restriction to `Y'`. The groups are identified by
`GrothendieckTopology.overPushforwardBaseChangeIso`. -/
noncomputable def overPushforwardBaseChangeIso (sq : IsPullback f' g' g f)
    (G : Sheaf (J.over Y) GrpCat.{w}) :
    restrictFunctor (J.over X) (Over.pullback f) G ⋙ restrictFunctor (J.over X') (Over.map g) _ ⋙
        ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G) ≅
      restrictFunctor (J.over Y') (Over.map g') G ⋙
        restrictFunctor (J.over X') (Over.pullback f') _ :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  -- Restricting twice is restricting along the composite functor, by definition.
  let i := restrictFunctorIso (J.over X') sq.overPullbackCompMapIso.symm
    ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G) (by ext; simp)
  NatIso.ofComponents (fun Q ↦ i.app Q) fun φ ↦
    (congrArg (fun ψ ↦ (ofIsoFunctor _).map ψ ≫ _) (restrictMap_restrictMap _ _ _ _ φ)).trans
      ((i.hom.naturality φ).trans
        (congrArg (_ ≫ ·) (restrictMap_restrictMap _ _ _ _ φ).symm))

/-- Over `T`, the base change isomorphism for `Q` restricts the sections of `Q` along the
identification `T ×_X' Y' ≅ T ×_X Y` of objects over `Y`. -/
@[simp]
theorem overPushforwardBaseChangeIso_hom_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Torsor G) (T : (Over X')ᵒᵖ) :
    ((overPushforwardBaseChangeIso J sq G).hom.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  -- The components of `overPushforwardBaseChangeIso` are those of `restrictFunctorIso`, by
  -- definition.
  restrictFunctorIso_hom_app_hom_hom_app (J.over X') sq.overPullbackCompMapIso.symm
    ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G) (by ext; simp) Q T

/-- Over `T`, the inverse of the base change isomorphism for `Q` restricts the sections of `Q` along
the identification `T ×_X Y ≅ T ×_X' Y'` of objects over `Y`. -/
@[simp]
theorem overPushforwardBaseChangeIso_inv_app_hom_hom_app (sq : IsPullback f' g' g f)
    {G : Sheaf (J.over Y) GrpCat.{w}} (Q : Torsor G) (T : (Over X')ᵒᵖ) :
    ((overPushforwardBaseChangeIso J sq G).inv.app Q).hom.hom.app T =
      Q.sheaf.obj.map (sq.overPullbackCompMapIso.inv.app T.unop).op :=
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X) (J.over Y)
  letI := Functor.PreservesLocallyNonempty.comp.{w} (Over.map g) (Over.pullback f) (J.over X')
    (J.over X) (J.over Y)
  -- The components of `overPushforwardBaseChangeIso` are those of `restrictFunctorIso`, by
  -- definition.
  restrictFunctorIso_inv_app_hom_hom_app (J.over X') sq.overPullbackCompMapIso.symm
    ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G) (by ext; simp) Q T

section IsoEquiv

variable [HasWeakSheafify (J.over Y') (Type w)] [(J.over Y').WEqualsLocallyBijective (Type w)]
  (sq : IsPullback f' g' g f) {G : Sheaf (J.over Y) GrpCat.{w}}

/-- Let `f' : Y' ⟶ X'` be the base change of `f : Y ⟶ X` along `g : X' ⟶ X`, and let `Q` and `R` be
`G`-torsors on the slice over `Y`. The isomorphisms between the restrictions of `Q` and `R` to `Y'`
correspond to the isomorphisms between the restrictions of `f_* Q` and `f_* R` to `X'`. When `g` is
the inclusion of an open subscheme, these are the modifications of `Q` into `R` along the preimage
of its complement and the modifications of `f_* Q` into `f_* R` along its complement. The conditions
on sheafification are needed for the slice over `Y'`, as the direct image along `f'` has to be fully
faithful. -/
noncomputable def overPushforwardIsoEquiv (Q R : Torsor G) :
    ((restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
        (restrictFunctor (J.over Y') (Over.map g') G).obj R) ≃
      ((restrictFunctor (J.over X') (Over.map g) _).obj
          ((restrictFunctor (J.over X) (Over.pullback f) G).obj Q) ≅
        (restrictFunctor (J.over X') (Over.map g) _).obj
          ((restrictFunctor (J.over X) (Over.pullback f) G).obj R)) :=
  ((Functor.FullyFaithful.ofFullyFaithful
      (restrictFunctor (J.over X') (Over.pullback f') _)).isoEquiv.trans
    (((overPushforwardBaseChangeIso J sq G).app Q).isoCongr
      ((overPushforwardBaseChangeIso J sq G).app R)).symm).trans
    (Functor.FullyFaithful.ofFullyFaithful
      (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G))).isoEquiv.symm

/-- The isomorphism of restrictions of direct images attached to `φ` is the direct image of `φ`
along `f'`, through the base change isomorphisms. -/
theorem ofIsoFunctor_mapIso_overPushforwardIsoEquiv {Q R : Torsor G}
    (φ : (restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
      (restrictFunctor (J.over Y') (Over.map g') G).obj R) :
    (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G)).mapIso
        (overPushforwardIsoEquiv J sq Q R φ) =
      (overPushforwardBaseChangeIso J sq G).app Q ≪≫
        (restrictFunctor (J.over X') (Over.pullback f') _).mapIso φ ≪≫
          ((overPushforwardBaseChangeIso J sq G).app R).symm := by
  rw [overPushforwardIsoEquiv, Equiv.trans_apply, ← Functor.FullyFaithful.isoEquiv_apply
    (.ofFullyFaithful (ofIsoFunctor _)), Equiv.apply_symm_apply, Equiv.trans_apply,
    Functor.FullyFaithful.isoEquiv_apply]
  ext1
  simp

/-- The bijection `overPushforwardIsoEquiv` is compatible with composition of isomorphisms. -/
@[simp]
theorem overPushforwardIsoEquiv_trans {P Q R : Torsor G}
    (φ : (restrictFunctor (J.over Y') (Over.map g') G).obj P ≅
      (restrictFunctor (J.over Y') (Over.map g') G).obj Q)
    (ψ : (restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
      (restrictFunctor (J.over Y') (Over.map g') G).obj R) :
    overPushforwardIsoEquiv J sq P R (φ ≪≫ ψ) =
      overPushforwardIsoEquiv J sq P Q φ ≪≫ overPushforwardIsoEquiv J sq Q R ψ := by
  apply (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G)).mapIso_injective
  rw [Functor.mapIso_trans]
  simp only [ofIsoFunctor_mapIso_overPushforwardIsoEquiv, Functor.mapIso_trans, Iso.trans_assoc,
    Iso.symm_self_id_assoc]

/-- The bijection `overPushforwardIsoEquiv` preserves identities. -/
@[simp]
theorem overPushforwardIsoEquiv_refl (Q : Torsor G) :
    overPushforwardIsoEquiv J sq Q Q (Iso.refl _) = Iso.refl _ := by
  apply (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G)).mapIso_injective
  rw [ofIsoFunctor_mapIso_overPushforwardIsoEquiv, Functor.mapIso_refl, Functor.mapIso_refl]
  ext1
  simp

/-- The bijection `overPushforwardIsoEquiv` is compatible with inverses of isomorphisms. -/
@[simp]
theorem overPushforwardIsoEquiv_symm {Q R : Torsor G}
    (φ : (restrictFunctor (J.over Y') (Over.map g') G).obj Q ≅
      (restrictFunctor (J.over Y') (Over.map g') G).obj R) :
    overPushforwardIsoEquiv J sq R Q φ.symm = (overPushforwardIsoEquiv J sq Q R φ).symm := by
  apply (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G)).mapIso_injective
  rw [Functor.mapIso_symm, ofIsoFunctor_mapIso_overPushforwardIsoEquiv,
    ofIsoFunctor_mapIso_overPushforwardIsoEquiv, Functor.mapIso_symm]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- The bijection `overPushforwardIsoEquiv` sends the restriction to `Y'` of an isomorphism
`θ : Q ≅ R` to the restriction to `X'` of its direct image. -/
@[simp]
theorem overPushforwardIsoEquiv_mapIso {Q R : Torsor G} (θ : Q ≅ R) :
    overPushforwardIsoEquiv J sq Q R
        ((restrictFunctor (J.over Y') (Over.map g') G).mapIso θ) =
      (restrictFunctor (J.over X') (Over.map g) _).mapIso
        ((restrictFunctor (J.over X) (Over.pullback f) G).mapIso θ) := by
  apply (ofIsoFunctor ((J.overPushforwardBaseChangeIso GrpCat.{w} sq).app G)).mapIso_injective
  rw [ofIsoFunctor_mapIso_overPushforwardIsoEquiv]
  ext1
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  -- This is naturality at `θ.hom`, with the composite functors applied to it one after the other.
  exact ((overPushforwardBaseChangeIso J sq G).hom.naturality θ.hom).symm

end IsoEquiv

end CategoryTheory.Sheaf.Torsor
