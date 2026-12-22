/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ULift
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift

/-!
# The gerbe of torsors, for sheaves of groups in every universe

Let `(C, J)` be a site with objects in `Type u` and morphisms in `Type v`, and let `G` be a sheaf
of groups on it with values in `GrpCat.{w}`, for an arbitrary universe `w`. This file proves that
the pseudofunctor of torsors `CategoryTheory.Sheaf.torsorPseudofunctor G` is a stack for `J`
(`CategoryTheory.Sheaf.torsorPseudofunctor.isStack`) and a gerbe
(`CategoryTheory.Sheaf.torsorPseudofunctor.isGerbe`).

The theorems `CategoryTheory.Sheaf.isStack_torsorPseudofunctor` and
`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor` are the cases of values in
`GrpCat.{max u v w}`: they glue torsors from families of sections indexed by the objects of the
slices, which need not exist in a smaller universe. A torsor under `G` has no more sections than
`G`, so the result holds in every universe. This matters on the big site `Over S` of a scheme
`S : Scheme.{u}`, whose objects are in `Type (u + 1)` while the sheaves `𝔾ₘ` and `μ_n` have values
in `Type u`.

The general case follows from the case of large universes. Let `G'` be the sheaf of groups `G` with
its values lifted to a larger universe.

* Lifting the sections (`Torsor.ulift`) is an equivalence `Torsor.uliftFunctor G` from the
  torsors under `G` to those under `G'`.
* The lift commutes with the restriction of torsors along a continuous and cocontinuous functor
  (`Torsor.uliftRestrictIso`), in particular with the pullbacks between slices
  (`Torsor.uliftOverMapPullbackIso`), and there it is compatible with the unit and composition
  isomorphisms.
* Hence it is a strong transformation `torsorPseudofunctorUlift G` to `torsorPseudofunctor G'`
  from the pseudofunctor `torsorPseudofunctor G` with its fibres lifted
  (`CategoryTheory.Pseudofunctor.ulift`), and its components are equivalences. Being a gerbe is
  invariant under such transformations and under lifting the fibres.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.uliftFunctor`: the lift of torsors, an equivalence of categories.
* `CategoryTheory.Sheaf.Torsor.uliftOverFunctor`: the lift of torsors over the slice at `U`.
* `CategoryTheory.Sheaf.torsorPseudofunctorUlift`: the lift of torsors as a strong transformation.
* `CategoryTheory.Sheaf.torsorPseudofunctor.isGerbe`,
  `CategoryTheory.Sheaf.torsorPseudofunctor.isStack`: torsors form a gerbe, and a stack, for sheaves
  of groups with values in any universe.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the stack of torsors
  under a sheaf of groups.
-/

public noncomputable section

universe w' w v₂ v u₂ u

namespace CategoryTheory.Sheaf

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Torsor

section Functor

variable {G : Sheaf J GrpCat.{w}}

/-- Morphisms out of a lifted torsor are determined by their values on the lifts of sections. -/
lemma ulift_hom_ext {P : Torsor G}
    {Q : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)} {f g : P.ulift.{w'} ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U),
      f.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p)) =
        g.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p))) : f = g := by
  ext U x
  obtain ⟨⟨p⟩, rfl⟩ := (P.uliftSectionsEquiv U).surjective x
  exact h U p

/-- A morphism of torsors is determined by its lift. -/
lemma uliftMap_injective {P Q : Torsor G} :
    Function.Injective (uliftMap.{w'} : (P ⟶ Q) → (P.ulift.{w'} ⟶ Q.ulift.{w'})) := by
  intro f g h
  ext U p
  have := congrArg (fun k ↦ k.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p))) h
  rw [uliftMap_hom_app_uliftSectionsEquiv, uliftMap_hom_app_uliftSectionsEquiv] at this
  exact ULift.up_injective ((Q.uliftSectionsEquiv U).injective this)

/-- Lifting the isomorphism descended from `e` gives back `e`. -/
@[simp]
lemma uliftMap_isoOfUliftIso_hom {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) :
    uliftMap.{w'} (isoOfUliftIso e).hom = e.hom :=
  ulift_hom_ext fun U p ↦ by
    rw [uliftMap_hom_app_uliftSectionsEquiv, isoOfUliftIso_hom_app]
    exact (Q.uliftSectionsEquiv U).apply_symm_apply _

variable (G) in
/-- The lift of torsors `Torsor.ulift` as a functor from the torsors under `G` to the torsors under
the lift of `G`. It is an equivalence of categories. -/
@[expose, simps]
def uliftFunctor : Torsor G ⥤ Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) where
  obj P := P.ulift
  map f := uliftMap f

instance : (uliftFunctor.{w'} G).Faithful where
  map_injective h := uliftMap_injective h

instance : (uliftFunctor.{w'} G).Full where
  map_surjective {P Q} (f : P.ulift.{w'} ⟶ Q.ulift.{w'}) :=
    have : IsIso f := IsGroupoid.all_isIso f
    ⟨(isoOfUliftIso (asIso f)).hom, uliftMap_isoOfUliftIso_hom _⟩

/-- Every torsor under the lifted group is the lift of a torsor (`exists_iso_ulift`). -/
instance : (uliftFunctor.{w'} G).EssSurj where
  mem_essImage P := P.exists_iso_ulift

instance : (uliftFunctor.{w'} G).IsEquivalence where

end Functor

section Restrict

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} (u : C ⥤ D)
  [u.IsContinuous J K] [u.IsCocontinuous J K] {G : Sheaf K GrpCat.{w}}

/-- The sections over `U` of the lift of a restricted torsor and of the restriction of the lifted
torsor are both the lifts of the sections of the torsor over `u(U)`. -/
private def uliftRestrictEquiv (P : Torsor G) (U : Cᵒᵖ) :
    (P.restrict J u).ulift.{w'}.sheaf.obj.obj U ≃ (P.ulift.{w'}.restrict J u).sheaf.obj.obj U :=
  ((P.restrict J u).uliftSectionsEquiv U).symm.trans (P.uliftSectionsEquiv (u.op.obj U))

private lemma uliftRestrictEquiv_apply (P : Torsor G) (U : Cᵒᵖ)
    (p : (P.restrict J u).sheaf.obj.obj U) :
    uliftRestrictEquiv.{w'} u P U ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)) =
      P.uliftSectionsEquiv (u.op.obj U) (ULift.up p) :=
  congrArg (P.uliftSectionsEquiv (u.op.obj U))
    (((P.restrict J u).uliftSectionsEquiv U).symm_apply_apply (ULift.up p))

private lemma uliftRestrictEquiv_naturality (P : Torsor G) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (P.restrict J u).ulift.{w'}.sheaf.obj.obj U) :
    uliftRestrictEquiv u P V ((P.restrict J u).ulift.sheaf.obj.map f x) =
      (P.ulift.restrict J u).sheaf.obj.map f (uliftRestrictEquiv u P U x) := by
  obtain ⟨⟨p⟩, rfl⟩ := ((P.restrict J u).uliftSectionsEquiv U).surjective x
  rw [ulift_map_uliftSectionsEquiv]
  refine (uliftRestrictEquiv_apply u P V _).trans ?_
  rw [uliftRestrictEquiv_apply]
  exact (P.ulift_map_uliftSectionsEquiv (u.op.map f) p).symm

private lemma uliftRestrictEquiv_smul (P : Torsor G) (U : Cᵒᵖ)
    (g : ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj
      ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)).obj.obj U)
    (x : (P.restrict J u).ulift.{w'}.sheaf.obj.obj U) :
    uliftRestrictEquiv u P U (g • x) =
      HSMul.hSMul (α := ((u.sheafPushforwardContinuous GrpCat.{max w w'} J K).obj
        ((sheafCompose K GrpCat.uliftFunctor.{w', w}).obj G)).obj.obj U)
        g (uliftRestrictEquiv u P U x) := by
  obtain ⟨⟨p⟩, rfl⟩ := ((P.restrict J u).uliftSectionsEquiv U).surjective x
  rw [uliftRestrictEquiv_apply]
  refine (congrArg (uliftRestrictEquiv u P U) ((P.restrict J u).ulift_smul g p)).trans ?_
  refine (uliftRestrictEquiv_apply u P U _).trans ?_
  exact (P.ulift_smul (U := u.op.obj U) g p).symm

/-- The isomorphism of sheaves underlying `uliftRestrictIso`. -/
private def uliftRestrictSheafIso (P : Torsor G) :
    (P.restrict J u).ulift.{w'}.sheaf ≅ (P.ulift.{w'}.restrict J u).sheaf :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso (NatIso.ofComponents
    (fun U ↦ (uliftRestrictEquiv u P U).toIso)
    (fun f ↦ by ext x; exact uliftRestrictEquiv_naturality u P f x))

variable (J) in
/-- The lift of the restriction of a torsor along `u` is the restriction of its lift: over `U` both
have as sections the lifts of the sections of the torsor over `u(U)`. The two groups that act, the
lift of the restriction of `G` and the restriction of its lift, are definitionally equal. -/
def uliftRestrictIso (P : Torsor G) :
    (P.restrict J u).ulift.{w'} ≅ P.ulift.{w'}.restrict J u :=
  isoMk (uliftRestrictSheafIso u P) (uliftRestrictEquiv_smul u P)

-- The lemmas on the values of `uliftRestrictIso` and `uliftOverMapPullbackIso` are not `simp`
-- lemmas: `restrict_sheaf` and `Functor.comp_obj` simplify the types in their left-hand sides.
/-- The isomorphism `uliftRestrictIso` sends the lift of a section over `u(U)` to its lift. -/
lemma uliftRestrictIso_hom_hom_app (P : Torsor G) {U : Cᵒᵖ}
    (p : (P.restrict J u).sheaf.obj.obj U) :
    (uliftRestrictIso.{w'} J u P).hom.hom.hom.app U
      ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)) =
      P.uliftSectionsEquiv (u.op.obj U) (ULift.up p) :=
  -- The components of `uliftRestrictSheafIso` are the bijections `uliftRestrictEquiv`.
  (congrArg (fun k : (P.restrict J u).ulift.{w'}.sheaf ⟶ (P.ulift.{w'}.restrict J u).sheaf ↦
    k.hom.app U ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)))
      (isoMk_hom_hom (uliftRestrictSheafIso u P) (uliftRestrictEquiv_smul u P))).trans
        (uliftRestrictEquiv_apply u P U p)

/-- The inverse of `uliftRestrictIso` sends the lift of a section over `u(U)` to its lift. -/
lemma uliftRestrictIso_inv_hom_app (P : Torsor G) {U : Cᵒᵖ}
    (p : (P.restrict J u).sheaf.obj.obj U) :
    (uliftRestrictIso.{w'} J u P).inv.hom.hom.app U
      (P.uliftSectionsEquiv (u.op.obj U) (ULift.up p)) =
      (P.restrict J u).uliftSectionsEquiv U (ULift.up p) :=
  (congrArg ((uliftRestrictIso.{w'} J u P).inv.hom.hom.app U)
    (uliftRestrictIso_hom_hom_app u P p)).symm.trans
      ((uliftRestrictIso.{w'} J u P).torsor_hom_inv_id_apply _)

/-- The isomorphisms `uliftRestrictIso` are natural in the torsor. -/
lemma uliftRestrictIso_hom_naturality {P Q : Torsor G} (f : P ⟶ Q) :
    uliftMap.{w'} (restrictMap J u f) ≫ (uliftRestrictIso J u Q).hom =
      (uliftRestrictIso J u P).hom ≫ restrictMap J u (uliftMap f) :=
  ulift_hom_ext fun U p ↦ by
    refine (congrArg ((uliftRestrictIso J u Q).hom.hom.hom.app U)
      (uliftMap_hom_app_uliftSectionsEquiv (restrictMap J u f) p)).trans ?_
    refine (uliftRestrictIso_hom_hom_app u Q _).trans ?_
    refine Eq.trans ?_ (congrArg ((restrictMap J u (uliftMap f)).hom.hom.app U)
      (uliftRestrictIso_hom_hom_app u P p)).symm
    rw [restrictMap_hom, restrictMap_hom]
    exact (uliftMap_hom_app_uliftSectionsEquiv f p).symm

end Restrict

section Over

variable (G : Sheaf J GrpCat.{w}) {U V W : C}

/-- The lift of torsors over the slice at `U`, from the torsors under `G.over U` to the torsors
under the restriction to the slice of the lift of `G`, which is by definition the lift of
`G.over U`. It is an equivalence of categories.

The body is exposed so that its values are, by definition, those of `uliftFunctor`. -/
@[expose, simps!]
def uliftOverFunctor (U : C) :
    Torsor (G.over U) ⥤ Torsor (((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).over U) :=
  uliftFunctor.{w'} (G.over U)

instance (U : C) : (uliftOverFunctor.{w'} G U).IsEquivalence :=
  inferInstanceAs (uliftFunctor.{w'} (G.over U)).IsEquivalence

/-- The lift of torsors commutes with the pullback of torsors along `a : V ⟶ U`. -/
def uliftOverMapPullbackIso (a : V ⟶ U) :
    overMapPullback a ⋙ uliftOverFunctor.{w'} G V ≅
      uliftOverFunctor.{w'} G U ⋙ overMapPullback a :=
  NatIso.ofComponents (fun P ↦ uliftRestrictIso (J.over V) (Over.map a) P)
    (uliftRestrictIso_hom_naturality (Over.map a))

variable {G}

/-- The isomorphism `uliftOverMapPullbackIso` sends the lift of a section to its lift. -/
lemma uliftOverMapPullbackIso_hom_app_hom_app (a : V ⟶ U) (P : Torsor (G.over U)) (X : Over V)
    (p : ((overMapPullback a).obj P).sheaf.obj.obj (op X)) :
    ((uliftOverMapPullbackIso.{w'} G a).hom.app P).hom.hom.app (op X)
      (((overMapPullback a).obj P).uliftSectionsEquiv (op X) (ULift.up p)) =
      P.uliftSectionsEquiv (op ((Over.map a).obj X)) (ULift.up p) :=
  uliftRestrictIso_hom_hom_app (Over.map a) P p

/-- The inverse of `uliftOverMapPullbackIso` sends the lift of a section to its lift. -/
lemma uliftOverMapPullbackIso_inv_app_hom_app (a : V ⟶ U) (P : Torsor (G.over U)) (X : Over V)
    (p : ((overMapPullback a).obj P).sheaf.obj.obj (op X)) :
    ((uliftOverMapPullbackIso.{w'} G a).inv.app P).hom.hom.app (op X)
      (P.uliftSectionsEquiv (op ((Over.map a).obj X)) (ULift.up p)) =
      ((overMapPullback a).obj P).uliftSectionsEquiv (op X) (ULift.up p) :=
  uliftRestrictIso_inv_hom_app (Over.map a) P p

/-- The comparison `uliftOverMapPullbackIso` is compatible with the unit isomorphisms
`overMapPullbackId` of the pullback of torsors. -/
lemma uliftOverMapPullbackIso_hom_app_comp_overMapPullbackId (P : Torsor (G.over U)) :
    (uliftOverMapPullbackIso.{w'} G (𝟙 U)).hom.app P ≫
      (overMapPullbackId ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) U).hom.app
        ((uliftOverFunctor G U).obj P) =
      (uliftOverFunctor G U).map ((overMapPullbackId G U).hom.app P) :=
  ulift_hom_ext fun ⟨X⟩ p ↦ by
    -- Both sides are the lift of the restriction of `p` along `(Over.mapId U).inv.app X`.
    let P' := (uliftOverFunctor.{w'} G U).obj P
    have hP := congrArg (fun k ↦ k.hom.app (op X) p) (overMapPullbackId_hom_app_hom U P)
    have hP' := congrArg (fun k ↦ k.hom.app (op X) (P.uliftSectionsEquiv _ (ULift.up p)))
      (overMapPullbackId_hom_app_hom U P')
    refine (congrArg (((overMapPullbackId _ U).hom.app P').hom.hom.app (op X))
      (uliftOverMapPullbackIso_hom_app_hom_app (𝟙 U) P X p)).trans (hP'.trans ?_)
    refine Eq.trans ?_ ((uliftMap_hom_app_uliftSectionsEquiv _ p).trans
      (congrArg (fun q ↦ P.uliftSectionsEquiv _ (ULift.up q)) hP)).symm
    rw [GrothendieckTopology.overMapPullbackId_hom_app_hom_app,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
    exact P.ulift_map_uliftSectionsEquiv _ p

/-- The comparison `uliftOverMapPullbackIso` is compatible with the composition isomorphisms
`overMapPullbackCompSymm` of the pullback of torsors. -/
lemma uliftOverMapPullbackIso_hom_app_comp_overMapPullbackCompSymm (a : V ⟶ U) (b : W ⟶ V)
    (ab : W ⟶ U) (h : b ≫ a = ab) (P : Torsor (G.over U)) :
    (uliftOverMapPullbackIso.{w'} G ab).hom.app P ≫
        (overMapPullbackCompSymm ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)
          a b ab h).hom.app ((uliftOverFunctor G U).obj P) =
      (uliftOverFunctor G W).map ((overMapPullbackCompSymm G a b ab h).hom.app P) ≫
        (uliftOverMapPullbackIso G b).hom.app ((overMapPullback a).obj P) ≫
          (overMapPullback b).map ((uliftOverMapPullbackIso G a).hom.app P) :=
  ulift_hom_ext fun ⟨X⟩ p ↦ by
    -- Both sides are the lift of the restriction `q` of `p` along the identification of
    -- `(Over.map a).obj ((Over.map b).obj X)` with `(Over.map ab).obj X`.
    let P' := (uliftOverFunctor.{w'} G U).obj P
    let q := ((overMapPullbackCompSymm G a b ab h).hom.app P).hom.hom.app (op X) p
    have hP := (congrArg (fun k ↦ k.hom.app (op X) p)
      (overMapPullbackCompSymm_hom_app_hom a b ab h P)).trans (congrArg (fun k ↦ k p)
        (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h P.sheaf X))
    have hP' := (congrArg (fun k ↦ k.hom.app (op X) (P.uliftSectionsEquiv _ (ULift.up p)))
      (overMapPullbackCompSymm_hom_app_hom a b ab h P')).trans
        (congrArg (fun k ↦ k (P.uliftSectionsEquiv _ (ULift.up p)))
          (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h P'.sheaf X))
    refine (congrArg (((overMapPullbackCompSymm _ a b ab h).hom.app P').hom.hom.app (op X))
      (uliftOverMapPullbackIso_hom_app_hom_app ab P X p)).trans (hP'.trans ?_)
    refine (P.ulift_map_uliftSectionsEquiv _ p).trans ((congrArg
      (fun q ↦ P.uliftSectionsEquiv _ (ULift.up q)) hP.symm).trans ?_)
    -- On the right-hand side the first map sends the lift of `p` to the lift of `q`, and the two
    -- comparisons send the lift of `q` to the lift of `q`.
    refine Eq.trans ?_ (congrArg (((overMapPullback b).map
      ((uliftOverMapPullbackIso G a).hom.app P)).hom.hom.app (op X)) ((congrArg
        (((uliftOverMapPullbackIso G b).hom.app ((overMapPullback a).obj P)).hom.hom.app (op X))
          (uliftMap_hom_app_uliftSectionsEquiv _ p)).trans
            (uliftOverMapPullbackIso_hom_app_hom_app b ((overMapPullback a).obj P) X q))).symm
    rw [overMapPullback_map_hom]
    exact (uliftOverMapPullbackIso_hom_app_hom_app a P ((Over.map b).obj X) q).symm

end Over

end Torsor

variable (G : Sheaf J GrpCat.{w})

/-- **The lift of torsors as a strong transformation**, from the pseudofunctor of torsors under
`G`, with its fibres lifted to the universes of the target, to the pseudofunctor of torsors under
the lift of `G`. Its component over `U` is the lift of torsors `Torsor.uliftOverFunctor G U`, which
is an equivalence, and its naturality isomorphisms are `Torsor.uliftOverMapPullbackIso`. -/
-- The body is exposed so that the statement of the lemma on the naturality isomorphisms typechecks.
@[expose] def torsorPseudofunctorUlift :
    Pseudofunctor.StrongTrans ((torsorPseudofunctor G).ulift.{w', w' + 1})
      (torsorPseudofunctor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)) where
  app U := ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse ⋙
    Torsor.uliftOverFunctor.{w'} G U.as.unop).toCatHom
  naturality {U _} f := Cat.Hom.isoMk (Functor.isoWhiskerLeft
    (Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse
      (Torsor.uliftOverMapPullbackIso.{w'} G f.as.unop))
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    ((torsorPseudofunctor G).ulift.{w', w' + 1})
    (torsorPseudofunctor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G))
    (fun U ↦ ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse ⋙
      Torsor.uliftOverFunctor.{w'} G U.as.unop).toCatHom)
    (fun {U _} f ↦ Cat.Hom.isoMk (Functor.isoWhiskerLeft
      (Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse
        (Torsor.uliftOverMapPullbackIso.{w'} G f.as.unop))) η
  naturality_id _ :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun _ ↦
      Torsor.uliftOverMapPullbackIso_hom_app_comp_overMapPullbackId _
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun _ ↦
      Torsor.uliftOverMapPullbackIso_hom_app_comp_overMapPullbackCompSymm f.as.unop g.as.unop _
        rfl _

/-- The components of `torsorPseudofunctorUlift` are the lifts of torsors over the slices. -/
@[simp]
lemma torsorPseudofunctorUlift_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorPseudofunctorUlift.{w'} G).app U).toFunctor =
      (Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse ⋙
        Torsor.uliftOverFunctor.{w'} G U.as.unop :=
  (rfl)

/-- The naturality isomorphisms of `torsorPseudofunctorUlift` are the comparisons
`Torsor.uliftOverMapPullbackIso` of the lift with the pullback of torsors. -/
@[simp]
lemma torsorPseudofunctorUlift_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (P : (torsorPseudofunctor G).ulift.{w', w' + 1}.obj U) :
    ((torsorPseudofunctorUlift.{w'} G).naturality f).hom.toNatTrans.app P =
      (Torsor.uliftOverMapPullbackIso.{w'} G f.as.unop).hom.app
        ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse.obj P) :=
  (rfl)

/-- The inverse naturality isomorphisms of `torsorPseudofunctorUlift` are the inverses of the
comparisons `Torsor.uliftOverMapPullbackIso`. -/
@[simp]
lemma torsorPseudofunctorUlift_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ}
    (f : U ⟶ V) (P : (torsorPseudofunctor G).ulift.{w', w' + 1}.obj U) :
    ((torsorPseudofunctorUlift.{w'} G).naturality f).inv.toNatTrans.app P =
      (Torsor.uliftOverMapPullbackIso.{w'} G f.as.unop).inv.app
        ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse.obj P) :=
  (rfl)

/-- The components of `torsorPseudofunctorUlift` are equivalences of categories. -/
instance (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorPseudofunctorUlift.{w'} G).app U).toFunctor.IsEquivalence :=
  ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).symm.trans
    (Torsor.uliftOverFunctor.{w'} G U.as.unop).asEquivalence).isEquivalence_functor

/-- **Torsors form a gerbe**, for a sheaf of groups `G` with values in any universe: the
pseudofunctor `U ↦ Torsor (G.over U)` is a stack for `J` whose fibres are groupoids, with objects
over every `U`, and any two torsors over `U` are locally isomorphic. For values in
`GrpCat.{max u v w}` this is `isGerbe_torsorPseudofunctor`. -/
instance torsorPseudofunctor.isGerbe : (torsorPseudofunctor G).IsGerbe J :=
  have := isGerbe_torsorPseudofunctor.{w}
    ((sheafCompose J GrpCat.uliftFunctor.{max u v, w}).obj G)
  (Pseudofunctor.isGerbe_ulift_iff.{max u v, max (u + 1) (v + 1)} (torsorPseudofunctor G)).1
    (Pseudofunctor.isGerbe_source_of_isEquivalence (torsorPseudofunctorUlift.{max u v} G)
      fun _ ↦ inferInstance)

/-- **Torsors form a stack**, for a sheaf of groups `G` with values in any universe. For values in
`GrpCat.{max u v w}` this is `isStack_torsorPseudofunctor`. -/
theorem torsorPseudofunctor.isStack : (torsorPseudofunctor G).IsStack J :=
  inferInstance

end CategoryTheory.Sheaf
