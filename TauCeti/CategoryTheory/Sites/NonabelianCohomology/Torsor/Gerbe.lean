/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift

/-!
# The gerbe of torsors, for sheaves of groups in every universe

Let `(C, J)` be a site with objects in `Type u` and morphisms in `Type v`, and let `G` be a sheaf
of groups on it with values in `GrpCat.{w}`, for an arbitrary universe `w`. This file proves that
the pseudofunctor of torsors `CategoryTheory.Sheaf.torsorPseudofunctor G` is a stack for `J`
(`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`) and a gerbe
(`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor`).

The theorems `CategoryTheory.Sheaf.isStack_torsorPseudofunctor_of_large` and
`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor_of_large` are the cases of values in
`GrpCat.{max u v w}`: they glue torsors from families of sections indexed by the objects of the
slices, which need not exist in a smaller universe. A torsor under `G` has no more sections than
`G`, so the result holds in every universe. This matters on the big site `Over S` of a scheme
`S : Scheme.{u}`, whose objects are in `Type (u + 1)` while the sheaves `𝔾ₘ` and `μ_n` have values
in `Type u`.

The general case follows from the case of large universes. Let `G'` be the sheaf of groups `G` with
its values lifted to a larger universe.

* Lifting the sections (`Torsor.ulift`) is an equivalence `Torsor.uliftFunctor G` from the
  torsors under `G` to those under `G'`, by
  `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift`.
* The lift commutes with the restriction of torsors along a continuous and cocontinuous functor
  (`Torsor.uliftRestrictIso`), in particular with the pullbacks between slices
  (`Torsor.uliftOverMapPullbackIso`), and there it is compatible with the unit and composition
  isomorphisms.
* Hence it is a strong transformation `torsorPseudofunctorUlift G` to `torsorPseudofunctor G'`
  from the pseudofunctor `torsorPseudofunctor G` with its fibres lifted
  (`CategoryTheory.Pseudofunctor.ulift`), and its components are equivalences. Being a gerbe is
  invariant under such transformations and under lifting the fibres.

The construction of `torsorPseudofunctorUlift G` from comparison isomorphisms with the pullbacks
between slices, and the lemmas on their compatibility with the unit and composition isomorphisms,
follow that of the strong transformation `CategoryTheory.Sheaf.torsorPseudofunctorMap` induced by
a homomorphism of sheaves of groups, in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.PseudofunctorMap`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.uliftOverFunctor`: the lift of torsors over the slice at `U`.
* `CategoryTheory.Sheaf.torsorPseudofunctorUlift`: the lift of torsors as a strong transformation.
* `CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor`,
  `CategoryTheory.Sheaf.isStack_torsorPseudofunctor`: torsors form a gerbe, and a stack, for sheaves
  of groups with values in any universe.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the stack of torsors
  under a sheaf of groups.
-/

public noncomputable section

universe w' w v u

namespace CategoryTheory.Sheaf

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Torsor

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

/-- The components of `uliftOverMapPullbackIso` are the isomorphisms `uliftRestrictIso`. -/
@[simp]
lemma uliftOverMapPullbackIso_hom_app (a : V ⟶ U) (P : Torsor (G.over U)) :
    (uliftOverMapPullbackIso.{w'} G a).hom.app P =
      (uliftRestrictIso.{w'} (J.over V) (Over.map a) P).hom :=
  (rfl)

/-- The components of the inverse of `uliftOverMapPullbackIso` are the inverses of the
isomorphisms `uliftRestrictIso`. -/
@[simp]
lemma uliftOverMapPullbackIso_inv_app (a : V ⟶ U) (P : Torsor (G.over U)) :
    (uliftOverMapPullbackIso.{w'} G a).inv.app P =
      (uliftRestrictIso.{w'} (J.over V) (Over.map a) P).inv :=
  (rfl)

/-- The isomorphism `uliftOverMapPullbackIso` sends the lift of a section to its lift. It is not a
`simp` lemma, for the reason given at `uliftRestrictIso_hom_hom_app`. -/
lemma uliftOverMapPullbackIso_hom_app_hom_app (a : V ⟶ U) (P : Torsor (G.over U)) (X : Over V)
    (p : ((overMapPullback a).obj P).sheaf.obj.obj (op X)) :
    ((uliftOverMapPullbackIso.{w'} G a).hom.app P).hom.hom.app (op X)
      (((overMapPullback a).obj P).uliftSectionsEquiv (op X) (ULift.up p)) =
      P.uliftSectionsEquiv (op ((Over.map a).obj X)) (ULift.up p) :=
  uliftRestrictIso_hom_hom_app (Over.map a) P p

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
      (torsorPseudofunctor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)) :=
  let F := (torsorPseudofunctor G).ulift.{w', w' + 1}
  let F' := torsorPseudofunctor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)
  let app (U : LocallyDiscrete Cᵒᵖ) : F.obj U ⟶ F'.obj U :=
    ((Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse ⋙
      Torsor.uliftOverFunctor.{w'} G U.as.unop).toCatHom
  let naturality {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) : F.map f ≫ app V ≅ app U ≫ F'.map f :=
    Cat.Hom.isoMk (Functor.isoWhiskerLeft
      (Pseudofunctor.ulift.equivalence.{w', w' + 1} (torsorPseudofunctor G) U).inverse
        (Torsor.uliftOverMapPullbackIso.{w'} G f.as.unop))
  { app := app
    naturality := naturality
    naturality_naturality :=
      Pseudofunctor.naturality_naturality_of_locallyDiscrete F F' app naturality
    naturality_id _ :=
      Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun _ ↦
        Torsor.uliftOverMapPullbackIso_hom_app_comp_overMapPullbackId _
    naturality_comp f g :=
      Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun _ ↦
        Torsor.uliftOverMapPullbackIso_hom_app_comp_overMapPullbackCompSymm f.as.unop g.as.unop _
          rfl _ }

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
pseudofunctor `U ↦ Torsor (G.over U)` is a stack for `J` whose fibres are groupoids, which is
locally nonempty and any two of whose objects over `U` are locally isomorphic. Here the fibre over
every `U` is even nonempty, as it contains the trivial torsor `Torsor.trivial (G.over U)`. For
values in `GrpCat.{max u v w}` this is `isGerbe_torsorPseudofunctor_of_large`. -/
instance isGerbe_torsorPseudofunctor : (torsorPseudofunctor G).IsGerbe J :=
  have := isGerbe_torsorPseudofunctor_of_large.{w}
    ((sheafCompose J GrpCat.uliftFunctor.{max u v, w}).obj G)
  (Pseudofunctor.isGerbe_ulift_iff.{max u v, max (u + 1) (v + 1)} (torsorPseudofunctor G)).1
    (Pseudofunctor.isGerbe_source_of_isEquivalence (torsorPseudofunctorUlift.{max u v} G)
      fun _ ↦ inferInstance)

/-- **Torsors form a stack**, for a sheaf of groups `G` with values in any universe. For values in
`GrpCat.{max u v w}` this is `isStack_torsorPseudofunctor_of_large`. -/
theorem isStack_torsorPseudofunctor : (torsorPseudofunctor G).IsStack J :=
  inferInstance

end CategoryTheory.Sheaf
