/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# Restriction of torsors along isomorphic functors and composites

Let `u` and `u'` be isomorphic continuous functors of sites along which torsors restrict, and let
`G` be a sheaf of groups on the target. The sheaves of groups `u_* G` and `u'_* G` are isomorphic.
This file shows that, after this change of group, restricting a `G`-torsor along `u` is restricting
it along `u'`. Since restricting along `v` and then along `u` is restricting along `u ⋙ v`, this
also compares the restriction along a composite, and along the identity, with the restriction along
any functor isomorphic to it.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictFunctorIso`: restriction along isomorphic functors.
* `CategoryTheory.Sheaf.Torsor.restrictFunctorCompIso`: restriction along `v` and then along `u` is
  restriction along a functor isomorphic to `u ⋙ v`.
* `CategoryTheory.Sheaf.Torsor.restrictFunctorIdIso`: restriction along a functor isomorphic to the
  identity is isomorphic to the identity, after the corresponding change of group.
-/

public section

open CategoryTheory Opposite

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  {L : GrothendieckTopology E}

section Iso

variable {K} {u u' : C ⥤ D} [u.IsContinuous J K] [Functor.PreservesLocallyNonempty.{w} u J K]
  (e : u ≅ u') {G : Sheaf K GrpCat.{w}}
  (α : letI := Functor.isContinuous_of_iso e J K
    (u.sheafPushforwardContinuous GrpCat.{w} J K).obj G ≅
      (u'.sheafPushforwardContinuous GrpCat.{w} J K).obj G)
  (hα : letI := Functor.isContinuous_of_iso e J K
    α = (Functor.sheafPushforwardContinuousIso e GrpCat.{w} J K).app G)

/-- **Restriction of torsors along isomorphic functors.** For an isomorphism `e : u ≅ u'`,
restricting `G`-torsors along `u` is restricting them along `u'`, once the groups `u_* G` and
`u'_* G` are identified by the isomorphism `α` which `e` induces. The isomorphism `α` is an argument
so that it can be given in the form in which the pushforwards at hand are compared. -/
def restrictFunctorIso :
    letI := Functor.isContinuous_of_iso e J K
    letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := K) e.inv
    restrictFunctor J u G ⋙ ofIsoFunctor α ≅ restrictFunctor J u' G :=
  letI := Functor.isContinuous_of_iso e J K
  letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := K) e.inv
  NatIso.ofComponents
    (fun Q ↦ isoMk ((Functor.sheafPushforwardContinuousIso e (Type w) J K).app Q.sheaf)
      fun U g p ↦ by
        subst hα
        refine (Q.map_smul (e.inv.app U.unop).op _ p).trans (congrArg (· • _) ?_)
        -- The group acts through the restriction along `e.hom`, which that along `e.inv` cancels.
        exact congrArg
          (fun φ : (u'.sheafPushforwardContinuous GrpCat.{w} J K).obj G ⟶ _ ↦ φ.hom.app U g)
          ((Functor.sheafPushforwardContinuousIso e GrpCat.{w} J K).app G).inv_hom_id)
    fun f ↦ isoMk_hom_naturality _ _ _ _ (by
      simp only [Functor.comp_map, ofIsoFunctor_map_hom]
      simp only [restrictFunctor_map, restrictMap_hom]
      exact (Functor.sheafPushforwardContinuousIso e (Type w) J K).hom.naturality f.hom)

/-- Over `U`, the isomorphism `restrictFunctorIso J e α hα` restricts sections of `Q` along
`e.inv.app U : u'(U) ⟶ u(U)`. -/
@[simp]
lemma restrictFunctorIso_hom_app_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    ((restrictFunctorIso J e α hα).hom.app Q).hom.hom.app U =
      Q.sheaf.obj.map (e.inv.app U.unop).op := by
  let := Functor.isContinuous_of_iso e J K
  have h : ((restrictFunctorIso J e α hα).hom.app Q).hom =
      (Functor.sheafPushforwardContinuousIso e (Type w) J K).hom.app Q.sheaf :=
    -- The components of `restrictFunctorIso` are built by `isoMk`.
    isoMk_hom_hom _ _
  exact congrArg (fun φ ↦ φ.hom.app U) h

/-- Over `U`, the inverse of `restrictFunctorIso J e α hα` restricts sections of `Q` along
`e.hom.app U : u(U) ⟶ u'(U)`. -/
@[simp]
lemma restrictFunctorIso_inv_app_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    ((restrictFunctorIso J e α hα).inv.app Q).hom.hom.app U =
      Q.sheaf.obj.map (e.hom.app U.unop).op := by
  let := Functor.isContinuous_of_iso e J K
  have h : ((restrictFunctorIso J e α hα).inv.app Q).hom =
      (Functor.sheafPushforwardContinuousIso e (Type w) J K).inv.app Q.sheaf :=
    -- The components of `restrictFunctorIso` are built by `isoMk`.
    isoMk_inv_hom _ _
  exact congrArg (fun φ ↦ φ.hom.app U) h

end Iso

section Comp

variable {u : C ⥤ D} {v : D ⥤ E} {t : C ⥤ E} (e : u ⋙ v ≅ t)
  [u.IsContinuous J K] [v.IsContinuous K L]
  [Functor.PreservesLocallyNonempty.{w} u J K] [Functor.PreservesLocallyNonempty.{w} v K L]
  (G : Sheaf L GrpCat.{w})

/-- **Restriction of torsors along a composite.** Restricting torsors along `v` and then along `u`
is, up to the identification of the groups `u_* (v_* G)` and `t_* G`, restricting them along a
functor `t` isomorphic to `u ⋙ v`. -/
def restrictFunctorCompIso :
    letI := Functor.isContinuous_comp' e J K L
    letI := Functor.PreservesLocallyNonempty.comp.{w} u v J K L
    letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := L) e.inv
    restrictFunctor K v G ⋙ restrictFunctor J u _ ⋙
        ofIsoFunctor ((Functor.sheafPushforwardContinuousComp' e GrpCat.{w} J K L).app G) ≅
      restrictFunctor J t G :=
  letI := Functor.isContinuous_comp u v J K L
  letI := Functor.isContinuous_comp' e J K L
  letI := Functor.PreservesLocallyNonempty.comp.{w} u v J K L
  -- `(Q.restrict K v).restrict J u` is `Q.restrict J (u ⋙ v)` by definition, just as the groups
  -- `u_* (v_* G)` and `(u ⋙ v)_* G` are equal in `Functor.sheafPushforwardContinuousComp`.
  let i := restrictFunctorIso J e
    ((Functor.sheafPushforwardContinuousComp' e GrpCat.{w} J K L).app G) (by ext; simp)
  NatIso.ofComponents (fun Q ↦ i.app Q) fun f ↦
    (congrArg (fun φ ↦ (ofIsoFunctor _).map φ ≫ _) (restrictMap_restrictMap J u K v f)).trans
      (i.hom.naturality f)

/-- Over `U`, the isomorphism `restrictFunctorCompIso J K e G` restricts sections of `Q` along
`e.inv.app U : t(U) ⟶ v(u(U))`. -/
@[simp]
lemma restrictFunctorCompIso_hom_app_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    ((restrictFunctorCompIso J K e G).hom.app Q).hom.hom.app U =
      Q.sheaf.obj.map (e.inv.app U.unop).op :=
  letI := Functor.isContinuous_comp u v J K L
  letI := Functor.PreservesLocallyNonempty.comp.{w} u v J K L
  -- The components of `restrictFunctorCompIso` are those of `restrictFunctorIso`, by definition.
  restrictFunctorIso_hom_app_hom_hom_app J e _ (by ext; simp) Q U

/-- Over `U`, the inverse of `restrictFunctorCompIso J K e G` restricts sections of `Q` along
`e.hom.app U : v(u(U)) ⟶ t(U)`. -/
@[simp]
lemma restrictFunctorCompIso_inv_app_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    ((restrictFunctorCompIso J K e G).inv.app Q).hom.hom.app U =
      Q.sheaf.obj.map (e.hom.app U.unop).op :=
  letI := Functor.isContinuous_comp u v J K L
  letI := Functor.PreservesLocallyNonempty.comp.{w} u v J K L
  -- The components of `restrictFunctorCompIso` are those of `restrictFunctorIso`, by definition.
  restrictFunctorIso_inv_app_hom_hom_app J e _ (by ext; simp) Q U

end Comp

section Id

variable {s : C ⥤ C} (i : s ≅ 𝟭 C) (H : Sheaf J GrpCat.{w})

/-- Restriction of torsors along a functor isomorphic to the identity is isomorphic to the identity,
up to the corresponding identification of the groups. -/
def restrictFunctorIdIso :
    letI := Functor.isContinuous_of_iso i.symm J J
    letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := J) i.hom
    restrictFunctor J s H ⋙
        ofIsoFunctor ((Functor.sheafPushforwardContinuousId' i GrpCat.{w} J).app H) ≅ 𝟭 _ :=
  letI := Functor.isContinuous_of_iso i.symm J J
  letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := J) i.hom
  -- `Q.restrict J (𝟭 C)` is `Q` by definition, just as the groups `(𝟭 C)_* H` and `H` are equal in
  -- `Functor.sheafPushforwardContinuousId`.
  let j := restrictFunctorIso J i
    ((Functor.sheafPushforwardContinuousId' i GrpCat.{w} J).app H) (by ext; simp)
  NatIso.ofComponents (fun Q ↦ j.app Q) fun f ↦
    (j.hom.naturality f).trans (congrArg (_ ≫ ·) (restrictMap_id_functor J f))

/-- Over `U`, the isomorphism `restrictFunctorIdIso J i H` restricts sections of `Q` along
`i.inv.app U : U ⟶ s(U)`. -/
@[simp]
lemma restrictFunctorIdIso_hom_app_hom_hom_app (Q : Torsor H) (U : Cᵒᵖ) :
    ((restrictFunctorIdIso J i H).hom.app Q).hom.hom.app U =
      Q.sheaf.obj.map (i.inv.app U.unop).op :=
  letI := Functor.isContinuous_of_iso i.symm J J
  letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := J) i.hom
  -- The components of `restrictFunctorIdIso` are those of `restrictFunctorIso`, by definition.
  restrictFunctorIso_hom_app_hom_hom_app J i _ (by ext; simp) Q U

/-- Over `U`, the inverse of `restrictFunctorIdIso J i H` restricts sections of `Q` along
`i.hom.app U : s(U) ⟶ U`. -/
@[simp]
lemma restrictFunctorIdIso_inv_app_hom_hom_app (Q : Torsor H) (U : Cᵒᵖ) :
    ((restrictFunctorIdIso J i H).inv.app Q).hom.hom.app U =
      Q.sheaf.obj.map (i.hom.app U.unop).op :=
  letI := Functor.isContinuous_of_iso i.symm J J
  letI := Functor.PreservesLocallyNonempty.of_natTrans.{w} (J := J) (K := J) i.hom
  -- The components of `restrictFunctorIdIso` are those of `restrictFunctorIso`, by definition.
  restrictFunctorIso_inv_app_hom_hom_app J i _ (by ext; simp) Q U

end Id

end CategoryTheory.Sheaf.Torsor
