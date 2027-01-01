/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# Restriction of torsors along a composite

Let `u : C ⥤ D` and `v : D ⥤ E` be functors of sites along which torsors restrict, and let `t` be
a functor isomorphic to `u ⋙ v`. For a sheaf of groups `G` on `E`, the sheaves of groups
`u_* (v_* G)` and `t_* G` are isomorphic. This file shows that, after this change of group,
restricting a `G`-torsor along `v` and then along `u` is restricting it along `t`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictCompIso`: the comparison for one torsor.
* `CategoryTheory.Sheaf.Torsor.restrictFunctorCompIso`: the comparison as an isomorphism of
  functors.
* `CategoryTheory.Sheaf.Torsor.restrictFunctorIdIso`: restriction along a functor isomorphic to the
  identity is isomorphic to the identity, after the corresponding change of group.
-/

public section

open CategoryTheory Opposite

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  {L : GrothendieckTopology E} {u : C ⥤ D} {v : D ⥤ E} {t : C ⥤ E} (e : u ⋙ v ≅ t)
  [u.IsContinuous J K] [v.IsContinuous K L] [t.IsContinuous J L]
  [Functor.PreservesLocallyNonempty.{w} u J K] [Functor.PreservesLocallyNonempty.{w} v K L]
  [Functor.PreservesLocallyNonempty.{w} t J L] {G : Sheaf L GrpCat.{w}}

/-- Restricting a `G`-torsor `Q` along `v` and then along `u` is restricting it along a functor `t`
isomorphic to `u ⋙ v`, once the groups `u_* (v_* G)` and `t_* G` are identified. -/
def restrictCompIso (Q : Torsor G) :
    ofIso ((Functor.sheafPushforwardContinuousComp' e GrpCat.{w} J K L).app G)
      ((Q.restrict K v).restrict J u) ≅ Q.restrict J t :=
  isoMk ((Functor.sheafPushforwardContinuousComp' e (Type w) J K L).app Q.sheaf) fun U g p ↦ by
    refine (Q.map_smul (e.inv.app U.unop).op _ p).trans (congrArg (· • _) ?_)
    -- The group acts through the restriction along `e.hom`, which that along `e.inv` cancels.
    exact congrArg (fun φ : (t.sheafPushforwardContinuous GrpCat.{w} J L).obj G ⟶ _ ↦
      φ.hom.app U g)
        ((Functor.sheafPushforwardContinuousComp' e GrpCat.{w} J K L).app G).inv_hom_id

/-- Over `U`, the isomorphism `restrictCompIso J K e Q` restricts sections of `Q` along
`e.inv.app U : t(U) ⟶ v(u(U))`. -/
@[simp]
lemma restrictCompIso_hom_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    (restrictCompIso J K e Q).hom.hom.hom.app U = Q.sheaf.obj.map (e.inv.app U.unop).op := by
  have h : (restrictCompIso J K e Q).hom.hom =
      (Functor.sheafPushforwardContinuousComp' e (Type w) J K L).hom.app Q.sheaf :=
    isoMk_hom_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app U) h).trans
    (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app e (Type w) J K L Q.sheaf U)

/-- Over `U`, the inverse of `restrictCompIso J K e Q` restricts sections of `Q` along
`e.hom.app U : v(u(U)) ⟶ t(U)`. -/
@[simp]
lemma restrictCompIso_inv_hom_hom_app (Q : Torsor G) (U : Cᵒᵖ) :
    (restrictCompIso J K e Q).inv.hom.hom.app U = Q.sheaf.obj.map (e.hom.app U.unop).op := by
  have h : (restrictCompIso J K e Q).inv.hom =
      (Functor.sheafPushforwardContinuousComp' e (Type w) J K L).inv.app Q.sheaf :=
    isoMk_inv_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app U) h).trans
    (Functor.sheafPushforwardContinuousComp'_inv_app_hom_app e (Type w) J K L Q.sheaf U)

variable (G) in
/-- **Restriction of torsors along a composite.** Restricting torsors along `v` and then along `u`
is, up to the identification of the groups `u_* (v_* G)` and `t_* G`, restricting them along a
functor `t` isomorphic to `u ⋙ v`. -/
def restrictFunctorCompIso :
    restrictFunctor K v G ⋙ restrictFunctor J u _ ⋙
        ofIsoFunctor ((Functor.sheafPushforwardContinuousComp' e GrpCat.{w} J K L).app G) ≅
      restrictFunctor J t G :=
  NatIso.ofComponents (restrictCompIso J K e) fun f ↦ isoMk_hom_naturality _ _ _ _ (by
    -- All functors involved restrict the underlying morphisms of sheaves.
    have h : (restrictMap J u (restrictMap K v f)).hom =
        (v.sheafPushforwardContinuous (Type w) K L ⋙
          u.sheafPushforwardContinuous (Type w) J K).map f.hom :=
      (restrictMap_hom J u _).trans (congrArg _ (restrictMap_hom K v f))
    rw [Functor.comp_map, Functor.comp_map, ofIsoFunctor_map_hom, restrictFunctor_map,
      restrictFunctor_map, restrictFunctor_map, restrictMap_hom]
    exact (congrArg (· ≫ _) h).trans
      ((Functor.sheafPushforwardContinuousComp' e (Type w) J K L).hom.naturality f.hom))

@[simp]
lemma restrictFunctorCompIso_hom_app (Q : Torsor G) :
    (restrictFunctorCompIso J K e G).hom.app Q = (restrictCompIso J K e Q).hom :=
  (rfl)

@[simp]
lemma restrictFunctorCompIso_inv_app (Q : Torsor G) :
    (restrictFunctorCompIso J K e G).inv.app Q = (restrictCompIso J K e Q).inv :=
  (rfl)

section Id

variable {s : C ⥤ C} (i : s ≅ 𝟭 C) [s.IsContinuous J J]
  [Functor.PreservesLocallyNonempty.{w} s J J] {H : Sheaf J GrpCat.{w}}

/-- Restricting an `H`-torsor `Q` along a functor `s` isomorphic to the identity does not change it,
once the groups `s_* H` and `H` are identified. -/
def restrictIdIso (Q : Torsor H) :
    ofIso ((Functor.sheafPushforwardContinuousId' i GrpCat.{w} J).app H) (Q.restrict J s) ≅ Q :=
  isoMk ((Functor.sheafPushforwardContinuousId' i (Type w) J).app Q.sheaf) fun U g p ↦ by
    refine (Q.map_smul (i.inv.app U.unop).op _ p).trans (congrArg (· • _) ?_)
    -- The group acts through the restriction along `i.hom`, which that along `i.inv` cancels.
    exact congrArg (fun φ : H ⟶ H ↦ φ.hom.app U g)
      ((Functor.sheafPushforwardContinuousId' i GrpCat.{w} J).app H).inv_hom_id

/-- Over `U`, the isomorphism `restrictIdIso J i Q` restricts sections of `Q` along
`i.inv.app U : U ⟶ s(U)`. -/
@[simp]
lemma restrictIdIso_hom_hom_hom_app (Q : Torsor H) (U : Cᵒᵖ) :
    (restrictIdIso J i Q).hom.hom.hom.app U = Q.sheaf.obj.map (i.inv.app U.unop).op := by
  have h : (restrictIdIso J i Q).hom.hom =
      (Functor.sheafPushforwardContinuousId' i (Type w) J).hom.app Q.sheaf :=
    isoMk_hom_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app U) h).trans
    (Functor.sheafPushforwardContinuousId'_hom_app_hom_app i (Type w) J Q.sheaf U)

/-- Over `U`, the inverse of `restrictIdIso J i Q` restricts sections of `Q` along
`i.hom.app U : s(U) ⟶ U`. -/
@[simp]
lemma restrictIdIso_inv_hom_hom_app (Q : Torsor H) (U : Cᵒᵖ) :
    (restrictIdIso J i Q).inv.hom.hom.app U = Q.sheaf.obj.map (i.hom.app U.unop).op := by
  have h : (restrictIdIso J i Q).inv.hom =
      (Functor.sheafPushforwardContinuousId' i (Type w) J).inv.app Q.sheaf :=
    isoMk_inv_hom _ _
  exact (congrArg (fun φ ↦ φ.hom.app U) h).trans
    (Functor.sheafPushforwardContinuousId'_inv_app_hom_app i (Type w) J Q.sheaf U)

variable (H) in
/-- Restriction of torsors along a functor isomorphic to the identity is isomorphic to the identity,
up to the corresponding identification of the groups. -/
def restrictFunctorIdIso :
    restrictFunctor J s H ⋙
        ofIsoFunctor ((Functor.sheafPushforwardContinuousId' i GrpCat.{w} J).app H) ≅ 𝟭 _ :=
  NatIso.ofComponents (restrictIdIso J i) fun f ↦ isoMk_hom_naturality _ _ _ _ (by
    rw [Functor.comp_map, ofIsoFunctor_map_hom, restrictFunctor_map, restrictMap_hom]
    exact (Functor.sheafPushforwardContinuousId' i (Type w) J).hom.naturality f.hom)

@[simp]
lemma restrictFunctorIdIso_hom_app (Q : Torsor H) :
    (restrictFunctorIdIso J i H).hom.app Q = (restrictIdIso J i Q).hom :=
  (rfl)

@[simp]
lemma restrictFunctorIdIso_inv_app (Q : Torsor H) :
    (restrictFunctorIdIso J i H).inv.app Q = (restrictIdIso J i Q).inv :=
  (rfl)

end Id

end CategoryTheory.Sheaf.Torsor
