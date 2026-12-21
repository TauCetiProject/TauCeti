/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Functor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# Restriction of Isom torsors

The torsor of local isomorphisms between two objects of an abelian-banded gerbe
commutes with restriction along a site arrow, by equivariance of the presheaf
comparison of local morphisms.
-/

public section

universe v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{v'}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J]

/-- The comparison of Isom torsors with restriction along a site arrow. -/
noncomputable def sheafHomTorsorRestrictionIso {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) :
    (b.sheafHomTorsorFunctor V).obj
      (op ((F.map f.op.toLoc).toFunctor.obj y), (F.map f.op.toLoc).toFunctor.obj z) ≅
    (Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) f).obj
      ((b.sheafHomTorsorFunctor U).obj (op y, z)) :=
  Sheaf.Torsor.isoMk
    ((fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
      (F.overMapCompPresheafHomIso y z f).symm)
    (b.overMapCompPresheafHomIso_inv_app_smul f
      (IsGerbe.exists_covering_iso _ _) (IsGerbe.exists_covering_iso _ _))

/-- The comparison on sections is the inverse restriction comparison of Hom presheaves. -/
@[simp]
lemma sheafHomTorsorRestrictionIso_hom_app {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj y)
      ((F.map f.op.toLoc).toFunctor.obj z)).obj T) :
    (b.sheafHomTorsorRestrictionIso f y z).hom.hom.hom.app T p =
      (F.overMapCompPresheafHomIso y z f).inv.app T p := by
  unfold sheafHomTorsorRestrictionIso
  -- The source sheaf is the underlying sheaf of the Isom-torsor functor.
  erw [Sheaf.Torsor.isoMk_hom_hom]
  -- The preimage along the sheaf inclusion has the original presheaf map as its underlying map.
  rfl

/-- The inverse comparison sends a local morphism to its transport to the pulled-back endpoints. -/
@[simp]
lemma sheafHomTorsorRestrictionIso_inv_hom_app {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom y z).obj ((Over.map f).op.obj T)) :
    (b.sheafHomTorsorRestrictionIso f y z).inv.hom.hom.app T p =
      (F.overMapCompPresheafHomIso y z f).hom.app T p := by
  unfold sheafHomTorsorRestrictionIso
  -- The target sheaf is obtained by restriction of the Isom-torsor functor.
  erw [Sheaf.Torsor.isoMk_inv_hom]
  -- The preimage along the sheaf inclusion has the original presheaf map as its underlying map.
  rfl

end CategoryTheory.Pseudofunctor.AbelianBanding
