/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import Mathlib.Algebra.Group.Action.TransferInstance

/-!
# Transport of a torsor along an isomorphism of its underlying sheaf

An isomorphism from a sheaf of sets to the underlying sheaf of a torsor endows the
source sheaf with a torsor structure under the same group sheaf.
-/

public section

namespace CategoryTheory.Sheaf.Torsor

open Opposite

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} {P : Torsor G} {Q : Sheaf J (Type w)} (e : Q ≅ P.sheaf)

private def sectionsEquiv (U : Cᵒᵖ) : Q.obj.obj U ≃ P.sheaf.obj.obj U :=
  (((sheafToPresheaf J _).mapIso e).app U).toEquiv

private lemma sectionsEquiv_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (p : Q.obj.obj U) :
    sectionsEquiv e V (Q.obj.map f p) = P.sheaf.obj.map f (sectionsEquiv e U p) :=
  e.hom.hom.naturality_apply f p

/-- Transport a torsor structure across an isomorphism of its underlying sheaf. Its body is
exposed so that morphisms of the transported sheaf can be stated with source or target `Q`. -/
@[expose] def ofSheafIso : Torsor G where
  sheaf := Q
  mulAction U :=
    let E : Q.obj.obj U ≃ P.sheaf.obj.obj U := (((sheafToPresheaf J _).mapIso e).app U).toEquiv
    E.mulAction (G.obj.obj U)
  map_smul {U V} f g p := by
    apply (sectionsEquiv e V).injective
    simp only [Equiv.smul_def]
    -- Express the transferred action using the section equivalences at the two site objects.
    change sectionsEquiv e V (Q.obj.map f ((sectionsEquiv e U).symm (g • sectionsEquiv e U p))) =
      sectionsEquiv e V ((sectionsEquiv e V).symm (G.obj.map f g •
        sectionsEquiv e V (Q.obj.map f p)))
    rw [sectionsEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      sectionsEquiv_naturality, P.map_smul]
  coversTop X := by
    refine J.superset_covering ?_ (P.coversTop X)
    rintro Y f ⟨U, ⟨g⟩⟩
    exact ⟨⟨U.val, U.property.map (sectionsEquiv e _).symm⟩, ⟨g⟩⟩
  bijective U := by
    let a := Equiv.prodCongr (Equiv.refl (G.obj.obj U)) (sectionsEquiv e U)
    let b := Equiv.prodCongr (sectionsEquiv e U) (sectionsEquiv e U)
    have h := b.symm.bijective.comp ((P.bijective U).comp a.bijective)
    convert h using 1
    funext x
    exact Prod.ext rfl ((sectionsEquiv e U).symm_apply_apply x.2).symm

@[simp]
lemma ofSheafIso_sheaf : (ofSheafIso e).sheaf = Q :=
  (rfl)

/-- The action on the transported torsor is the conjugate of the original action. -/
lemma ofSheafIso_smul (U : Cᵒᵖ) (g : G.obj.obj U) (p : (ofSheafIso e).sheaf.obj.obj U) :
    g • p = e.inv.hom.app U (g • e.hom.hom.app U p) :=
  (rfl)

/-- The given sheaf isomorphism identifies the transported torsor with the original torsor. -/
def ofSheafIsoIso : ofSheafIso e ≅ P :=
  isoMk e (fun U _g _p ↦ (sectionsEquiv e U).apply_symm_apply _)

@[simp]
lemma ofSheafIsoIso_hom_hom : (ofSheafIsoIso e).hom.hom = e.hom :=
  isoMk_hom_hom _ _

@[simp]
lemma ofSheafIsoIso_inv_hom : (ofSheafIsoIso e).inv.hom = e.inv :=
  isoMk_inv_hom _ _

end CategoryTheory.Sheaf.Torsor
