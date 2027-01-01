/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import Mathlib.Algebra.Group.Action.TransferInstance

/-!
# Transport of torsor structures

An isomorphism from a sheaf of sets to the underlying sheaf of a torsor endows the
source sheaf with a torsor structure under the same group sheaf. More generally, compatible
section equivalences of the underlying sheaves and of the group sheaves transport torsors
even between different coefficient universes.

The shared constructor is `ofSections`. The transport `ofSheafIso` specializes it to an
isomorphism of underlying sheaves, `Torsor.ofIso` to an isomorphism of group sheaves, and
`Torsor.ulift` to the universe lift.
-/

public section

namespace CategoryTheory.Sheaf.Torsor

open Opposite

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} {H : Sheaf J GrpCat.{w'}}

section Sections

variable (P : Torsor H) (Q : Sheaf J (Type w))
    (e : ∀ U : Cᵒᵖ, Q.obj.obj U ≃ P.sheaf.obj.obj U)
    (k : ∀ U : Cᵒᵖ, G.obj.obj U ≃* H.obj.obj U)
    (he : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (p : Q.obj.obj U),
      e V (Q.obj.map f p) = P.sheaf.obj.map f (e U p))
    (hk : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj.obj U),
      k V (G.obj.map f g) = H.obj.map f (k U g))

/-- Transport a torsor along section equivalences of the underlying sheaves and multiplicative
equivalences of the group sections, all compatible with restriction. The sheaf of the result
reduces to the specified sheaf `Q`. -/
@[expose, implicit_reducible] def ofSections : Torsor G where
  sheaf := Q
  mulAction U :=
    letI : MulAction (G.obj.obj U) (P.sheaf.obj.obj U) :=
      MulAction.compHom _ (k U).toMonoidHom
    (e U).mulAction (G.obj.obj U)
  map_smul {U V} f g p := by
    apply (e V).injective
    -- `Equiv.mulAction` and `MulAction.compHom` are local data here, not instances that a
    -- rewriting lemma for `•` could find, so unfold both transported actions.
    change e V (Q.obj.map f ((e U).symm (k U g • e U p))) =
      e V ((e V).symm (k V (G.obj.map f g) • e V (Q.obj.map f p)))
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he, hk, P.map_smul]
  coversTop X := by
    refine J.superset_covering ?_ (P.coversTop X)
    rintro Y f ⟨U, ⟨g⟩⟩
    exact ⟨⟨U.val, U.property.map (e _).symm⟩, ⟨g⟩⟩
  bijective U := by
    let a := Equiv.prodCongr (k U).toEquiv (e U)
    let b := Equiv.prodCongr (e U) (e U)
    have h := b.symm.bijective.comp ((P.bijective U).comp a.bijective)
    convert h using 1
    funext x
    exact Prod.ext rfl ((e U).symm_apply_apply x.2).symm

@[simp]
lemma ofSections_sheaf : (ofSections P Q e k he hk).sheaf = Q :=
  (rfl)

/-- The transported action applies the original action through the section equivalences. -/
lemma ofSections_smul (U : Cᵒᵖ) (g : G.obj.obj U)
    (p : (ofSections P Q e k he hk).sheaf.obj.obj U) :
    g • p = (e U).symm (k U g • e U p) :=
  (rfl)

end Sections

variable {P : Torsor G} {Q : Sheaf J (Type w)} (e : Q ≅ P.sheaf)

/-- Transport a torsor structure across an isomorphism of its underlying sheaf. Its body is
exposed so that morphisms of the transported sheaf can be stated with source or target `Q`. -/
@[expose] def ofSheafIso : Torsor G :=
  ofSections P Q (fun U ↦ (((sheafToPresheaf J _).mapIso e).app U).toEquiv)
    (fun _ ↦ MulEquiv.refl _) (fun f p ↦ e.hom.hom.naturality_apply f p)
    (fun _ _ ↦ rfl)

@[simp]
lemma ofSheafIso_sheaf : (ofSheafIso e).sheaf = Q :=
  (rfl)

/-- The action on the transported torsor is the conjugate of the original action. -/
lemma ofSheafIso_smul (U : Cᵒᵖ) (g : G.obj.obj U) (p : (ofSheafIso e).sheaf.obj.obj U) :
    g • p = e.inv.hom.app U (g • e.hom.hom.app U p) :=
  (rfl)

/-- The given sheaf isomorphism identifies the transported torsor with the original torsor. -/
def ofSheafIsoIso : ofSheafIso e ≅ P :=
  isoMk e fun U g p ↦ by
    rw [ofSheafIso_smul]
    exact (((sheafToPresheaf J _).mapIso e).app U).toEquiv.apply_symm_apply _

@[simp]
lemma ofSheafIsoIso_hom_hom : (ofSheafIsoIso e).hom.hom = e.hom :=
  isoMk_hom_hom _ _

@[simp]
lemma ofSheafIsoIso_inv_hom : (ofSheafIsoIso e).inv.hom = e.inv :=
  isoMk_inv_hom _ _

end CategoryTheory.Sheaf.Torsor
