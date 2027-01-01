/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Functors of free abelian sheaves

Let `Φ : C ⥤ Sheaf J Ab` send an object `U` of a site to a sheaf whose morphisms to an abelian sheaf
`F` are the sections of `F` over `U`, naturally in `U` and `F`: a functor of free abelian sheaves.
`TauCeti.CategoryTheory.FreeSheafSections Φ` records such an identification. The values of the
sheaves are abelian groups of an arbitrary universe, so it exists both for the free sheaves on
representable presheaves (`TauCeti.CategoryTheory.freeYonedaSheafSections`) and for those on
universe-lifted representable presheaves (`TauCeti.CategoryTheory.uliftFreeYonedaSheafSections`).

## Main declarations

* `TauCeti.CategoryTheory.FreeSheafSections Φ`: the identification of the morphisms out of the
  sheaves `Φ U` with sections over `U`;
* `TauCeti.CategoryTheory.FreeSheafSections.sheafSectionsCorepresentableBy`: the sheaf `Φ U`
  corepresents the functor of sections over `U`;
* `TauCeti.CategoryTheory.FreeSheafSections.surjective_precomp_zero`: if restriction of sections
  along `i : U ⟶ V` is surjective, then so is `Ext⁰(Φ V, F) ⟶ Ext⁰(Φ U, F)`.
-/

public section

open CategoryTheory Opposite Abelian

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An identification of the morphisms `Φ U ⟶ F` with the sections over `U` of an abelian sheaf `F`,
natural in `U` and in `F`, for a functor `Φ` from a site to abelian sheaves. -/
structure FreeSheafSections (Φ : C ⥤ Sheaf J AddCommGrpCat.{w}) where
  /-- Morphisms `Φ U ⟶ F` are the sections of `F` over `U`. -/
  equiv (U : C) (F : Sheaf J AddCommGrpCat.{w}) : (Φ.obj U ⟶ F) ≃+ F.obj.obj (op U)
  /-- Precomposition with `Φ i` is the restriction of sections along `i`. -/
  equiv_map_comp {U V : C} (i : U ⟶ V) {F : Sheaf J AddCommGrpCat.{w}} (f : Φ.obj V ⟶ F) :
    equiv U F (Φ.map i ≫ f) = F.obj.map i.op (equiv V F f)
  /-- Composition with `g : F ⟶ G` is the application of `g` to sections. -/
  equiv_comp {U : C} {F G : Sheaf J AddCommGrpCat.{w}} (f : Φ.obj U ⟶ F) (g : F ⟶ G) :
    equiv U G (f ≫ g) = g.hom.app (op U) (equiv U F f)

namespace FreeSheafSections

attribute [simp] equiv_comp

/-- The inverse of the identification with sections is natural in the coefficient sheaf. -/
@[simp]
lemma equiv_symm_comp {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}} (e : FreeSheafSections Φ) {U : C}
    {F G : Sheaf J AddCommGrpCat.{w}} (s : F.obj.obj (op U)) (g : F ⟶ G) :
    (e.equiv U F).symm s ≫ g = (e.equiv U G).symm (g.hom.app (op U) s) := by
  rw [AddEquiv.eq_symm_apply, e.equiv_comp, AddEquiv.apply_symm_apply]

section Corepresentable

variable {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}} (e : FreeSheafSections Φ)

/-- The free abelian sheaf `Φ U` corepresents the functor of sections over `U`. -/
def sheafSectionsCorepresentableBy (U : C) :
    ((sheafSections J AddCommGrpCat.{w}).obj (op U) ⋙ forget AddCommGrpCat).CorepresentableBy
      (Φ.obj U) where
  homEquiv := (e.equiv U _).toEquiv
  homEquiv_comp g f := e.equiv_comp f g

/-- The universal property `sheafSectionsCorepresentableBy` is the identification `equiv` of
morphisms with sections. -/
lemma sheafSectionsCorepresentableBy_homEquiv_apply {U : C} {F : Sheaf J AddCommGrpCat.{w}}
    (f : Φ.obj U ⟶ F) : (e.sheafSectionsCorepresentableBy U).homEquiv f = e.equiv U F f :=
  (rfl)

/-- Under the universal properties of `Γ(V, -)` and `Γ(U, -)`, precomposition with `Φ i` is the
restriction of sections along `i : U ⟶ V`. -/
lemma sheafSectionsCorepresentableBy_homEquiv_map_comp {U V : C} (i : U ⟶ V)
    {F : Sheaf J AddCommGrpCat.{w}} (f : Φ.obj V ⟶ F) :
    (e.sheafSectionsCorepresentableBy U).homEquiv (Φ.map i ≫ f) =
      ((sheafSections J AddCommGrpCat.{w}).map i.op).app F
        ((e.sheafSectionsCorepresentableBy V).homEquiv f) := by
  rw [sheafSectionsCorepresentableBy_homEquiv_apply, sheafSectionsCorepresentableBy_homEquiv_apply]
  exact e.equiv_map_comp i f

end Corepresentable

/-- If restriction of sections along `i` is surjective, then so is `Ext⁰(Φ V, F) ⟶ Ext⁰(Φ U, F)`. -/
lemma surjective_precomp_zero [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
    (e : FreeSheafSections Φ) (F : Sheaf J AddCommGrpCat.{w}) {U V : C} (i : U ⟶ V)
    (hF : Function.Surjective (F.obj.map i.op)) :
    Function.Surjective ((Ext.mk₀.{w'} (Φ.map i)).precomp F (zero_add 0)) := by
  refine (surjective_precomp_mk₀_zero_iff _).2 fun y ↦ ?_
  obtain ⟨t, ht⟩ := hF (e.equiv U F y)
  refine ⟨(e.equiv V F).symm t, (e.equiv U F).injective ?_⟩
  rw [e.equiv_map_comp, AddEquiv.apply_symm_apply, ht]

end FreeSheafSections

end CategoryTheory

end TauCeti
