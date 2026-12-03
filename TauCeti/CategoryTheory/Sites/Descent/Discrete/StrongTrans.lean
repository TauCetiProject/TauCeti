/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# Strong transformations from discrete presheaf pseudofunctors

A strong transformation out of the discrete pseudofunctor of a presheaf is described by
its values at sections, their identifications at equal sections, and their comparison
isomorphisms with restriction. Modifications are described by their components at sections.

The declarations `objApp`, `objAppMap`, `objAppIso` and `modApp` provide these operations
without requiring any groupoid object.
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}

-- The binders of this section are variables, so that their universe levels are determined before
-- the statements are elaborated.
section Cell

variable {P : Cᵒᵖ ⥤ Type w} (h : ofPresheaf.{w'} P ⟶ H) {a b c : LocallyDiscrete Cᵒᵖ}

/-- The value of a strong transformation `h` out of the discrete pseudofunctor of `P` at a section
`x` of `P`. -/
abbrev objApp (x : P.obj a.as) : H.obj a :=
  (h.app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm x)

/-- The identification of the values of `h` at equal sections. -/
def objAppMap {x y : P.obj a.as} (p : x = y) : objApp h x ⟶ objApp h y :=
  (h.app a).toFunctor.map (ofPresheaf.homMk (X := a.as) p)

/-- The identification at `rfl` is the identity. -/
@[simp]
lemma objAppMap_rfl (x : P.obj a.as) : objAppMap h (rfl : x = x) = 𝟙 _ :=
  (congrArg (h.app a).toFunctor.map (Subsingleton.elim _ _)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- Identifications compose. -/
@[reassoc (attr := simp)]
lemma objAppMap_trans {x y z : P.obj a.as} (p : x = y) (q : y = z) :
    objAppMap h p ≫ objAppMap h q = objAppMap h (p.trans q) := by
  subst p q
  simp

/-- The identification of the values of `h` at equal sections, as an isomorphism. -/
@[expose, simps] def objAppMapIso {x y : P.obj a.as} (p : x = y) : objApp h x ≅ objApp h y where
  hom := objAppMap h p
  inv := objAppMap h p.symm

instance isIso_objAppMap {x y : P.obj a.as} (p : x = y) : IsIso (objAppMap h p) :=
  (objAppMapIso h p).isIso_hom

/-- Every morphism of a fibre of the discrete pseudofunctor is mapped to an identification. -/
lemma map_eq_objAppMap {x y : P.obj a.as}
    (φ : (ofPresheaf.objEquiv.{w'} (P := P) a.as).symm x ⟶ (ofPresheaf.objEquiv a.as).symm y) :
    (h.app a).toFunctor.map φ = objAppMap h (ofPresheaf.eq_of_hom (X := a.as) φ) :=
  congrArg (h.app a).toFunctor.map (Subsingleton.elim _ _)

/-- The comparison of `h` with restriction, at a section `x`. -/
@[expose] def objAppIso (f : a ⟶ b) (x : P.obj a.as) :
    objApp h (P.map f.as x) ≅ (H.map f).toFunctor.obj (objApp h x) :=
  (Cat.Hom.toNatIso (h.naturality f)).app ((ofPresheaf.objEquiv a.as).symm x)

/-- The comparisons with restriction are natural for the identifications at equal sections. -/
@[reassoc]
lemma objAppMap_comp_objAppIso_hom (f : a ⟶ b) {x y : P.obj a.as} (p : x = y) :
    objAppMap h (congrArg (P.map f.as) p) ≫ (objAppIso h f y).hom =
      (objAppIso h f x).hom ≫ (H.map f).toFunctor.map (objAppMap h p) := by
  subst p
  simp

/-- The unit coherence of `objAppIso`. -/
@[reassoc]
lemma objAppIso_id_hom_comp_mapId (x : P.obj a.as) (p : P.map (𝟙 a : a ⟶ a).as x = x) :
    (objAppIso h (𝟙 a) x).hom ≫ (H.mapId a).hom.toNatTrans.app (objApp h x) = objAppMap h p := by
  have := StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app h (𝟙 a) rfl
    ((ofPresheaf.objEquiv a.as).symm x)
  rw [mapId'_eq_mapId] at this
  exact this.trans (map_eq_objAppMap h _)

/-- The composition coherence of `objAppIso`. -/
@[reassoc]
lemma objAppIso_comp_hom_comp_mapComp (f : a ⟶ b) (g : b ⟶ c) (x : P.obj a.as)
    (p : P.map (f ≫ g).as x = P.map g.as (P.map f.as x)) :
    (objAppIso h (f ≫ g) x).hom ≫ (H.mapComp f g).hom.toNatTrans.app (objApp h x) =
      objAppMap h p ≫ (objAppIso h g (P.map f.as x)).hom ≫
        (H.map g).toFunctor.map (objAppIso h f x).hom := by
  have aux {D : Type _} [Category D] {x₁ x₂ x₃ x₄ x₅ : D} {k : x₁ ⟶ x₅} {k₁ : x₁ ⟶ x₂}
      {k₂ : x₂ ⟶ x₃} {k₃ : x₃ ⟶ x₄} {i : x₄ ⟶ x₅} {j : x₅ ⟶ x₄} (hk : k = k₁ ≫ k₂ ≫ k₃ ≫ i)
      (hi : i ≫ j = 𝟙 _) : k ≫ j = k₁ ≫ k₂ ≫ k₃ := by simp [hk, hi]
  exact (aux (StrongTrans.naturality_comp_hom_app h f g ((ofPresheaf.objEquiv a.as).symm x))
    ((Cat.Hom.toNatIso (H.mapComp f g)).inv_hom_id_app (objApp h x))).trans
      (congrArg (· ≫ (objAppIso h g (P.map f.as x)).hom ≫
        (H.map g).toFunctor.map (objAppIso h f x).hom) (map_eq_objAppMap h _))

/-- The comparison with restriction of the composite of `h` with the transformation induced by a
morphism of presheaves. -/
lemma objAppIso_ofPresheafMap_comp_hom {Q : Cᵒᵖ ⥤ Type w} (q : Q ⟶ P) (f : a ⟶ b)
    (x : Q.obj a.as) :
    (objAppIso (ofPresheafMap.{w'} q ≫ h) f x).hom =
      objAppMap h (NatTrans.naturality_apply q f.as x) ≫ (objAppIso h f (q.app a.as x)).hom :=
  StrongTrans.comp_naturality_hom_app (ofPresheafMap.{w'} q) h f _

end Cell

section ModApp

variable {P : Cᵒᵖ ⥤ Type w} {h h' : ofPresheaf.{w'} P ⟶ H} (m : h ⟶ h')
  {a b : LocallyDiscrete Cᵒᵖ}

/-- The component of a modification between strong transformations out of the discrete
pseudofunctor of `P` at a section of `P`. -/
abbrev modApp (x : P.obj a.as) : objApp h x ⟶ objApp h' x :=
  (m.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x)

/-- The components of an invertible modification and its inverse compose to the identity. -/
@[simp]
lemma modApp_hom_inv_id (e : h ≅ h') (x : P.obj a.as) : modApp e.hom x ≫ modApp e.inv x = 𝟙 _ :=
  congrArg (fun k ↦ (k.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x)) e.hom_inv_id

/-- The components of the inverse of an invertible modification and of the modification itself
compose to the identity. -/
@[simp]
lemma modApp_inv_hom_id (e : h ≅ h') (x : P.obj a.as) : modApp e.inv x ≫ modApp e.hom x = 𝟙 _ :=
  congrArg (fun k ↦ (k.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x)) e.inv_hom_id

/-- The component of an invertible modification at a section. -/
@[expose, simps]
def modAppIso (e : h ≅ h') (x : P.obj a.as) : objApp h x ≅ objApp h' x where
  hom := modApp e.hom x
  inv := modApp e.inv x

end ModApp

end CategoryTheory.Pseudofunctor.StrongTrans
