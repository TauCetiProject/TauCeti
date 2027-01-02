/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# Strong transformations from discrete presheaf pseudofunctors

A strong transformation out of the discrete pseudofunctor of a presheaf is described by
its values at sections, their identifications at equal sections, and their comparison
isomorphisms with restriction. Modifications are described by their components at sections.

The declarations `objApp`, `objAppMap`, `objAppIso` and `modApp` provide these operations
without requiring any groupoid object. For parallel morphisms of presheaves `s t : Q ⟶ P` and a
strong transformation `h` out of the discrete pseudofunctor of `P`, a modification `h ∘ s ⟶ h ∘ t`
is described by its components `cellApp` at the sections `r` of `Q`, or by the morphisms `arrowApp`
when `r` is regarded as an arrow between given sections of `P`; `isoOfCells` builds an invertible
modification from its components, and `comp_precomp_map_eq_iff` tests on components whether a
modification `h ⟶ h'` is compatible with such modifications. For a fixed section `x`,
`sectionEvaluation H x` is the functor `h ↦ objApp h x`; `sectionEvaluationMapIso` and
`precomp_comp_sectionEvaluation` describe it at restrictions and at images of sections.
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
@[simp, reassoc]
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

/-- The comparison of `h` with restriction, at a section `x`: the naturality isomorphism
`naturalityObjIso` of `h` at the section of the discrete pseudofunctor given by `x`. -/
def objAppIso (f : a ⟶ b) (x : P.obj a.as) :
    objApp h (P.map f.as x) ≅ (H.map f).toFunctor.obj (objApp h x) :=
  h.naturalityObjIso f ((ofPresheaf.objEquiv a.as).symm x)

/-- The comparison `objAppIso` is the naturality isomorphism of `h` at the section `x`. -/
lemma objAppIso_hom (f : a ⟶ b) (x : P.obj a.as) :
    (objAppIso h f x).hom =
      (h.naturality f).hom.toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x) :=
  naturalityObjIso_hom h f _

/-- The inverse of `objAppIso` is the inverse naturality isomorphism of `h` at the section `x`. -/
lemma objAppIso_inv (f : a ⟶ b) (x : P.obj a.as) :
    (objAppIso h f x).inv =
      (h.naturality f).inv.toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x) :=
  naturalityObjIso_inv h f _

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
  rw [objAppIso_hom]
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
  simp only [objAppIso_hom]
  exact (aux (StrongTrans.naturality_comp_hom_app h f g ((ofPresheaf.objEquiv a.as).symm x))
    ((Cat.Hom.toNatIso (H.mapComp f g)).inv_hom_id_app (objApp h x))).trans
      (congrArg (· ≫ _) (map_eq_objAppMap h _))

/-- The comparison with restriction of the composite of `h` with the transformation induced by a
morphism of presheaves. -/
lemma objAppIso_ofPresheafMap_comp_hom {Q : Cᵒᵖ ⥤ Type w} (q : Q ⟶ P) (f : a ⟶ b)
    (x : Q.obj a.as) :
    (objAppIso (ofPresheafMap.{w'} q ≫ h) f x).hom =
      objAppMap h (NatTrans.naturality_apply q f.as x) ≫ (objAppIso h f (q.app a.as x)).hom := by
  simp only [objAppIso_hom]
  exact StrongTrans.comp_naturality_hom_app (ofPresheafMap.{w'} q) h f _

end Cell

section ModApp

variable {P : Cᵒᵖ ⥤ Type w} {h h' : ofPresheaf.{w'} P ⟶ H} (m : h ⟶ h')
  {a b : LocallyDiscrete Cᵒᵖ}

/-- The component of a modification between strong transformations out of the discrete
pseudofunctor of `P` at a section of `P`. -/
abbrev modApp (x : P.obj a.as) : objApp h x ⟶ objApp h' x :=
  (m.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x)

/-- The components of a modification are natural for the identifications at equal sections. -/
@[reassoc]
lemma modApp_comp_objAppMap {x y : P.obj a.as} (p : x = y) :
    modApp m x ≫ objAppMap h' p = objAppMap h p ≫ modApp m y := by
  subst p
  simp

/-- The components of a modification are compatible with restriction. -/
@[reassoc]
lemma modApp_comp_objAppIso_hom (f : a ⟶ b) (x : P.obj a.as) :
    modApp m (P.map f.as x) ≫ (objAppIso h' f x).hom =
      (objAppIso h f x).hom ≫ (H.map f).toFunctor.map (modApp m x) := by
  rw [objAppIso_hom, objAppIso_hom, ← naturalityObjIso_hom, ← naturalityObjIso_hom]
  exact app_comp_naturalityObjIso_hom m f ((ofPresheaf.objEquiv a.as).symm x)

variable {h'' : ofPresheaf.{w'} P ⟶ H} (m' : h' ⟶ h'')

/-- The components of a composite of modifications are the composites of the components. -/
@[reassoc]
lemma modApp_comp (x : P.obj a.as) : modApp (m ≫ m') x = modApp m x ≫ modApp m' x :=
  rfl

/-- The component at `r` of the restriction of a modification `m` along a morphism of presheaves `σ`
is the component of `m` at `σ r`. The sources and the targets of the two sides agree by definition
of `ofPresheafMap`. -/
lemma modApp_precomp_map {Q : Cᵒᵖ ⥤ Type w} (σ : Q ⟶ P) (r : Q.obj a.as) :
    modApp ((precomp H (ofPresheafMap.{w'} σ)).map m) r = modApp m (σ.app a.as r) :=
  rfl

/-- Modifications with the same components at all sections are equal. -/
lemma hom_ext_modApp {m₁ m₂ : h ⟶ h'}
    (w : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (x : P.obj a.as), modApp m₁ x = modApp m₂ x) : m₁ = m₂ := by
  ext a x
  -- `x` is an object of the fibre, and `(objEquiv a.as).symm (objEquiv a.as x)` is `x` by
  -- definition.
  exact w (ofPresheaf.objEquiv a.as x)

end ModApp

section Evaluation

variable {P : Cᵒᵖ ⥤ Type w} {a : LocallyDiscrete Cᵒᵖ}

variable (H) in
/-- Evaluation at a section `x` of a presheaf `P`, as a functor on the category of strong
transformations from the discrete pseudofunctor of `P` to `H`: it sends `h` to its value
`objApp h x`, and a modification `m` to its component `modApp m x`. This is `evaluation` at the
object of the discrete pseudofunctor given by `x`. -/
abbrev sectionEvaluation (x : P.obj a.as) : (ofPresheaf.{w'} P ⟶ H) ⥤ H.obj a :=
  evaluation H ((ofPresheaf.objEquiv a.as).symm x)

variable (H) in
/-- Evaluation at the restriction of a section `x` along `f` is evaluation at `x` followed by the
functor `H(f)`. The component at `h` is `objAppIso h f x`. -/
def sectionEvaluationMapIso {b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : P.obj a.as) :
    sectionEvaluation.{w'} H (P.map f.as x) ≅
      sectionEvaluation.{w'} H x ⋙ (H.map f).toFunctor :=
  NatIso.ofComponents (fun h ↦ objAppIso h f x) fun m ↦ modApp_comp_objAppIso_hom m f x

/-- The components of `sectionEvaluationMapIso` are the comparisons with restriction. -/
@[simp]
lemma sectionEvaluationMapIso_hom_app {b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : P.obj a.as)
    (h : ofPresheaf.{w'} P ⟶ H) :
    (sectionEvaluationMapIso H f x).hom.app h = (objAppIso h f x).hom :=
  (rfl)

/-- The components of the inverse of `sectionEvaluationMapIso` are the inverses of the comparisons
with restriction. -/
@[simp]
lemma sectionEvaluationMapIso_inv_app {b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : P.obj a.as)
    (h : ofPresheaf.{w'} P ⟶ H) :
    (sectionEvaluationMapIso H f x).inv.app h = (objAppIso h f x).inv :=
  (rfl)

variable (H) in
/-- Precomposition with the transformation induced by a morphism of presheaves `σ`, followed by
evaluation at `r`, is evaluation at `σ r`. -/
lemma precomp_comp_sectionEvaluation {Q : Cᵒᵖ ⥤ Type w} (σ : Q ⟶ P) (r : Q.obj a.as) :
    precomp H (ofPresheafMap.{w'} σ) ⋙ sectionEvaluation H r =
      sectionEvaluation H (σ.app a.as r) := by
  rw [precomp_comp_evaluation, ofPresheafMap_app_toFunctor_obj_objEquiv_symm]

end Evaluation

section Arrow

variable {P Q : Cᵒᵖ ⥤ Type w} {s t : Q ⟶ P} {h : ofPresheaf.{w'} P ⟶ H}
  (β : ofPresheafMap.{w'} s ≫ h ⟶ ofPresheafMap.{w'} t ≫ h) {a b : LocallyDiscrete Cᵒᵖ}

/-- The component of a modification `β : h ∘ s ⟶ h ∘ t` at a section `r` of `Q`, a morphism
from `h (s r)` to `h (t r)`: the component `modApp β r`, with its source and target read as values
of `h`. -/
def cellApp (r : Q.obj a.as) :
    objApp h (s.app a.as r) ⟶ objApp h (t.app a.as r) :=
  modApp β r

/-- The definition of `cellApp`, whose body is not exposed. -/
lemma cellApp_def (r : Q.obj a.as) :
    cellApp β r = (β.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm r) :=
  (rfl)

/-- The morphism from `h x` to `h y` attached by a modification `β : h ∘ s ⟶ h ∘ t` to a
section `r` of `Q` with `s r = x` and `t r = y`, regarded as an arrow from `x` to `y`. -/
def arrowApp (r : Q.obj a.as) {x y : P.obj a.as} (hs : s.app a.as r = x)
    (ht : t.app a.as r = y) : objApp h x ⟶ objApp h y :=
  objAppMap h hs.symm ≫ cellApp β r ≫ objAppMap h ht

/-- The definition of `arrowApp`, whose body is not exposed. -/
lemma arrowApp_def (r : Q.obj a.as) {x y : P.obj a.as} (hs : s.app a.as r = x)
    (ht : t.app a.as r = y) :
    arrowApp β r hs ht = objAppMap h hs.symm ≫ cellApp β r ≫ objAppMap h ht :=
  (rfl)

/-- The components of an invertible modification are isomorphisms. -/
instance isIso_cellApp [IsIso β] (r : Q.obj a.as) : IsIso (cellApp β r) :=
  have : IsIso (β.as.app a) := by
    rw [← asIso_hom β, ← StrongTrans.isoApp_hom]
    infer_instance
  ((Cat.Hom.toNatIso (asIso (β.as.app a))).app _).isIso_hom

/-- The morphisms attached to arrows by an invertible modification are isomorphisms. -/
instance isIso_arrowApp [IsIso β] (r : Q.obj a.as) {x y : P.obj a.as} (hs : s.app a.as r = x)
    (ht : t.app a.as r = y) : IsIso (arrowApp β r hs ht) := by
  rw [arrowApp_def]
  infer_instance

/-- Between the source and the target of `r` themselves, `arrowApp` is the component at `r`. -/
@[simp]
lemma arrowApp_rfl (r : Q.obj a.as) : arrowApp β r rfl rfl = cellApp β r := by
  simp [arrowApp]

/-- Equal arrows have equal images. -/
lemma arrowApp_congr {r r' : Q.obj a.as} (hr : r = r') {x y : P.obj a.as}
    (hs : s.app a.as r = x) (ht : t.app a.as r = y) :
    arrowApp β r hs ht = arrowApp β r' (hr ▸ hs) (hr ▸ ht) := by
  subst hr
  rfl

/-- Identifications of the target are absorbed by `arrowApp`. -/
@[reassoc (attr := simp)]
lemma arrowApp_comp_objAppMap (r : Q.obj a.as) {x y z : P.obj a.as}
    (hs : s.app a.as r = x) (ht : t.app a.as r = y) (p : y = z) :
    arrowApp β r hs ht ≫ objAppMap h p = arrowApp β r hs (ht.trans p) := by
  simp [arrowApp]

/-- Identifications of the source are absorbed by `arrowApp`. -/
@[reassoc (attr := simp)]
lemma objAppMap_comp_arrowApp (r : Q.obj a.as) {x y z : P.obj a.as}
    (hs : s.app a.as r = x) (ht : t.app a.as r = y) (p : z = x) :
    objAppMap h p ≫ arrowApp β r hs ht = arrowApp β r (hs.trans p.symm) ht := by
  simp [arrowApp]

/-- The components of a modification are compatible with restriction. -/
lemma cellApp_map (f : a ⟶ b) (r : Q.obj a.as) :
    cellApp β (a := b) (Q.map f.as r) ≫ objAppMap h (NatTrans.naturality_apply t f.as r) ≫
        (objAppIso h f (t.app a.as r)).hom =
      objAppMap h (NatTrans.naturality_apply s f.as r) ≫
        (objAppIso h f (s.app a.as r)).hom ≫ (H.map f).toFunctor.map (cellApp β r) := by
  have hm := StrongTrans.app_comp_naturalityObjIso_hom β f ((ofPresheaf.objEquiv a.as).symm r)
  have key (q : Q ⟶ P) := objAppIso_ofPresheafMap_comp_hom h q f r
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom] at hm
  simp only [objAppIso_hom] at key ⊢
  exact (congrArg (_ ≫ ·) (key t)).symm.trans <| hm.trans <|
    (congrArg (· ≫ _) (key s)).trans (Category.assoc _ _ _)

/-- The morphisms `arrowApp` are compatible with restriction. -/
lemma arrowApp_map (f : a ⟶ b) (r : Q.obj a.as) {x y : P.obj a.as}
    (hs : s.app a.as r = x) (ht : t.app a.as r = y) :
    arrowApp β (a := b) (Q.map f.as r)
        ((NatTrans.naturality_apply s f.as r).trans (congrArg (P.map f.as) hs))
        ((NatTrans.naturality_apply t f.as r).trans (congrArg (P.map f.as) ht)) ≫
          (objAppIso h f y).hom =
      (objAppIso h f x).hom ≫ (H.map f).toFunctor.map (arrowApp β r hs ht) := by
  subst hs ht
  simp [arrowApp, cellApp_map β f r]

/-- Build an invertible modification `h ∘ s ≅ h ∘ t` from isomorphisms `h (s r) ≅ h (t r)` at the
sections `r` of `Q` that are compatible with restriction. -/
def isoOfCells (h : ofPresheaf.{w'} P ⟶ H)
    (cell : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : Q.obj a.as),
      objApp h (s.app a.as r) ≅ objApp h (t.app a.as r))
    (hcell : ∀ ⦃a b : LocallyDiscrete Cᵒᵖ⦄ (f : a ⟶ b) (r : Q.obj a.as),
      (cell (a := b) (Q.map f.as r)).hom ≫
          objAppMap h (NatTrans.naturality_apply t f.as r) ≫
            (objAppIso h f (t.app a.as r)).hom =
        objAppMap h (NatTrans.naturality_apply s f.as r) ≫
          (objAppIso h f (s.app a.as r)).hom ≫ (H.map f).toFunctor.map (cell r).hom) :
    ofPresheafMap.{w'} s ≫ h ≅ ofPresheafMap.{w'} t ≫ h :=
  have key {a : LocallyDiscrete Cᵒᵖ} {r r' : Q.obj a.as} (p : r = r') :
      objAppMap h (congrArg (s.app a.as) p) ≫ (cell r').hom =
        (cell r).hom ≫ objAppMap h (congrArg (t.app a.as) p) := by
    subst p
    simp
  -- Naturality in the fibres is `key`, after `map_eq_objAppMap` identifies the images of the
  -- morphisms of the discrete fibres. Compatibility with restriction is `hcell`, after
  -- `objAppIso_hom` identifies the naturality isomorphisms with `objAppIso` and
  -- `objAppIso_ofPresheafMap_comp_hom` computes those of the composites.
  -- The goals are only type-correct up to unfolding `ofPresheaf.objEquiv`, so the steps are
  -- composed as terms rather than with `rw`.
  StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun r ↦ cell (ofPresheaf.objEquiv a.as r)) (fun {_ _} φ ↦
        (congrArg (· ≫ _) (map_eq_objAppMap h _)).trans <|
          (key (ofPresheaf.eq_of_hom (X := a.as) φ)).trans
            (congrArg (_ ≫ ·) (map_eq_objAppMap h _)).symm)))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun r ↦
      (congrArg (_ ≫ ·) (objAppIso_hom _ f (ofPresheaf.objEquiv _ r))).symm.trans <|
      (congrArg (_ ≫ ·)
        (objAppIso_ofPresheafMap_comp_hom h t f (ofPresheaf.objEquiv _ r))).trans <|
        (hcell f (ofPresheaf.objEquiv _ r)).trans <| (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _)
            (objAppIso_ofPresheafMap_comp_hom h s f (ofPresheaf.objEquiv _ r))).symm.trans <|
          congrArg (· ≫ _) (objAppIso_hom _ f (ofPresheaf.objEquiv _ r)))

/-- The components of `isoOfCells` are the given isomorphisms. -/
@[simp]
lemma cellApp_isoOfCells_hom (h : ofPresheaf.{w'} P ⟶ H)
    (cell : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : Q.obj a.as),
      objApp h (s.app a.as r) ≅ objApp h (t.app a.as r))
    (hcell) (r : Q.obj a.as) : cellApp (isoOfCells h cell hcell).hom r = (cell r).hom :=
  (rfl)

section Comp

variable {β₁ β₂ : ofPresheafMap.{w'} s ≫ h ⟶ ofPresheafMap.{w'} t ≫ h}
  {t' : Q ⟶ P} (γ : ofPresheafMap.{w'} t ≫ h ⟶ ofPresheafMap.{w'} t' ≫ h)
  {h' : ofPresheaf.{w'} P ⟶ H} (l : h ⟶ h')
  (β' : ofPresheafMap.{w'} s ≫ h' ⟶ ofPresheafMap.{w'} t ≫ h')

/-- The components of the identity modification of `h ∘ s` are identities. -/
@[simp]
lemma cellApp_id (h : ofPresheaf.{w'} P ⟶ H) (r : Q.obj a.as) :
    -- The implicit arguments are given because their unification from `𝟙 _` is slow.
    cellApp (s := s) (t := s) (h := h) (𝟙 _) r = 𝟙 (objApp h (s.app a.as r)) :=
  (rfl)

/-- The components of a composite `h ∘ s ⟶ h ∘ t ⟶ h ∘ t'` are the composites of the components. -/
@[simp, reassoc]
lemma cellApp_comp (r : Q.obj a.as) : cellApp (β ≫ γ) r = cellApp β r ≫ cellApp γ r := by
  rw [cellApp_def, cellApp_def, cellApp_def]
  exact modApp_comp (P := Q) β γ r

/-- Modifications `h ∘ s ⟶ h ∘ t` with the same components at all sections are equal. -/
lemma hom_ext_cellApp
    (w : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : Q.obj a.as), cellApp β₁ r = cellApp β₂ r) : β₁ = β₂ :=
  -- `cellApp` is by definition `modApp`, with its source and target read as values of `h`.
  hom_ext_modApp (P := Q) w

/-- The component at `r` of a modification `β : h ∘ s ⟶ h ∘ t` followed by the restriction of
`l : h ⟶ h'` along `t`. -/
lemma modApp_comp_precomp_map (r : Q.obj a.as) :
    modApp (β ≫ (precomp H (ofPresheafMap.{w'} t)).map l) r =
      cellApp β r ≫ modApp l (t.app a.as r) :=
  -- By `modApp_comp` and `modApp_precomp_map`. Since `cellApp` is `modApp` with its source and
  -- target read as values of `h`, the equation is type-correct only up to unfolding
  -- `ofPresheafMap`, so these lemmas cannot be used with `rw`.
  modApp_comp _ _ r

/-- The component at `r` of the restriction of `l : h ⟶ h'` along `s` followed by a modification
`β' : h' ∘ s ⟶ h' ∘ t`. -/
lemma modApp_precomp_map_comp (r : Q.obj a.as) :
    modApp ((precomp H (ofPresheafMap.{w'} s)).map l ≫ β') r =
      modApp l (s.app a.as r) ≫ cellApp β' r :=
  -- The same unfolding as in `modApp_comp_precomp_map`.
  modApp_comp _ _ r

/-- Compatibility of a modification with the images of a section `r`, regarded as an arrow between
given sections, is compatibility with the components at `r`. -/
lemma arrowApp_comp_modApp_iff (r : Q.obj a.as) {x y : P.obj a.as} (hs : s.app a.as r = x)
    (ht : t.app a.as r = y) :
    arrowApp β r hs ht ≫ modApp l y = modApp l x ≫ arrowApp β' r hs ht ↔
      cellApp β r ≫ modApp l (t.app a.as r) = modApp l (s.app a.as r) ≫ cellApp β' r := by
  subst hs ht
  rw [arrowApp_rfl, arrowApp_rfl]

/-- A modification `l : h ⟶ h'` is compatible with modifications `β : h ∘ s ⟶ h ∘ t` and
`β' : h' ∘ s ⟶ h' ∘ t` if and only if its components at the sections `s r` and `t r` are compatible
with the components of `β` and `β'` at `r`. -/
lemma comp_precomp_map_eq_iff :
    β ≫ (precomp H (ofPresheafMap.{w'} t)).map l = (precomp H (ofPresheafMap.{w'} s)).map l ≫ β' ↔
      ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : Q.obj a.as),
        cellApp β r ≫ modApp l (t.app a.as r) = modApp l (s.app a.as r) ≫ cellApp β' r :=
  ⟨fun w _ r ↦ (modApp_comp_precomp_map β l r).symm.trans
      ((congrArg (modApp · r) w).trans (modApp_precomp_map_comp l β' r)),
    fun w ↦ hom_ext_modApp fun _ r ↦ (modApp_comp_precomp_map β l r).trans
      ((w r).trans (modApp_precomp_map_comp l β' r).symm)⟩

end Comp

end Arrow

end CategoryTheory.Pseudofunctor.StrongTrans
