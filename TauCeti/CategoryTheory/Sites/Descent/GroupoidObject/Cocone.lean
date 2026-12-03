/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map

/-!
# Cocones under a groupoid object

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`, and
let `H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor. A cocone under `G` with values in `H` is a
strong transformation `h : X ⟶ H` from the discrete pseudofunctor of `X`, with an invertible
modification `β : h ∘ s ≅ h ∘ t` such that `β (c r r') = β r ≫ β r'` for composable arrows `r` and
`r'`. This file shows that a cocone extends to a strong transformation from the pseudofunctor
`U ↦ (X(U), R(U))` of `G` to `H`, and that every such strong transformation restricts to a cocone.
That the two constructions are inverse to each other, as an equivalence of categories, is proved in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence`.

To keep the computations in the fibres of `H`, a strong transformation `h : P ⟶ H` out of a discrete
pseudofunctor is described by its values `objApp h x` at the sections `x` of `P`, the
identifications `objAppMap h p` of its values at equal sections and its comparisons `objAppIso h f
x` with restriction, and a modification `β : h ∘ s ⟶ h ∘ t` by its components `cellApp β r` at the
sections `r` of `R`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Cocone G H`: cocones under `G` with values in `H`.
* `TauCeti.CategoryTheory.GroupoidObject.isoOfCells`: build an invertible modification
  `h ∘ s ≅ h ∘ t` from isomorphisms at the sections of `R`.
* `TauCeti.CategoryTheory.GroupoidObject.arrowIso G`: the tautological invertible modification
  between the two composites `R ⟶ X ⟶ (X, R)`.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.toStrongTrans`: the strong transformation given by a
  cocone.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.ofStrongTrans`: the cocone given by a strong
  transformation.

## References

* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}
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

section Arrow

variable {h : ofPresheaf.{w'} G.X ⟶ H}
  (β : ofPresheafMap.{w'} G.s ≫ h ⟶ ofPresheafMap.{w'} G.t ≫ h) {a b : LocallyDiscrete Cᵒᵖ}

/-- The component of a modification `β : h ∘ s ⟶ h ∘ t` at a section `r` of the presheaf of
arrows, a morphism from `h (s r)` to `h (t r)`. -/
-- The body is exposed so that `cellApp` can be compared with the components of explicit
-- modifications.
@[expose] def cellApp (r : G.R.obj a.as) :
    objApp h (G.s.app a.as r) ⟶ objApp h (G.t.app a.as r) :=
  (β.as.app a).toNatTrans.app ((ofPresheaf.objEquiv a.as).symm r)

/-- The morphism from `h x` to `h y` attached by a modification `β : h ∘ s ⟶ h ∘ t` to an arrow
`r` from `x` to `y`. -/
def arrowApp (r : G.R.obj a.as) {x y : G.X.obj a.as} (hs : G.s.app a.as r = x)
    (ht : G.t.app a.as r = y) : objApp h x ⟶ objApp h y :=
  objAppMap h hs.symm ≫ cellApp β r ≫ objAppMap h ht

/-- The definition of `arrowApp`, whose body is not exposed. -/
lemma arrowApp_eq (r : G.R.obj a.as) {x y : G.X.obj a.as} (hs : G.s.app a.as r = x)
    (ht : G.t.app a.as r = y) :
    arrowApp β r hs ht = objAppMap h hs.symm ≫ cellApp β r ≫ objAppMap h ht :=
  (rfl)

/-- Between the source and the target of `r` themselves, `arrowApp` is the component at `r`. -/
@[simp]
lemma arrowApp_rfl (r : G.R.obj a.as) : arrowApp β r rfl rfl = cellApp β r := by
  simp [arrowApp]

/-- Equal arrows have equal images. -/
lemma arrowApp_congr {r r' : G.R.obj a.as} (hr : r = r') {x y : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) :
    arrowApp β r hs ht = arrowApp β r' (hr ▸ hs) (hr ▸ ht) := by
  subst hr
  rfl

/-- Identifications of the target are absorbed by `arrowApp`. -/
@[reassoc (attr := simp)]
lemma arrowApp_comp_objAppMap (r : G.R.obj a.as) {x y z : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) (p : y = z) :
    arrowApp β r hs ht ≫ objAppMap h p = arrowApp β r hs (ht.trans p) := by
  simp [arrowApp]

/-- Identifications of the source are absorbed by `arrowApp`. -/
@[reassoc (attr := simp)]
lemma objAppMap_comp_arrowApp (r : G.R.obj a.as) {x y z : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) (p : z = x) :
    objAppMap h p ≫ arrowApp β r hs ht = arrowApp β r (hs.trans p.symm) ht := by
  simp [arrowApp]

/-- The components of a modification are compatible with restriction. -/
lemma cellApp_map (f : a ⟶ b) (r : G.R.obj a.as) :
    cellApp β (a := b) (G.R.map f.as r) ≫ objAppMap h (NatTrans.naturality_apply G.t f.as r) ≫
        (objAppIso h f (G.t.app a.as r)).hom =
      objAppMap h (NatTrans.naturality_apply G.s f.as r) ≫
        (objAppIso h f (G.s.app a.as r)).hom ≫ (H.map f).toFunctor.map (cellApp β r) := by
  have hm := StrongTrans.app_comp_naturalityObjIso_hom β f ((ofPresheaf.objEquiv a.as).symm r)
  have key (q : G.R ⟶ G.X) := objAppIso_ofPresheafMap_comp_hom h q f r
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom] at hm
  exact (congrArg (_ ≫ ·) (key G.t)).symm.trans <| hm.trans <|
    (congrArg (· ≫ _) (key G.s)).trans (Category.assoc _ _ _)

/-- The morphisms `arrowApp` are compatible with restriction. -/
lemma arrowApp_map (f : a ⟶ b) (r : G.R.obj a.as) {x y : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y)
    (hs' : G.s.app b.as (G.R.map f.as r) = G.X.map f.as x)
    (ht' : G.t.app b.as (G.R.map f.as r) = G.X.map f.as y) :
    arrowApp β (a := b) (G.R.map f.as r) hs' ht' ≫ (objAppIso h f y).hom =
      (objAppIso h f x).hom ≫ (H.map f).toFunctor.map (arrowApp β r hs ht) := by
  subst hs ht
  simp [arrowApp, cellApp_map β f r]

/-- Build an invertible modification `h ∘ s ≅ h ∘ t` from isomorphisms `h (s r) ≅ h (t r)` at the
sections `r` of the presheaf of arrows that are compatible with restriction. -/
def isoOfCells (h : ofPresheaf.{w'} G.X ⟶ H)
    (cell : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : G.R.obj a.as),
      objApp h (G.s.app a.as r) ≅ objApp h (G.t.app a.as r))
    (hcell : ∀ ⦃a b : LocallyDiscrete Cᵒᵖ⦄ (f : a ⟶ b) (r : G.R.obj a.as),
      (cell (a := b) (G.R.map f.as r)).hom ≫
          objAppMap h (NatTrans.naturality_apply G.t f.as r) ≫
            (objAppIso h f (G.t.app a.as r)).hom =
        objAppMap h (NatTrans.naturality_apply G.s f.as r) ≫
          (objAppIso h f (G.s.app a.as r)).hom ≫ (H.map f).toFunctor.map (cell r).hom) :
    ofPresheafMap.{w'} G.s ≫ h ≅ ofPresheafMap.{w'} G.t ≫ h :=
  have key {a : LocallyDiscrete Cᵒᵖ} {r r' : G.R.obj a.as} (p : r = r') :
      objAppMap h (congrArg (G.s.app a.as) p) ≫ (cell r').hom =
        (cell r).hom ≫ objAppMap h (congrArg (G.t.app a.as) p) := by
    subst p
    simp
  StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun r ↦ cell (ofPresheaf.objEquiv a.as r)) (fun {_ _} φ ↦
        (congrArg (· ≫ _) (map_eq_objAppMap h _)).trans <|
          (key (ofPresheaf.eq_of_hom (X := a.as) φ)).trans
            (congrArg (_ ≫ ·) (map_eq_objAppMap h _)).symm)))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun r ↦
      (congrArg (_ ≫ ·)
        (StrongTrans.comp_naturality_hom_app (ofPresheafMap.{w'} G.t) h f r)).trans <|
        (hcell f (ofPresheaf.objEquiv _ r)).trans <| (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _)
            (StrongTrans.comp_naturality_hom_app (ofPresheafMap.{w'} G.s) h f r)).symm)

/-- The components of `isoOfCells` are the given isomorphisms. -/
@[simp]
lemma cellApp_isoOfCells_hom (h : ofPresheaf.{w'} G.X ⟶ H)
    (cell : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (r : G.R.obj a.as),
      objApp h (G.s.app a.as r) ≅ objApp h (G.t.app a.as r))
    (hcell) (r : G.R.obj a.as) : cellApp (isoOfCells h cell hcell).hom r = (cell r).hom :=
  (rfl)

end Arrow

section Cocone

variable (G H) in
/-- A cocone under the groupoid object `G = (X, R, s, t, e, c, i)` with values in a pseudofunctor
`H`: a strong transformation `h : X ⟶ H` and an invertible modification `β : h ∘ s ≅ h ∘ t` with
`β (c r r') = β r ≫ β r'` for every pair of composable arrows (Stacks, Lemma 78.23.2 (044U)). -/
structure Cocone where
  /-- The underlying strong transformation from the presheaf of objects. -/
  hom : ofPresheaf.{w'} G.X ⟶ H
  /-- The invertible modification between its composites with `s` and `t`. -/
  iso : ofPresheafMap.{w'} G.s ≫ hom ≅ ofPresheafMap.{w'} G.t ≫ hom
  /-- The invertible modification sends composites of arrows to composites. -/
  cellApp_c {a : LocallyDiscrete Cᵒᵖ} (r r' : G.R.obj a.as)
    (h : G.t.app a.as r = G.s.app a.as r') :
    arrowApp iso.hom (G.c r r' h) (G.s_c r r' h) (G.t_c r r' h) =
      cellApp iso.hom r ≫ objAppMap hom h ≫ cellApp iso.hom r'

namespace Cocone

variable (c : Cocone.{w'} G H) {a b : LocallyDiscrete Cᵒᵖ}

/-- The morphism of `H` attached by a cocone to a morphism of the groupoid of sections of `G`. -/
def map {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    objApp c.hom x.as ⟶ objApp c.hom y.as :=
  arrowApp c.iso.hom φ.arr φ.s_arr φ.t_arr

/-- The definition of `map`, whose body is not exposed. -/
lemma map_def {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    c.map φ = arrowApp c.iso.hom φ.arr φ.s_arr φ.t_arr := (rfl)

/-- A cocone sends composites of arrows to composites, for arrows between given objects. -/
lemma arrowApp_c {r r' r'' : G.R.obj a.as} {x y z : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) (hs' : G.s.app a.as r' = y)
    (ht' : G.t.app a.as r' = z) (hs'' : G.s.app a.as r'' = x) (ht'' : G.t.app a.as r'' = z)
    (hc : r'' = G.c r r' (ht.trans hs'.symm)) :
    arrowApp c.iso.hom r'' hs'' ht'' =
      arrowApp c.iso.hom r hs ht ≫ arrowApp c.iso.hom r' hs' ht' := by
  subst hc hs ht ht'
  have := c.cellApp_c r r' hs'.symm
  rw [arrowApp] at this
  simp [arrowApp, this]

instance isIso_cellApp (r : G.R.obj a.as) : IsIso (cellApp c.iso.hom r) :=
  have : IsIso (c.iso.hom.as.app a) := by
    rw [← StrongTrans.isoApp_hom]
    infer_instance
  ((Cat.Hom.toNatIso (asIso (c.iso.hom.as.app a))).app _).isIso_hom

instance isIso_arrowApp (r : G.R.obj a.as) {x y : G.X.obj a.as} (hs : G.s.app a.as r = x)
    (ht : G.t.app a.as r = y) : IsIso (arrowApp c.iso.hom r hs ht) := by
  rw [arrowApp]
  infer_instance

/-- Identity arrows are mapped to the identifications of `c.hom` at equal sections. -/
lemma arrowApp_eq_objAppMap {r : G.R.obj a.as} {x y : G.X.obj a.as} (hs : G.s.app a.as r = x)
    (ht : G.t.app a.as r = y) (hr : r = G.e.app a.as x) :
    arrowApp c.iso.hom r hs ht = objAppMap c.hom (by rw [← ht, hr, G.t_e]) := by
  obtain rfl : x = y := by rw [← ht, hr, G.t_e]
  rw [objAppMap_rfl, ← cancel_epi (arrowApp c.iso.hom r hs ht), Category.comp_id]
  exact (c.arrowApp_c _ _ _ _ _ _ (by subst hr; exact (G.e_c' _ _ _).symm)).symm

/-- The morphisms attached to arrows are compatible with composition. -/
lemma map_comp {x y z : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) (ψ : y ⟶ z) :
    c.map (φ ≫ ψ) = c.map φ ≫ c.map ψ :=
  c.arrowApp_c _ _ _ _ _ _ (toPseudofunctor_comp_arr φ ψ)

/-- Identity arrows are mapped to the identifications of `c.hom` at equal sections. -/
lemma map_eq_objAppMap {x y : (toPseudofunctor.{w'} G).obj a} {φ : x ⟶ y}
    (hφ : φ.arr = G.e.app a.as x.as) : c.map φ = objAppMap c.hom (as_eq_of_arr_eq hφ) :=
  c.arrowApp_eq_objAppMap _ _ hφ

/-- The component over `a` of the strong transformation of a cocone. -/
@[expose] def functor (a : LocallyDiscrete Cᵒᵖ) : (toPseudofunctor.{w'} G).obj a ⥤ H.obj a where
  obj x := objApp c.hom x.as
  map φ := c.map φ
  map_id x := (c.map_eq_objAppMap (toPseudofunctor_id_arr x)).trans (objAppMap_rfl _ _)
  map_comp φ ψ := c.map_comp φ ψ

/-- The morphisms attached to arrows are compatible with restriction. -/
lemma map_map (f : a ⟶ b) {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    c.map (((toPseudofunctor.{w'} G).map f).toFunctor.map φ) ≫
        objAppMap c.hom (toPseudofunctor_map_obj_as f y) ≫ (objAppIso c.hom f y.as).hom =
      (objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom) ≫
        (H.map f).toFunctor.map (c.map φ) := by
  have hs : G.s.app b.as (G.R.map f.as φ.arr) = G.X.map f.as x.as := by
    rw [NatTrans.naturality_apply, φ.s_arr]
  have ht : G.t.app b.as (G.R.map f.as φ.arr) = G.X.map f.as y.as := by
    rw [NatTrans.naturality_apply, φ.t_arr]
  rw [map_def, map_def, Category.assoc, ← arrowApp_map c.iso.hom f φ.arr φ.s_arr φ.t_arr hs ht,
    arrowApp_comp_objAppMap_assoc, objAppMap_comp_arrowApp_assoc]
  exact congrArg (· ≫ _) (arrowApp_congr c.iso.hom (toPseudofunctor_map_map_arr f φ) _ _)

/-- The naturality isomorphisms of the strong transformation of a cocone. -/
@[expose] def functorNatIso (f : a ⟶ b) :
    ((toPseudofunctor.{w'} G).map f).toFunctor ⋙ c.functor b ≅
      c.functor a ⋙ (H.map f).toFunctor :=
  NatIso.ofComponents
    (fun x ↦ objAppMapIso c.hom (toPseudofunctor_map_obj_as f x) ≪≫ objAppIso c.hom f x.as)
    (fun {_ _} φ ↦ c.map_map f φ)

/-- The unit coherence of the strong transformation of a cocone. -/
lemma functorNatIso_id (x : (toPseudofunctor.{w'} G).obj a) :
    (objAppMap c.hom (toPseudofunctor_map_obj_as (𝟙 a) x) ≫ (objAppIso c.hom (𝟙 a) x.as).hom) ≫
      (H.mapId a).hom.toNatTrans.app (objApp c.hom x.as) =
    c.map (((toPseudofunctor.{w'} G).mapId a).hom.toNatTrans.app x) := by
  rw [c.map_eq_objAppMap (toPseudofunctor_mapId_hom_app_arr x), Category.assoc,
    objAppIso_id_hom_comp_mapId, objAppMap_trans]
  exact congrArg (fun k ↦ k x.as) (G.X.map_id a.as)

/-- The composition coherence of the strong transformation of a cocone. -/
lemma functorNatIso_comp {d : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ d)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (objAppMap c.hom (toPseudofunctor_map_obj_as (f ≫ g) x) ≫
        (objAppIso c.hom (f ≫ g) x.as).hom) ≫
          (H.mapComp f g).hom.toNatTrans.app (objApp c.hom x.as) =
      c.map (((toPseudofunctor.{w'} G).mapComp f g).hom.toNatTrans.app x) ≫
        (objAppMap c.hom (toPseudofunctor_map_obj_as g _) ≫ (objAppIso c.hom g _).hom) ≫
          (H.map g).toFunctor.map
            (objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom) := by
  have p : G.X.map (f ≫ g).as x.as = G.X.map g.as (G.X.map f.as x.as) :=
    congrArg (fun k ↦ k x.as) (G.X.map_comp f.as g.as)
  rw [c.map_eq_objAppMap (toPseudofunctor_mapComp_hom_app_arr f g x), Category.assoc,
    objAppIso_comp_hom_comp_mapComp _ _ _ _ p, (H.map g).toFunctor.map_comp, Category.assoc,
    ← objAppMap_comp_objAppIso_hom_assoc, objAppMap_trans_assoc, objAppMap_trans_assoc,
    objAppMap_trans_assoc]

/-- The strong transformation from the pseudofunctor of `G` given by a cocone `(h, β)`: it sends an
object `x` to `h x` and an arrow `r` to `β r`. -/
@[expose] def toStrongTrans : toPseudofunctor.{w'} G ⟶ H where
  app a := (c.functor a).toCatHom
  naturality f := Cat.Hom.isoMk (c.functorNatIso f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete (toPseudofunctor.{w'} G) H
    (fun _ ↦ (c.functor _).toCatHom) (fun f ↦ Cat.Hom.isoMk (c.functorNatIso f)) η
  naturality_id _ :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun x ↦ c.functorNatIso_id x
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      fun x ↦ c.functorNatIso_comp f g x

/-- The components of `toStrongTrans` on objects. -/
@[simp]
lemma toStrongTrans_app_toFunctor_obj (x : (toPseudofunctor.{w'} G).obj a) :
    (c.toStrongTrans.app a).toFunctor.obj x = objApp c.hom x.as :=
  (rfl)

/-- The components of `toStrongTrans` on morphisms. -/
@[simp]
lemma toStrongTrans_app_toFunctor_map {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    (c.toStrongTrans.app a).toFunctor.map φ = c.map φ :=
  (rfl)

/-- The naturality isomorphisms of `toStrongTrans`. -/
lemma toStrongTrans_naturality_hom_app (f : a ⟶ b) (x : (toPseudofunctor.{w'} G).obj a) :
    (c.toStrongTrans.naturality f).hom.toNatTrans.app x =
      objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom :=
  (rfl)

end Cocone

end Cocone

section ArrowIso

variable {a b : LocallyDiscrete Cᵒᵖ}

/-- The naturality isomorphisms of `ofObjects` are identity arrows. -/
lemma ofObjects_naturality_hom_app_arr (f : a ⟶ b) (x : (ofPresheaf.{w'} G.X).obj a) :
    (((ofObjects G).naturality f).hom.toNatTrans.app x).arr =
      G.e.app b.as (G.X.map f.as (ofPresheaf.objEquiv a.as x)) :=
  strongTransMk_naturality_hom_toNatTrans_app_arr _ _ _ _ _ f x

/-- The naturality isomorphisms of `ofPresheafMap q ≫ ofObjects G` are identity arrows. -/
lemma ofPresheafMap_comp_ofObjects_naturality_hom_app_arr (q : G.R ⟶ G.X) (f : a ⟶ b)
    (r : (ofPresheaf.{w'} G.R).obj a) :
    (((ofPresheafMap.{w'} q ≫ ofObjects G).naturality f).hom.toNatTrans.app r).arr =
      G.e.app b.as (q.app b.as (G.R.map f.as (ofPresheaf.objEquiv a.as r))) := by
  rw [StrongTrans.comp_naturality_hom_app]
  refine (toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).trans ?_
  refine (ofObjects_naturality_hom_app_arr f _).trans ?_
  exact congrArg (G.e.app b.as) (NatTrans.naturality_apply q f.as _).symm

/-- An arrow `r`, as an isomorphism in the groupoid of sections. -/
@[expose] def arrowObjIso (r : G.R.obj a.as) :
    (⟨G.s.app a.as r⟩ : (toPseudofunctor.{w'} G).obj a) ≅ ⟨G.t.app a.as r⟩ where
  hom := ⟨r, rfl, rfl⟩
  inv := inv ⟨r, rfl, rfl⟩

variable (G) in
/-- The component over `a` of the tautological arrow `arrowIso`. -/
@[expose] def arrowNatIso (a : LocallyDiscrete Cᵒᵖ) :
    ((ofPresheafMap.{w'} G.s ≫ ofObjects G).app a).toFunctor ≅
      ((ofPresheafMap.{w'} G.t ≫ ofObjects G).app a).toFunctor :=
  NatIso.ofComponents (fun r ↦ arrowObjIso (ofPresheaf.objEquiv a.as r)) (fun {_ _} φ ↦
    Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_left (arrowObjIso _).hom (ofObjectsFunctor_map_arr
        (((ofPresheafMap.{w'} G.s).app a).toFunctor.map φ))).trans <|
        (ofPresheaf.eq_of_hom (X := a.as) φ).symm.trans
          (toPseudofunctor_comp_arr_of_right (arrowObjIso _).hom (ofObjectsFunctor_map_arr
            (((ofPresheafMap.{w'} G.t).app a).toFunctor.map φ))).symm)

variable (G) in
/-- The tautological arrow: the invertible modification from `ofObjects ∘ s` to `ofObjects ∘ t`
whose component at a section `r` of `R` is the arrow `r` itself. -/
@[expose] def arrowIso :
    ofPresheafMap.{w'} G.s ≫ ofObjects G ≅ ofPresheafMap.{w'} G.t ≫ ofObjects G :=
  StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (arrowNatIso G a))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun r ↦ Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_right _
        (ofPresheafMap_comp_ofObjects_naturality_hom_app_arr G.t f r)).trans <| Eq.symm <|
      (toPseudofunctor_comp_arr_of_left _
        (ofPresheafMap_comp_ofObjects_naturality_hom_app_arr G.s f r)).trans <|
          toPseudofunctor_map_map_arr f (arrowObjIso (ofPresheaf.objEquiv _ r)).hom)

end ArrowIso

namespace Cocone

variable {a b : LocallyDiscrete Cᵒᵖ} (ψ : toPseudofunctor.{w'} G ⟶ H)

/-- The identification of the two composites `R ⟶ X ⟶ H` induced by `arrowIso`. -/
@[expose] def whiskerArrowIso :
    ofPresheafMap.{w'} G.s ≫ ofObjects G ≫ ψ ≅ ofPresheafMap.{w'} G.t ≫ ofObjects G ≫ ψ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (arrowIso G) ψ ≪≫ α_ _ _ _

/-- The components of `whiskerArrowIso ψ` are the images under `ψ` of the arrows. -/
lemma cellApp_whiskerArrowIso_hom (r : G.R.obj a.as) :
    cellApp (whiskerArrowIso ψ).hom r = (ψ.app a).toFunctor.map (arrowObjIso r).hom := by
  have h : (whiskerArrowIso ψ).hom.as.app a = (arrowIso G).hom.as.app a ▷ ψ.app a := by
    simp only [whiskerArrowIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      StrongTrans.homCategory_comp_as_app, StrongTrans.associator_hom_as_app,
      StrongTrans.associator_inv_as_app, StrongTrans.whiskerRight_as_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun t ↦ t.toNatTrans.app ((ofPresheaf.objEquiv a.as).symm r)) h

/-- The morphism attached to an arrow by `whiskerArrowIso ψ` is its image under `ψ`. -/
lemma arrowApp_whiskerArrowIso_hom {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    arrowApp (whiskerArrowIso ψ).hom φ.arr φ.s_arr φ.t_arr = (ψ.app a).toFunctor.map φ := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨r, hs, ht⟩ := φ
  dsimp only at hs ht
  subst hs ht
  exact (arrowApp_rfl _ _).trans (cellApp_whiskerArrowIso_hom ψ r)

/-- The cocone given by a strong transformation from the pseudofunctor of `G`: its restriction to
the objects and its values on arrows. -/
@[expose] def ofStrongTrans : Cocone G H where
  hom := ofObjects G ≫ ψ
  iso := whiskerArrowIso ψ
  cellApp_c {a} r r' h := by
    let φ' : (⟨G.t.app a.as r⟩ : (toPseudofunctor.{w'} G).obj a) ⟶ ⟨G.t.app a.as r'⟩ :=
      ⟨r', h.symm, rfl⟩
    refine (arrowApp_whiskerArrowIso_hom ψ ((arrowObjIso r).hom ≫ φ')).trans ?_
    refine ((ψ.app a).toFunctor.map_comp _ _).trans ?_
    refine congrArg₂ (· ≫ ·) (cellApp_whiskerArrowIso_hom ψ r).symm
      ((arrowApp_whiskerArrowIso_hom ψ φ').symm.trans ?_)
    simp [arrowApp, φ']

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
