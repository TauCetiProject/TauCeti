/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Functors of categorical pullbacks induced by a transformation of cospans

A transformation `ψ` of cospans of categories
```
    F   G
  A ⥤ B ⥢ C
L |   |M  | R
  v   v   v
  A'⥤ B'⥢ C'
    F'  G'
```
whose two squares commute up to specified natural isomorphisms (Mathlib's `CatCospanTransform`)
induces a functor of categorical pullbacks
`CategoryTheory.Limits.CategoricalPullback.map ψ : F ⊡ G ⥤ F' ⊡ G'`, sending `(a, c, α)` to
`(L a, R c, α')`, where `α'` is the composite `F' L a ≅ M F a ≅ M G c ≅ G' R c` of `M α` with the
isomorphisms of the two squares. It is Mathlib's `CatCommSqOver.transform` applied to the universal
square over `F ⊡ G`. Up to natural isomorphism, `map` respects isomorphisms, identities and
composites of transformations. The special case in which only `C` and `G` change is
`CategoryTheory.Limits.CategoricalPullback.mapRight`.

## Main definitions

* `CategoryTheory.Limits.CategoricalPullback.map`: the functor `F ⊡ G ⥤ F' ⊡ G'`.
* `CategoryTheory.Limits.CategoricalPullback.mapIsoOfIso`: isomorphic transformations induce
  isomorphic functors.
* `CategoryTheory.Limits.CategoricalPullback.mapIdIso`,
  `CategoryTheory.Limits.CategoricalPullback.mapCompIso`: the functors induced by the identity
  transformation and by a composite of transformations.
* `CategoryTheory.Limits.CategoricalPullback.patchingFunctorCompMapIso`: the functors to
  categorical pullbacks given by two squares are compatible with a morphism of squares.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {A' : Type u₄} {B' : Type u₅} {C' : Type u₆}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  [Category.{v₄} A'] [Category.{v₅} B'] [Category.{v₆} C']
  {F : A ⥤ B} {G : C ⥤ B} {F' : A' ⥤ B'} {G' : C' ⥤ B'}

/-- The functor of categorical pullbacks induced by a transformation of cospans of categories. It
sends `(a, c, α)` to `(L a, R c, α')`, where `L`, `M` and `R` are the functors of `ψ` and `α'` is
the composite `F' L a ≅ M F a ≅ M G c ≅ G' R c`, and a morphism `(f, g)` to `(L f, R g)`. -/
-- The projections must reduce in the types of the comparison and the morphism components.
@[expose]
def map (ψ : CatCospanTransform F G F' G') : F ⊡ G ⥤ F' ⊡ G' :=
  (CatCommSqOver.toFunctorToCategoricalPullback F' G' (F ⊡ G)).obj
    (((CatCommSqOver.transform (F ⊡ G)).obj ψ).obj ⟨π₁ F G, π₂ F G, CatCommSq.iso _ _ _ _⟩)

section Map

variable (ψ : CatCospanTransform F G F' G')

@[simp] theorem map_obj_fst (x : F ⊡ G) : ((map ψ).obj x).fst = ψ.left.obj x.fst := (rfl)

@[simp] theorem map_obj_snd (x : F ⊡ G) : ((map ψ).obj x).snd = ψ.right.obj x.snd := (rfl)

/-- The comparison of the image of `(a, c, α)` is, as a morphism, `F' L a ⟶ M F a ⟶ M G c ⟶ G' R c`.
Not `@[simp]`: `simp` first rewrites `((map ψ).obj x).iso` by
`CategoryTheory.Limits.CategoricalPullback.map_obj_iso`. -/
theorem map_obj_iso_hom (x : F ⊡ G) :
    ((map ψ).obj x).iso.hom =
      ψ.squareLeft.iso.inv.app x.fst ≫ ψ.base.map x.iso.hom ≫ ψ.squareRight.iso.hom.app x.snd :=
  -- `map ψ` is given by the transformed universal square, whose comparison at `x` is `x.iso`.
  CatCommSqOver.transform_obj_obj_iso_hom_app _ ψ ⟨π₁ F G, π₂ F G, CatCommSq.iso _ _ _ _⟩ x

/-- The comparison of the image of `(a, c, α)` is `F' L a ≅ M F a ≅ M G c ≅ G' R c`. -/
@[simp] theorem map_obj_iso (x : F ⊡ G) :
    ((map ψ).obj x).iso =
      (ψ.squareLeft.iso.app x.fst).symm ≪≫ ψ.base.mapIso x.iso ≪≫ ψ.squareRight.iso.app x.snd :=
  Iso.ext (map_obj_iso_hom ψ x)

/-- The image of `(a, c, α)` is `(L a, R c, α')`, with `α'` the composite
`F' L a ≅ M F a ≅ M G c ≅ G' R c`. Not `@[simp]`: the components are simplified separately. -/
theorem map_obj (x : F ⊡ G) :
    (map ψ).obj x = ⟨ψ.left.obj x.fst, ψ.right.obj x.snd,
      (ψ.squareLeft.iso.app x.fst).symm ≪≫ ψ.base.mapIso x.iso ≪≫ ψ.squareRight.iso.app x.snd⟩ :=
  congrArg (CategoricalPullback.mk _ _) (map_obj_iso ψ x)

@[simp] theorem map_map_fst {x y : F ⊡ G} (f : x ⟶ y) :
    ((map ψ).map f).fst = ψ.left.map f.fst := (rfl)

@[simp] theorem map_map_snd {x y : F ⊡ G} (f : x ⟶ y) :
    ((map ψ).map f).snd = ψ.right.map f.snd := (rfl)

/-- Isomorphic transformations of cospans induce isomorphic functors of categorical pullbacks. The
component at `(a, c, α)` is the pair of components at `a` and `c` of the outer isomorphisms. -/
def mapIsoOfIso {ψ ψ' : CatCospanTransform F G F' G'} (e : ψ ≅ ψ') : map ψ ≅ map ψ' :=
  (CatCommSqOver.toFunctorToCategoricalPullback F' G' (F ⊡ G)).mapIso
    (((CatCommSqOver.transform (F ⊡ G)).mapIso e).app _)

section MapIsoOfIso

variable {ψ} {ψ' : CatCospanTransform F G F' G'} (e : ψ ≅ ψ') (x : F ⊡ G)

@[simp] theorem mapIsoOfIso_hom_app_fst :
    ((mapIsoOfIso e).hom.app x).fst = e.hom.left.app x.fst := (rfl)

@[simp] theorem mapIsoOfIso_hom_app_snd :
    ((mapIsoOfIso e).hom.app x).snd = e.hom.right.app x.snd := (rfl)

@[simp] theorem mapIsoOfIso_inv_app_fst :
    ((mapIsoOfIso e).inv.app x).fst = e.inv.left.app x.fst := (rfl)

@[simp] theorem mapIsoOfIso_inv_app_snd :
    ((mapIsoOfIso e).inv.app x).snd = e.inv.right.app x.snd := (rfl)

end MapIsoOfIso

variable (F G) in
/-- The identity transformation of a cospan induces the identity functor of `F ⊡ G`, up to the
natural isomorphism whose components are identities. -/
def mapIdIso : map (CatCospanTransform.id F G) ≅ 𝟭 (F ⊡ G) :=
  mkNatIso (Iso.refl (π₁ F G)) (Iso.refl (π₂ F G)) <|
    mkNatIso_coherence (map (.id F G)) (𝟭 _) _ _ fun x ↦ by
      have key : ((map (.id F G)).obj x).iso.hom = x.iso.hom := by
        rw [map_obj_iso_hom]
        exact (congr($(CatCommSq.vId_iso_inv_app F x.fst) ≫ x.iso.hom ≫
          $(CatCommSq.vId_iso_hom_app G x.snd))).trans (by simp)
      -- The components of `Iso.refl (π₁ F G)` and `Iso.refl (π₂ F G)` are identities.
      change F.map (𝟙 x.fst) ≫ x.iso.hom = _ ≫ G.map (𝟙 x.snd)
      rw [key, F.map_id, G.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem mapIdIso_hom_app_fst (x : F ⊡ G) :
    ((mapIdIso F G).hom.app x).fst = 𝟙 x.fst :=
  mkNatIso_hom_app_fst _ _ _ x

@[simp] theorem mapIdIso_hom_app_snd (x : F ⊡ G) :
    ((mapIdIso F G).hom.app x).snd = 𝟙 x.snd :=
  mkNatIso_hom_app_snd _ _ _ x

@[simp] theorem mapIdIso_inv_app_fst (x : F ⊡ G) :
    ((mapIdIso F G).inv.app x).fst = 𝟙 x.fst :=
  mkNatIso_inv_app_fst _ _ _ x

@[simp] theorem mapIdIso_inv_app_snd (x : F ⊡ G) :
    ((mapIdIso F G).inv.app x).snd = 𝟙 x.snd :=
  mkNatIso_inv_app_snd _ _ _ x

section MapCompIso

variable {A'' : Type u₇} {B'' : Type u₈} {C'' : Type u₉} [Category.{v₇} A''] [Category.{v₈} B'']
  [Category.{v₉} C''] {F'' : A'' ⥤ B''} {G'' : C'' ⥤ B''} (ψ' : CatCospanTransform F' G' F'' G'')

/-- A composite of transformations of cospans induces the composite of the induced functors, up to
the natural isomorphism whose components are identities. -/
def mapCompIso : map (ψ.comp ψ') ≅ map ψ ⋙ map ψ' :=
  mkNatIso (Iso.refl (π₁ F G ⋙ ψ.left ⋙ ψ'.left)) (Iso.refl (π₂ F G ⋙ ψ.right ⋙ ψ'.right)) <|
    mkNatIso_coherence (map (ψ.comp ψ')) (map ψ ⋙ map ψ') _ _ fun x ↦ by
      let := ψ.squareLeft
      let := ψ'.squareLeft
      let := ψ.squareRight
      let := ψ'.squareRight
      -- The components of `(map ψ).obj x` are by definition `ψ.left.obj x.fst` and
      -- `ψ.right.obj x.snd`, at which the squares of `ψ.comp ψ'` evaluate those of `ψ'`.
      have h : ((map ψ').obj ((map ψ).obj x)).iso.hom =
          ψ'.squareLeft.iso.inv.app (ψ.left.obj x.fst) ≫
            ψ'.base.map (ψ.squareLeft.iso.inv.app x.fst ≫ ψ.base.map x.iso.hom ≫
              ψ.squareRight.iso.hom.app x.snd) ≫
            ψ'.squareRight.iso.hom.app (ψ.right.obj x.snd) :=
        (map_obj_iso_hom ψ' _).trans congr(_ ≫ ψ'.base.map $(map_obj_iso_hom ψ x) ≫ _)
      have key : ((map (ψ.comp ψ')).obj x).iso.hom = ((map ψ').obj ((map ψ).obj x)).iso.hom := by
        rw [map_obj_iso_hom, h]
        exact congr($(CatCommSq.vComp_iso_inv_app ψ.left ψ'.left F F' F'' ψ.base ψ'.base x.fst) ≫
          ψ'.base.map (ψ.base.map x.iso.hom) ≫ $(CatCommSq.vComp_iso_hom_app ψ.right ψ'.right
            G G' G'' ψ.base ψ'.base x.snd)).trans (by simp)
      -- The components of the two identity isomorphisms are identities.
      change F''.map (𝟙 _) ≫ ((map ψ').obj ((map ψ).obj x)).iso.hom = _ ≫ G''.map (𝟙 _)
      rw [key, F''.map_id, G''.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem mapCompIso_hom_app_fst (x : F ⊡ G) :
    ((mapCompIso ψ ψ').hom.app x).fst = 𝟙 (ψ'.left.obj (ψ.left.obj x.fst)) :=
  mkNatIso_hom_app_fst _ _ _ x

@[simp] theorem mapCompIso_hom_app_snd (x : F ⊡ G) :
    ((mapCompIso ψ ψ').hom.app x).snd = 𝟙 (ψ'.right.obj (ψ.right.obj x.snd)) :=
  mkNatIso_hom_app_snd _ _ _ x

@[simp] theorem mapCompIso_inv_app_fst (x : F ⊡ G) :
    ((mapCompIso ψ ψ').inv.app x).fst = 𝟙 (ψ'.left.obj (ψ.left.obj x.fst)) :=
  mkNatIso_inv_app_fst _ _ _ x

@[simp] theorem mapCompIso_inv_app_snd (x : F ⊡ G) :
    ((mapCompIso ψ ψ').inv.app x).snd = 𝟙 (ψ'.right.obj (ψ.right.obj x.snd)) :=
  mkNatIso_inv_app_snd _ _ _ x

end MapCompIso

end Map

section PatchingFunctor

variable {D : Type u₇} {D' : Type u₈} [Category.{v₇} D] [Category.{v₈} D'] {P : D ⥤ A} {Q : D ⥤ C}
  {P' : D' ⥤ A'} {Q' : D' ⥤ C'} (e : P ⋙ F ≅ Q ⋙ G) (e' : P' ⋙ F' ≅ Q' ⋙ G')
  (ψ : CatCospanTransform F G F' G') (K : D ⥤ D') (l : P ⋙ ψ.left ≅ K ⋙ P')
  (r : Q ⋙ ψ.right ≅ K ⋙ Q')

/-- **Patching functors are natural in the square.** Let `K` be a functor between the corners of two
squares `e` and `e'`, and `ψ` a transformation between their cospans. Isomorphisms `l` and `r`
filling the two remaining faces of the cube and compatible with `e`, `e'` and the squares of `ψ`
identify `patchingFunctor e ⋙ map ψ` with `K ⋙ patchingFunctor e'`. -/
def patchingFunctorCompMapIso
    (h : ∀ X, F'.map (l.hom.app X) ≫ e'.hom.app (K.obj X) =
      ψ.squareLeft.iso.inv.app (P.obj X) ≫ ψ.base.map (e.hom.app X) ≫
        ψ.squareRight.iso.hom.app (Q.obj X) ≫ G'.map (r.hom.app X)) :
    patchingFunctor e ⋙ map ψ ≅ K ⋙ patchingFunctor e' :=
  mkNatIso l r <|
    mkNatIso_coherence (patchingFunctor e ⋙ map ψ) (K ⋙ patchingFunctor e') l r fun X ↦ by
      -- The components of `patchingFunctor e` at `X` and of `patchingFunctor e'` at `K.obj X` are
      -- by definition those in `h X`.
      refine (h X).trans (Eq.trans ?_
        congr($(map_obj_iso_hom ψ ((patchingFunctor e).obj X)) ≫ G'.map (r.hom.app X)).symm)
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

variable {e e' ψ K l r}

@[simp] theorem patchingFunctorCompMapIso_hom_app_fst (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).hom.app X).fst = l.hom.app X :=
  mkNatIso_hom_app_fst _ _ _ X

@[simp] theorem patchingFunctorCompMapIso_hom_app_snd (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).hom.app X).snd = r.hom.app X :=
  mkNatIso_hom_app_snd _ _ _ X

@[simp] theorem patchingFunctorCompMapIso_inv_app_fst (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).inv.app X).fst = l.inv.app X :=
  mkNatIso_inv_app_fst _ _ _ X

@[simp] theorem patchingFunctorCompMapIso_inv_app_snd (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).inv.app X).snd = r.inv.app X :=
  mkNatIso_inv_app_snd _ _ _ X

end PatchingFunctor

end CategoryTheory.Limits.CategoricalPullback
