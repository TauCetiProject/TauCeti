/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.MapBase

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
* `CategoryTheory.Limits.CategoricalPullback.essSurj_map`: it is essentially surjective when `L` and
  `R` are and `M` is full and reflects isomorphisms.
* `CategoryTheory.Limits.CategoricalPullback.faithful_map`,
  `CategoryTheory.Limits.CategoricalPullback.full_map`: it is faithful when `L` and `R` are, and
  full when `L` and `R` are and `M` is faithful.
* `CategoryTheory.Limits.CategoricalPullback.isEquivalence_map`: it is an equivalence when `L` and
  `R` are and `M` is fully faithful.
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

/-- The functor induced by a transformation of cospans is essentially surjective when its two outer
functors are and its middle functor is full and reflects isomorphisms, for instance when its middle
functor is fully faithful. -/
instance essSurj_map [ψ.left.EssSurj] [ψ.right.EssSurj] [ψ.base.Full]
    [ψ.base.ReflectsIsomorphisms] : (map ψ).EssSurj where
  mem_essImage x := by
    let a := ψ.left.objObjPreimageIso x.fst
    let c := ψ.right.objObjPreimageIso x.snd
    let e : ψ.base.obj (F.obj (ψ.left.objPreimage x.fst)) ≅
        ψ.base.obj (G.obj (ψ.right.objPreimage x.snd)) :=
      ψ.squareLeft.iso.app _ ≪≫ F'.mapIso a ≪≫ x.iso ≪≫ (G'.mapIso c).symm ≪≫
        (ψ.squareRight.iso.app _).symm
    obtain ⟨i, hi⟩ := essImage_mapBase_iff.1 <|
      Functor.EssSurj.mem_essImage (F := mapBase F G ψ.base) ⟨_, _, e⟩
    have hi' : ψ.base.map i.hom = e.hom := congrArg Iso.hom hi
    refine ⟨⟨_, _, i⟩, ⟨mkIso a c ?_⟩⟩
    rw [map_obj_iso_hom]
    have h : F'.map a.hom ≫ x.iso.hom =
        (F'.map a.hom ≫ x.iso.hom ≫ G'.map c.inv) ≫ G'.map c.hom := by
      simp [← Functor.map_comp]
    simp only [hi', e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    -- The identity left over from the square lies over an object that is `G' (R c)` only by
    -- definition, so `simp` cannot remove it.
    exact h.trans <| congrArg (· ≫ G'.map c.hom) <|
      congrArg (F'.map a.hom ≫ x.iso.hom ≫ ·) (Category.comp_id _).symm

/-- The functor induced by a transformation of cospans is faithful when its two outer functors
are. -/
instance faithful_map [ψ.left.Faithful] [ψ.right.Faithful] : (map ψ).Faithful where
  map_injective h :=
    hom_ext (ψ.left.map_injective (congrArg Hom.fst h)) (ψ.right.map_injective (congrArg Hom.snd h))

/-- The functor induced by a transformation of cospans is full when its two outer functors are and
its middle functor is faithful. -/
instance full_map [ψ.left.Full] [ψ.right.Full] [ψ.base.Faithful] : (map ψ).Full where
  map_surjective {x y} f := by
    obtain ⟨a, ha⟩ : ∃ a : x.fst ⟶ y.fst, ψ.left.map a = f.fst := ψ.left.map_surjective f.fst
    obtain ⟨c, hc⟩ : ∃ c : x.snd ⟶ y.snd, ψ.right.map c = f.snd := ψ.right.map_surjective f.snd
    refine ⟨⟨a, c, ψ.base.map_injective ?_⟩, hom_ext ha hc⟩
    -- The square of `f`, with the comparisons of the images written out by `map_obj_iso_hom`.
    have hw : F'.map (ψ.left.map a) ≫ ψ.squareLeft.iso.inv.app y.fst ≫ ψ.base.map y.iso.hom ≫
          ψ.squareRight.iso.hom.app y.snd =
        (ψ.squareLeft.iso.inv.app x.fst ≫ ψ.base.map x.iso.hom ≫
          ψ.squareRight.iso.hom.app x.snd) ≫ G'.map (ψ.right.map c) := by
      rw [← map_obj_iso_hom, ← map_obj_iso_hom, ha, hc]
      exact f.w
    have hl := ψ.squareLeft.iso.inv.naturality a
    have hr := ψ.squareRight.iso.hom.naturality c
    rw [Functor.comp_map, Functor.comp_map] at hl hr
    rw [← cancel_epi (ψ.squareLeft.iso.inv.app x.fst),
      ← cancel_mono (ψ.squareRight.iso.hom.app y.snd)]
    rw [reassoc_of% hl, Category.assoc, Category.assoc, ← hr] at hw
    simpa only [Functor.map_comp, Category.assoc] using hw

/-- The functor induced by a transformation of cospans is an equivalence when its two outer functors
are and its middle functor is fully faithful. -/
instance isEquivalence_map [ψ.left.IsEquivalence] [ψ.right.IsEquivalence] [ψ.base.Full]
    [ψ.base.Faithful] : (map ψ).IsEquivalence where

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
  (CatCommSqOver.toFunctorToCategoricalPullback F G (F ⊡ G)).mapIso
    ((CatCommSqOver.transformObjId (F ⊡ G) F G).app ⟨π₁ F G, π₂ F G, CatCommSq.iso _ _ _ _⟩)

@[simp] theorem mapIdIso_hom_app_fst (x : F ⊡ G) :
    ((mapIdIso F G).hom.app x).fst = 𝟙 x.fst := (rfl)

@[simp] theorem mapIdIso_hom_app_snd (x : F ⊡ G) :
    ((mapIdIso F G).hom.app x).snd = 𝟙 x.snd := (rfl)

@[simp] theorem mapIdIso_inv_app_fst (x : F ⊡ G) :
    ((mapIdIso F G).inv.app x).fst = 𝟙 x.fst := (rfl)

@[simp] theorem mapIdIso_inv_app_snd (x : F ⊡ G) :
    ((mapIdIso F G).inv.app x).snd = 𝟙 x.snd := (rfl)

section MapCompIso

variable {A'' : Type u₇} {B'' : Type u₈} {C'' : Type u₉} [Category.{v₇} A''] [Category.{v₈} B'']
  [Category.{v₉} C''] {F'' : A'' ⥤ B''} {G'' : C'' ⥤ B''} (ψ' : CatCospanTransform F' G' F'' G'')

/-- A composite of transformations of cospans induces the composite of the induced functors, up to
the natural isomorphism whose components are identities. -/
def mapCompIso : map (ψ.comp ψ') ≅ map ψ ⋙ map ψ' :=
  (CatCommSqOver.toFunctorToCategoricalPullback F'' G'' (F ⊡ G)).mapIso
    ((CatCommSqOver.transformObjComp (F ⊡ G) ψ ψ').app ⟨π₁ F G, π₂ F G, CatCommSq.iso _ _ _ _⟩)

@[simp] theorem mapCompIso_hom_app_fst (x : F ⊡ G) :
    ((mapCompIso ψ ψ').hom.app x).fst = 𝟙 (ψ'.left.obj (ψ.left.obj x.fst)) := (rfl)

@[simp] theorem mapCompIso_hom_app_snd (x : F ⊡ G) :
    ((mapCompIso ψ ψ').hom.app x).snd = 𝟙 (ψ'.right.obj (ψ.right.obj x.snd)) := (rfl)

@[simp] theorem mapCompIso_inv_app_fst (x : F ⊡ G) :
    ((mapCompIso ψ ψ').inv.app x).fst = 𝟙 (ψ'.left.obj (ψ.left.obj x.fst)) := (rfl)

@[simp] theorem mapCompIso_inv_app_snd (x : F ⊡ G) :
    ((mapCompIso ψ ψ').inv.app x).snd = 𝟙 (ψ'.right.obj (ψ.right.obj x.snd)) := (rfl)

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
