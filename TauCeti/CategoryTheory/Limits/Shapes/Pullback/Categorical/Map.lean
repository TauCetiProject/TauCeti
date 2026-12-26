/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive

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
square over `F ⊡ G`. For additive functors `L` and `R` it is additive. The special case in which
only `C` and `G` change is `CategoryTheory.Limits.CategoricalPullback.mapRight`.

## Main definitions

* `CategoryTheory.Limits.CategoricalPullback.map`: the functor `F ⊡ G ⥤ F' ⊡ G'`.
* `CategoryTheory.Limits.CategoricalPullback.patchingFunctorCompMapIso`: the functors to
  categorical pullbacks given by two squares are compatible with a morphism of squares.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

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

/-- The comparison of the image of `(a, c, α)` is `F' L a ≅ M F a ≅ M G c ≅ G' R c`. -/
@[simp] theorem map_obj_iso (x : F ⊡ G) :
    ((map ψ).obj x).iso =
      (ψ.squareLeft.iso.app x.fst).symm ≪≫ ψ.base.mapIso x.iso ≪≫ ψ.squareRight.iso.app x.snd := by
  ext
  -- The projections `π₁` and `π₂` of `x` are its components.
  simp only [map, CatCommSqOver.transform, CatCommSqOver.toFunctorToCategoricalPullback]
  simp
  rfl

@[simp] theorem map_map_fst {x y : F ⊡ G} (f : x ⟶ y) :
    ((map ψ).map f).fst = ψ.left.map f.fst := (rfl)

@[simp] theorem map_map_snd {x y : F ⊡ G} (f : x ⟶ y) :
    ((map ψ).map f).snd = ψ.right.map f.snd := (rfl)

/-- The functor induced by a transformation of cospans of additive functors is additive when its
two outer functors are. -/
instance additive_map [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive A']
    [Preadditive B'] [Preadditive C'] [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    [ψ.left.Additive] [ψ.right.Additive] : (map ψ).Additive :=
  have : (map ψ ⋙ π₁ F' G').Additive := inferInstanceAs (π₁ F G ⋙ ψ.left).Additive
  have : (map ψ ⋙ π₂ F' G').Additive := inferInstanceAs (π₂ F G ⋙ ψ.right).Additive
  Functor.additive_of_comp_π₁_of_comp_π₂ _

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
  NatIso.ofComponents
    (fun X ↦ mkIso (l.app X) (r.app X) <| (h X).trans <|
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      -- The components of `(patchingFunctor e).obj X` reduce to `P.obj X`, `Q.obj X`, `e.app X`.
      (congrArg (·.hom ≫ G'.map (r.hom.app X)) (map_obj_iso ψ ((patchingFunctor e).obj X))).symm)
    fun f ↦ hom_ext (l.hom.naturality f) (r.hom.naturality f)

variable {e e' ψ K l r}

@[simp] theorem patchingFunctorCompMapIso_hom_app_fst (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).hom.app X).fst = l.hom.app X := (rfl)

@[simp] theorem patchingFunctorCompMapIso_hom_app_snd (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).hom.app X).snd = r.hom.app X := (rfl)

@[simp] theorem patchingFunctorCompMapIso_inv_app_fst (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).inv.app X).fst = l.inv.app X := (rfl)

@[simp] theorem patchingFunctorCompMapIso_inv_app_snd (h) (X : D) :
    ((patchingFunctorCompMapIso e e' ψ K l r h).inv.app X).snd = r.inv.app X := (rfl)

end PatchingFunctor

end CategoryTheory.Limits.CategoricalPullback
