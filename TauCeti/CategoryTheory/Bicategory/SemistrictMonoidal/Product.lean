/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor

/-!
# Cartesian products of Gray monoids

The cartesian product of two semistrict monoidal bicategories has coordinatewise tensor
operations and tensorators. The underlying bicategory and its strictness are Mathlib's product.
Both projections strictly preserve the semistrict structure. Pairing two strict semistrict
monoidal maps gives the unique map with those projections, with independent factor universes.

This is the cartesian product of Gray monoids, each with its own Gray multiplication.

## References

* J. Baez and M. Neuchl, *Higher-Dimensional Algebra I*, §2.1, Definition 2 and Lemmas 3–4.
* E. Riehl, *Category Theory in Context*, §3.1, Definition 3.1.9 and Example 3.1.10.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ p q

namespace TauCeti

open CategoryTheory Bicategory SemistrictMonoidal

private theorem prod_mk_heq {A A' : Type p} {C C' : Type q}
    {a : A} {a' : A'} {c : C} {c' : C'} (ha : HEq a a') (hc : HEq c c') :
    HEq (a, c) (a', c') := by
  cases ha
  cases hc
  rfl

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [SemistrictMonoidal B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C] [SemistrictMonoidal C]

namespace SemistrictMonoidal

/-- The cartesian product of Gray monoids, with coordinatewise tensorators. -/
instance instProd : SemistrictMonoidal (B × C) where
  toStrict := inferInstance
  tensorObj a b := (a.1 ⊠ b.1, a.2 ⊠ b.2)
  tensorUnit := (tensorUnit, tensorUnit)
  tensorLeftMap a _ _ g := (tensorLeftMap a.1 g.1, tensorLeftMap a.2 g.2)
  tensorRightMap f a := (tensorRightMap f.1 a.1, tensorRightMap f.2 a.2)
  tensorLeftMap₂ a _ _ _ _ η := (tensorLeftMap₂ a.1 η.1, tensorLeftMap₂ a.2 η.2)
  tensorRightMap₂ η a := (tensorRightMap₂ η.1 a.1, tensorRightMap₂ η.2 a.2)
  tensorator f g := Iso.prod (tensorator f.1 g.1) (tensorator f.2 g.2)
  tensorLeftMap₂_id := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorLeftMap₂_id]
  tensorLeftMap₂_comp := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorLeftMap₂_comp]
  tensorLeftMap_id := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorLeftMap_id]
  tensorLeftMap_comp := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorLeftMap_comp]
  tensorLeftMap₂_whiskerLeft := by
    intros; apply Prod.ext <;> dsimp <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorLeftMap₂_whiskerLeft]
  tensorLeftMap₂_whiskerRight := by
    intros; apply Prod.ext <;> dsimp <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorLeftMap₂_whiskerRight]
  tensorRightMap₂_id := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorRightMap₂_id]
  tensorRightMap₂_comp := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorRightMap₂_comp]
  tensorRightMap_id := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorRightMap_id]
  tensorRightMap_comp := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorRightMap_comp]
  tensorRightMap₂_whiskerLeft := by
    intros; apply Prod.ext <;> dsimp <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorRightMap₂_whiskerLeft]
  tensorRightMap₂_whiskerRight := by
    intros; apply Prod.ext <;> dsimp <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorRightMap₂_whiskerRight]
  tensorObj_assoc := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorObj_assoc]
  tensorUnit_tensorObj := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorUnit_tensorObj]
  tensorObj_tensorUnit := by intros; apply Prod.ext <;> dsimp <;> simp only [tensorObj_tensorUnit]
  tensorLeftMap_tensorUnit := by
    intros; exact prod_mk_heq (tensorLeftMap_tensorUnit _) (tensorLeftMap_tensorUnit _)
  tensorLeftMap₂_tensorUnit := by
    intros; exact prod_mk_heq (tensorLeftMap₂_tensorUnit _) (tensorLeftMap₂_tensorUnit _)
  tensorRightMap_tensorUnit := by
    intros; exact prod_mk_heq (tensorRightMap_tensorUnit _) (tensorRightMap_tensorUnit _)
  tensorRightMap₂_tensorUnit := by
    intros; exact prod_mk_heq (tensorRightMap₂_tensorUnit _) (tensorRightMap₂_tensorUnit _)
  tensorLeftMap_tensorObj := by
    intros; exact prod_mk_heq (tensorLeftMap_tensorObj _ _ _) (tensorLeftMap_tensorObj _ _ _)
  tensorLeftMap₂_tensorObj := by
    intros; exact prod_mk_heq (tensorLeftMap₂_tensorObj _ _ _) (tensorLeftMap₂_tensorObj _ _ _)
  tensorLeftMap_tensorRightMap := by
    intros; exact prod_mk_heq (tensorLeftMap_tensorRightMap _ _ _)
      (tensorLeftMap_tensorRightMap _ _ _)
  tensorLeftMap₂_tensorRightMap₂ := by
    intros; exact prod_mk_heq (tensorLeftMap₂_tensorRightMap₂ _ _ _)
      (tensorLeftMap₂_tensorRightMap₂ _ _ _)
  tensorRightMap_tensorObj := by
    intros; exact prod_mk_heq (tensorRightMap_tensorObj _ _ _) (tensorRightMap_tensorObj _ _ _)
  tensorRightMap₂_tensorObj := by
    intros; exact prod_mk_heq (tensorRightMap₂_tensorObj _ _ _) (tensorRightMap₂_tensorObj _ _ _)
  tensorator_hom_naturality_left := by
    intros; apply Prod.ext <;>
      dsimp [Iso.prod, Bicategory.prod, Bicategory.uniformProd] <;>
      simp only [tensorator_hom_naturality_left]
  tensorator_hom_naturality_right := by
    intros; apply Prod.ext <;>
      dsimp [Iso.prod, Bicategory.prod, Bicategory.uniformProd] <;>
      simp only [tensorator_hom_naturality_right]
  tensorator_hom_comp_left := by
    intros; apply Prod.ext <;> dsimp [Iso.prod, Bicategory.prod, Bicategory.uniformProd] <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorator_hom_comp_left] <;> rfl
  tensorator_hom_comp_right := by
    intros; apply Prod.ext <;> dsimp [Iso.prod, Bicategory.prod, Bicategory.uniformProd] <;>
      simp only [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd,
        tensorator_hom_comp_right] <;> rfl
  tensorator_hom_tensorLeftMap := by
    intros; exact prod_mk_heq (tensorator_hom_tensorLeftMap _ _ _)
      (tensorator_hom_tensorLeftMap _ _ _)
  tensorator_hom_tensorRightMap_left := by
    intros; exact prod_mk_heq (tensorator_hom_tensorRightMap_left _ _ _)
      (tensorator_hom_tensorRightMap_left _ _ _)
  tensorator_hom_tensorRightMap_right := by
    intros; exact prod_mk_heq (tensorator_hom_tensorRightMap_right _ _ _)
      (tensorator_hom_tensorRightMap_right _ _ _)

variable {B C}

/-- The product tensorator pairs the forward tensorators in the two factors. -/
@[simp]
theorem tensorator_prod {a b c d : B × C} (f : a ⟶ b) (g : c ⟶ d) :
    tensorator f g = Iso.prod (tensorator f.1 g.1) (tensorator f.2 g.2) :=
  rfl

end SemistrictMonoidal

namespace SemistrictMonoidalFunctor

/-- The strict semistrict monoidal projection to the first factor. -/
def fst : SemistrictMonoidalFunctor (B × C) B where
  toStrictPseudofunctor := Bicategory.Prod.fst B C
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

/-- The strict semistrict monoidal projection to the second factor. -/
def snd : SemistrictMonoidalFunctor (B × C) C where
  toStrictPseudofunctor := Bicategory.Prod.snd B C
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

variable {B C} {D : Type u₃} [Bicategory.{w₃, v₃} D] [SemistrictMonoidal D]

/-- Pair two strict semistrict monoidal maps with common domain. -/
def pair (F : SemistrictMonoidalFunctor D B) (G : SemistrictMonoidalFunctor D C) :
    SemistrictMonoidalFunctor D (B × C) where
  toStrictPseudofunctor := .mk''
    { obj a := (F.obj a, G.obj a)
      map f := (F.map f, G.map f)
      map₂ η := (F.map₂ η, G.map₂ η)
      map₂_id f := Prod.ext (F.map₂_id f) (G.map₂_id f)
      map₂_comp η θ := Prod.ext (F.map₂_comp η θ) (G.map₂_comp η θ)
      map_id a := Prod.ext (F.map_id a) (G.map_id a)
      map_comp f g := Prod.ext (F.map_comp f g) (G.map_comp f g)
      map₂_whisker_left := by
        intro a b c f g g' η
        apply Prod.ext <;> dsimp
        · simpa only [CategoryTheory.eqToHom_fst, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
            using F.map₂_whisker_left f η
        · simpa only [CategoryTheory.eqToHom_snd, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
            using G.map₂_whisker_left f η
      map₂_whisker_right := by
        intro a b c f f' η g
        apply Prod.ext <;> dsimp
        · simpa only [CategoryTheory.eqToHom_fst, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
            using F.map₂_whisker_right η g
        · simpa only [CategoryTheory.eqToHom_snd, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
            using G.map₂_whisker_right η g }
  obj_tensorObj a b := Prod.ext (F.obj_tensorObj a b) (G.obj_tensorObj a b)
  obj_tensorUnit := Prod.ext F.obj_tensorUnit G.obj_tensorUnit
  map_tensorLeftMap a _ _ g :=
    prod_mk_heq (F.map_tensorLeftMap a g) (G.map_tensorLeftMap a g)
  map_tensorRightMap f a :=
    prod_mk_heq (F.map_tensorRightMap f a) (G.map_tensorRightMap f a)
  map₂_tensorLeftMap₂ a _ _ _ _ η :=
    prod_mk_heq (F.map₂_tensorLeftMap₂ a η) (G.map₂_tensorLeftMap₂ a η)
  map₂_tensorRightMap₂ η a :=
    prod_mk_heq (F.map₂_tensorRightMap₂ η a) (G.map₂_tensorRightMap₂ η a)
  map₂_tensorator_hom f g :=
    prod_mk_heq (F.map₂_tensorator_hom f g) (G.map₂_tensorator_hom f g)

/-- Pairing followed by the first projection recovers the first map. -/
@[simp]
theorem pair_fst (F : SemistrictMonoidalFunctor D B) (G : SemistrictMonoidalFunctor D C) :
    (pair F G).comp (fst B C) = F :=
  by
    apply ext
    simp only [comp_toStrictPseudofunctor]
    exact StrictPseudofunctor.ext rfl

/-- Pairing followed by the second projection recovers the second map. -/
@[simp]
theorem pair_snd (F : SemistrictMonoidalFunctor D B) (G : SemistrictMonoidalFunctor D C) :
    (pair F G).comp (snd B C) = G :=
  by
    apply ext
    simp only [comp_toStrictPseudofunctor]
    exact StrictPseudofunctor.ext rfl

/-- The two projections uniquely determine a strict semistrict monoidal map into the product. -/
theorem pair_unique (H : SemistrictMonoidalFunctor D (B × C))
    (F : SemistrictMonoidalFunctor D B) (G : SemistrictMonoidalFunctor D C)
    (hfst : H.comp (fst B C) = F) (hsnd : H.comp (snd B C) = G) : pair F G = H := by
  subst F
  subst G
  apply ext
  exact StrictPseudofunctor.hext
    (fun a => Prod.ext
      (show (H.comp (fst B C)).obj a = (H.obj a).1 from by
        rw [comp_toStrictPseudofunctor]; rfl)
      (show (H.comp (snd B C)).obj a = (H.obj a).2 from by
        rw [comp_toStrictPseudofunctor]; rfl))
    (fun f => (prod_mk_heq
      (by rw [comp_toStrictPseudofunctor]; rfl :
        HEq ((H.comp (fst B C)).map f) (H.map f).1)
      (by rw [comp_toStrictPseudofunctor]; rfl :
        HEq ((H.comp (snd B C)).map f) (H.map f).2)).trans HEq.rfl)
    (fun η => (prod_mk_heq
      (by rw [comp_toStrictPseudofunctor]; rfl :
        HEq ((H.comp (fst B C)).map₂ η) (H.map₂ η).1)
      (by rw [comp_toStrictPseudofunctor]; rfl :
        HEq ((H.comp (snd B C)).map₂ η) (H.map₂ η).2)).trans HEq.rfl)

/-- Strict semistrict monoidal maps into the product are pairs of maps into its factors. -/
def prodEquiv : SemistrictMonoidalFunctor D (B × C) ≃
    SemistrictMonoidalFunctor D B × SemistrictMonoidalFunctor D C where
  toFun H := (H.comp (fst B C), H.comp (snd B C))
  invFun FG := pair FG.1 FG.2
  left_inv H := pair_unique H _ _ rfl rfl
  right_inv FG := Prod.ext (pair_fst FG.1 FG.2) (pair_snd FG.1 FG.2)

end SemistrictMonoidalFunctor

end TauCeti
