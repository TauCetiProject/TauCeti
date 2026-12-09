/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Product
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-! # Products of strong transformations and modifications

Both naturality and the identity and composition coherence equations are proved
componentwise. The resulting hom functor acts on genuine modifications.

The product preserves whiskering, associators and unitors of the canonical
bicategories of pseudofunctors. These equations are used by the complete
product pseudofunctor in `FunctorBicategory.Product`.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University
  Press (2021), for pseudofunctors, strong transformations and modifications.
* Mathlib's canonical bicategory of pseudofunctors with strong transformations,
  developed by Calle Sönne, supplies the pointwise associators and unitors.
-/

public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory
open scoped StrongTrans

variable {A B C D : Type*} [Bicategory A] [Bicategory B]
  [Bicategory C] [Bicategory D]
  {F G : A ⥤ᵖ C} {H K : B ⥤ᵖ D}

/-- The product of strong transformations between arbitrary weak pseudofunctors. -/
@[expose]
def prod (η : F ⟶ G) (θ : H ⟶ K) : F.prod H ⟶ G.prod K where
  app a := (η.app a.1, θ.app a.2)
  naturality f := Iso.prod (η.naturality f.1) (θ.naturality f.2)
  naturality_naturality m := Prod.ext
    (η.naturality_naturality m.1) (θ.naturality_naturality m.2)
  naturality_id a := Prod.ext (η.naturality_id a.1) (θ.naturality_id a.2)
  naturality_comp f g := Prod.ext
    (η.naturality_comp f.1 g.1) (θ.naturality_comp f.2 g.2)

/-- Product transformation components are pairs. -/
@[simp]
theorem prod_app (η : F ⟶ G) (θ : H ⟶ K) (a : A × B) :
    (prod η θ).app a = (η.app a.1, θ.app a.2) := rfl

/-- Product naturality is the product of the original isomorphisms. -/
@[simp]
theorem prod_naturality (η : F ⟶ G) (θ : H ⟶ K) {a b : A × B} (f : a ⟶ b) :
    (prod η θ).naturality f = Iso.prod (η.naturality f.1) (θ.naturality f.2) := rfl

/-- Product modifications satisfy their full naturality square componentwise. -/
@[expose]
def Modification.prod {η η' : F ⟶ G} {θ θ' : H ⟶ K}
    (m : Modification η η') (n : Modification θ θ') :
    Modification (prod η θ) (prod η' θ') where
  app a := (m.app a.1, n.app a.2)
  naturality f := Prod.ext (m.naturality f.1) (n.naturality f.2)

/-- The product action on canonical modification morphisms. -/
@[expose]
def prod₂ {η η' : F ⟶ G} {θ θ' : H ⟶ K} (m : η ⟶ η') (n : θ ⟶ θ') :
    prod η θ ⟶ prod η' θ' := ⟨Modification.prod m.as n.as⟩

/-- Product modification components are pairs. -/
@[simp]
theorem prod₂_as_app {η η' : F ⟶ G} {θ θ' : H ⟶ K}
    (m : η ⟶ η') (n : θ ⟶ θ') (a : A × B) :
    (prod₂ m n).as.app a = (m.as.app a.1, n.as.app a.2) := rfl

/-- The product action preserves identity modifications. -/
@[simp]
theorem prod₂_id (η : F ⟶ G) (θ : H ⟶ K) :
    prod₂ (𝟙 η) (𝟙 θ) = 𝟙 (prod η θ) := by
  apply homCategory.ext
  intro a
  rfl

/-- The product action preserves vertical composition of modifications. -/
@[simp]
theorem prod₂_comp {η η' η'' : F ⟶ G} {θ θ' θ'' : H ⟶ K}
    (m : η ⟶ η') (m' : η' ⟶ η'') (n : θ ⟶ θ') (n' : θ' ⟶ θ'') :
    prod₂ (m ≫ m') (n ≫ n') = prod₂ m n ≫ prod₂ m' n' := by
  apply homCategory.ext
  intro a
  rfl

attribute [-instance] CategoryTheory.uniformProd in
/-- Products form a functor on the actual strong-transformation hom categories. -/
@[expose]
def prodHomFunctor : ((F ⟶ G) × (H ⟶ K)) ⥤ (F.prod H ⟶ G.prod K) where
  obj p := prod p.1 p.2
  map m := prod₂ m.1 m.2
  map_id p := prod₂_id p.1 p.2
  map_comp m n := prod₂_comp m.1 n.1 m.2 n.2

/-- Products of identity transformations are the identity of the product pseudofunctor. -/
theorem prod_id (F : A ⥤ᵖ C) (H : B ⥤ᵖ D) :
    prod (𝟙 F) (𝟙 H) = 𝟙 (F.prod H) := rfl

/-- Products commute with vertical composition as whole strong transformations. -/
theorem prod_comp {F G I : A ⥤ᵖ C} {H K L : B ⥤ᵖ D}
    (η : F ⟶ G) (η' : G ⟶ I) (θ : H ⟶ K) (θ' : K ⟶ L) :
    prod (η ≫ η') (θ ≫ θ') = prod η θ ≫ prod η' θ' := rfl

/-- Products of modifications preserve left whiskering. -/
theorem prod₂_whiskerLeft {F G I : A ⥤ᵖ C} {H K L : B ⥤ᵖ D}
    (η : F ⟶ G) (θ : H ⟶ K) {η' η'' : G ⟶ I} {θ' θ'' : K ⟶ L}
    (m : η' ⟶ η'') (n : θ' ⟶ θ'') :
    prod₂ (η ◁ m) (θ ◁ n) = prod η θ ◁ prod₂ m n := by
  apply homCategory.ext
  intro a
  rfl

/-- Products of modifications preserve right whiskering. -/
theorem prod₂_whiskerRight {F G I : A ⥤ᵖ C} {H K L : B ⥤ᵖ D}
    {η η' : F ⟶ G} {θ θ' : H ⟶ K} (m : η ⟶ η') (n : θ ⟶ θ')
    (ι : G ⟶ I) (κ : K ⟶ L) :
    prod₂ (m ▷ ι) (n ▷ κ) = prod₂ m n ▷ prod ι κ := by
  apply homCategory.ext
  intro a
  rfl

/-- Products carry the actual associator modification to the product associator. -/
theorem prod₂_associator_hom {F G I J : A ⥤ᵖ C} {H K L M : B ⥤ᵖ D}
    (η : F ⟶ G) (η' : G ⟶ I) (η'' : I ⟶ J)
    (θ : H ⟶ K) (θ' : K ⟶ L) (θ'' : L ⟶ M) :
    prod₂ (α_ η η' η'').hom (α_ θ θ' θ'').hom =
      (α_ (prod η θ) (prod η' θ') (prod η'' θ'')).hom := by
  apply homCategory.ext
  intro a
  rfl

/-- Products preserve the left-unitor modification. -/
theorem prod₂_leftUnitor_hom {F G : A ⥤ᵖ C} {H K : B ⥤ᵖ D}
    (η : F ⟶ G) (θ : H ⟶ K) :
    prod₂ (λ_ η).hom (λ_ θ).hom = (λ_ (prod η θ)).hom := by
  apply homCategory.ext
  intro a
  rfl

/-- Products preserve the right-unitor modification. -/
theorem prod₂_rightUnitor_hom {F G : A ⥤ᵖ C} {H K : B ⥤ᵖ D}
    (η : F ⟶ G) (θ : H ⟶ K) :
    prod₂ (ρ_ η).hom (ρ_ θ).hom = (ρ_ (prod η θ)).hom := by
  apply homCategory.ext
  intro a
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
