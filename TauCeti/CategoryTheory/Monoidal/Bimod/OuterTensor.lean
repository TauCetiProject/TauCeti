/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod

/-!
# Functoriality and associativity of the outer tensor product of bimodules

The outer tensor product `M ⊗ N` of a `P`-`Q`-bimodule and a `Q'`-`R`-bimodule
(`Bimod.outerTensor`) is not balanced over the inner monoids. It is functorial in both bimodules and
associative, by the whiskerings and the associator of the ambient monoidal category.

## Main declarations

* `Bimod.outerWhiskerRight`, `Bimod.outerWhiskerLeft`: the morphisms `f ⊗ N` and `M ⊗ g` of
  bimodules.
* `Bimod.outerWhisker_exchange`: the whiskerings on the two sides commute. So the outer tensor
  product is functorial in both bimodules.
* `Bimod.outerAssociator`: the isomorphism `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)` of bimodules, natural in the
  three bimodules.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q Q' R R' S : Mon C}

/-- The morphism `f ⊗ N` between outer tensor products, for a morphism `f` of bimodules. -/
def outerWhiskerRight {M M' : Bimod P Q} (f : M ⟶ M') (N : Bimod Q' R) :
    M.outerTensor N ⟶ M'.outerTensor N where
  hom := f.hom ▷ N.X
  left_act_hom := by
    simp only [outerTensor_X, outerTensor_actLeft, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      Hom.left_act_hom]
  right_act_hom := by simp [whisker_exchange]

/-- The underlying morphism of `Bimod.outerWhiskerRight f N` is `f.hom ▷ N.X`. -/
@[simp]
theorem outerWhiskerRight_hom {M M' : Bimod P Q} (f : M ⟶ M') (N : Bimod Q' R) :
    (outerWhiskerRight f N).hom = f.hom ▷ N.X := (rfl)

/-- The morphism `M ⊗ g` between outer tensor products, for a morphism `g` of bimodules. -/
def outerWhiskerLeft (M : Bimod P Q) {N N' : Bimod Q' R} (g : N ⟶ N') :
    M.outerTensor N ⟶ M.outerTensor N' where
  hom := M.X ◁ g.hom
  left_act_hom := by simp [← whisker_exchange]
  right_act_hom := by simp [← MonoidalCategory.whiskerLeft_comp]

/-- The underlying morphism of `Bimod.outerWhiskerLeft M g` is `M.X ◁ g.hom`. -/
@[simp]
theorem outerWhiskerLeft_hom (M : Bimod P Q) {N N' : Bimod Q' R} (g : N ⟶ N') :
    (outerWhiskerLeft M g).hom = M.X ◁ g.hom := (rfl)

/-- Whiskering an identity on the right gives an identity. -/
@[simp]
theorem outerWhiskerRight_id (M : Bimod P Q) (N : Bimod Q' R) :
    outerWhiskerRight (𝟙 M) N = 𝟙 (M.outerTensor N) :=
  hom_ext _ _ (by simp)

/-- Whiskering an identity on the left gives an identity. -/
@[simp]
theorem outerWhiskerLeft_id (M : Bimod P Q) (N : Bimod Q' R) :
    outerWhiskerLeft M (𝟙 N) = 𝟙 (M.outerTensor N) :=
  hom_ext _ _ (by simp)

/-- Whiskering on the right preserves composition. -/
@[reassoc]
theorem outerWhiskerRight_comp {M M' M'' : Bimod P Q} (f : M ⟶ M') (f' : M' ⟶ M'')
    (N : Bimod Q' R) :
    outerWhiskerRight (f ≫ f') N = outerWhiskerRight f N ≫ outerWhiskerRight f' N :=
  hom_ext _ _ (by simp)

/-- Whiskering on the left preserves composition. -/
@[reassoc]
theorem outerWhiskerLeft_comp (M : Bimod P Q) {N N' N'' : Bimod Q' R} (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    outerWhiskerLeft M (g ≫ g') = outerWhiskerLeft M g ≫ outerWhiskerLeft M g' :=
  hom_ext _ _ (by simp)

/-- Whiskerings on the two sides commute. -/
@[reassoc]
theorem outerWhisker_exchange {M M' : Bimod P Q} {N N' : Bimod Q' R} (f : M ⟶ M') (g : N ⟶ N') :
    outerWhiskerLeft M g ≫ outerWhiskerRight f N' =
      outerWhiskerRight f N ≫ outerWhiskerLeft M' g :=
  hom_ext _ _ (by simp [whisker_exchange])

/-- The associator `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)` of the outer tensor product of bimodules, given by
the associator of the ambient category. -/
def outerAssociator (M : Bimod P Q) (N : Bimod Q' R) (K : Bimod R' S) :
    (M.outerTensor N).outerTensor K ≅ M.outerTensor (N.outerTensor K) :=
  isoOfIso (α_ M.X N.X K.X) (by simp) (by simp)

/-- The underlying morphism of `Bimod.outerAssociator` is the associator of the ambient
category. -/
@[simp]
theorem outerAssociator_hom_hom (M : Bimod P Q) (N : Bimod Q' R) (K : Bimod R' S) :
    (outerAssociator M N K).hom.hom = (α_ M.X N.X K.X).hom := (rfl)

/-- The underlying morphism of the inverse of `Bimod.outerAssociator` is the inverse associator of
the ambient category. -/
@[simp]
theorem outerAssociator_inv_hom (M : Bimod P Q) (N : Bimod Q' R) (K : Bimod R' S) :
    (outerAssociator M N K).inv.hom = (α_ M.X N.X K.X).inv := (rfl)

/-- The associator of the outer tensor product is natural in the first bimodule. -/
@[reassoc]
theorem outerWhiskerRight_outerWhiskerRight_comp_outerAssociator_hom {M M' : Bimod P Q}
    (f : M ⟶ M') (N : Bimod Q' R) (K : Bimod R' S) :
    outerWhiskerRight (outerWhiskerRight f N) K ≫ (outerAssociator M' N K).hom =
      (outerAssociator M N K).hom ≫ outerWhiskerRight f (N.outerTensor K) :=
  hom_ext _ _ (by simp)

/-- The associator of the outer tensor product is natural in the second bimodule. -/
@[reassoc]
theorem outerWhiskerRight_outerWhiskerLeft_comp_outerAssociator_hom (M : Bimod P Q)
    {N N' : Bimod Q' R} (g : N ⟶ N') (K : Bimod R' S) :
    outerWhiskerRight (outerWhiskerLeft M g) K ≫ (outerAssociator M N' K).hom =
      (outerAssociator M N K).hom ≫ outerWhiskerLeft M (outerWhiskerRight g K) :=
  hom_ext _ _ (by simp)

/-- The associator of the outer tensor product is natural in the third bimodule. -/
@[reassoc]
theorem outerWhiskerLeft_comp_outerAssociator_hom (M : Bimod P Q) (N : Bimod Q' R)
    {K K' : Bimod R' S} (h : K ⟶ K') :
    outerWhiskerLeft (M.outerTensor N) h ≫ (outerAssociator M N K').hom =
      (outerAssociator M N K).hom ≫ outerWhiskerLeft M (outerWhiskerLeft N h) :=
  hom_ext _ _ (by simp)

end Bimod
