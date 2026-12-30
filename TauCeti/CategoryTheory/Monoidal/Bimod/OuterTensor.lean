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
* `Bimod.outerAssociator`: the isomorphism `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)` of bimodules.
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

end Bimod
