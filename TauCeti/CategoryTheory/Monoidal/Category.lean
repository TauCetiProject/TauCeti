/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Associators, unitors and interchange of partial closures

In a monoidal category, a tensor product of two morphisms can move past the associator. The two
morphisms on the middle factor then compose.

Given isomorphisms `a : B ⊗ P ≅ Q` and `b : A ⊗ Q ≅ S`, the composite
`α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b : (A ⊗ B) ⊗ P ≅ S` absorbs the two factors `B` and `A` into
`P` one at a time. This file records how conjugation by such composites, and by their unitor
analogues, moves whiskerings around. These identities are what is needed to remove the parentheses
and units of a tensor word by recursion on the word.

A morphism `f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂'` can be closed on the left, by a cup and a cap on the factors
`X₁` and `X₁'`, and on the right, by a cup and a cap on the factors `X₂` and `X₂'`. The two
closures commute.

## Main declarations

* `Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom`: naturality of `W ◁ (α_ X Y Z).hom` for
  tensor products of four morphisms.
* `Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft`: naturality of
  `(α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom`; the case in which the last factor is an identity is
  `Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft`.
* `Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight`: the statement for the
  inverse associator.
* `Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom`: the statement for the
  associator.
* `CategoryTheory.Iso.conj_associator_trans_tensor_whiskerLeft`,
  `CategoryTheory.Iso.conj_associator_trans_whiskerLeft_whiskerRight` and
  `CategoryTheory.Iso.conj_associator_trans_whiskerRight_whiskerRight`: conjugating a whiskering by
  the composite isomorphism.
* `CategoryTheory.Iso.conj_whiskerRight_comp` and
  `CategoryTheory.Iso.conj_rightUnitor_symm_of_comp_eq`: conjugation is compatible with composition,
  and with adding a unit factor on the right.
* `CategoryTheory.Iso.associator_hom_whiskerRight_comp_associator_trans`,
  `CategoryTheory.Iso.leftUnitor_hom_whiskerRight_comp_hom` and
  `CategoryTheory.Iso.rightUnitor_hom_whiskerRight_comp_hom`: absorbing factors is compatible with
  the associator and the unitors.
* `CategoryTheory.MonoidalCategory.comp_rightUnitor_inv_comp_whiskerLeft`: the morphisms
  `X ≅ X ⊗ 𝟙_ C ⟶ X ⊗ U` given by a morphism `𝟙_ C ⟶ U` are natural in `X`.
* `CategoryTheory.End.of_tensorHom_pow_asHom`: the powers of a tensor product of endomorphisms.
* `CategoryTheory.MonoidalCategory.partialClosure_comm`: closing on the left commutes with closing
  on the right.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The whiskered associator `W ◁ (α_ X Y Z).hom` is natural in the four objects. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h) ⊗ₘ k) ≫ W' ◁ (α_ X' Y' Z').hom =
      W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, associator_naturality, Category.comp_id,
    Category.id_comp]

/-- The composite of associators from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z` is natural in the four
objects. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    ((f ⊗ₘ g ⊗ₘ h) ⊗ₘ k) ≫ (α_ W' (X' ⊗ Y') Z').hom ≫ W' ◁ (α_ X' Y' Z').hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  rw [associator_naturality_assoc, Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom]

/-- Moving a tensor product of three morphisms, whiskered on the right, past the two associators
from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z`. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft
    {W W' X X' Y Y' : C} (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (Z : C) :
    (f ⊗ₘ g ⊗ₘ h) ▷ Z ≫ (α_ W' (X' ⊗ Y') Z).hom ≫ W' ◁ (α_ X' Y' Z).hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ 𝟙 Z) := by
  rw [← tensorHom_id, Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft]

/-- Moving a tensor product of morphisms past the inverse associator: the two middle factors
compose. -/
@[reassoc]
theorem _root_.Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight
    {Z Z' A B X Y D : C} (a : A ⟶ X) (b : B ⟶ Y) (c : Z ⟶ Z') (d : X ⟶ D) :
    Z ◁ (a ⊗ₘ b) ≫ (α_ Z X Y).inv ≫ (c ⊗ₘ d) ▷ Y =
      (α_ Z A B).inv ≫ ((c ⊗ₘ (a ≫ d)) ⊗ₘ b) := by
  rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Moving a tensor product of morphisms past the associator: the two middle factors compose. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom
    {Z Z' A B X Y D : C} (a : A ⟶ X) (b : B ⟶ Y) (c : Y ⟶ D) (d : Z ⟶ Z') :
    (a ⊗ₘ b) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ (c ⊗ₘ d) =
      (α_ A B Z).hom ≫ (a ⊗ₘ ((b ≫ c) ⊗ₘ d)) := by
  rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- The action of a morphism `s : 𝟙_ C ⟶ U` from the unit on the objects is natural: it is
`X ≅ X ⊗ 𝟙_ C ⟶ X ⊗ U` on `X`. -/
@[reassoc]
theorem _root_.CategoryTheory.MonoidalCategory.comp_rightUnitor_inv_comp_whiskerLeft {X Y U : C}
    (f : X ⟶ Y) (s : 𝟙_ C ⟶ U) : f ≫ (ρ_ Y).inv ≫ Y ◁ s = (ρ_ X).inv ≫ X ◁ s ≫ f ▷ U := by
  rw [rightUnitor_inv_naturality_assoc, whisker_exchange]

/-- The powers of a tensor product of two endomorphisms are the tensor products of the powers. -/
theorem _root_.CategoryTheory.End.of_tensorHom_pow_asHom {X Y : C} (f : End X) (g : End Y)
    (n : ℕ) : (End.of (f.asHom ⊗ₘ g.asHom) ^ n).asHom = (f ^ n).asHom ⊗ₘ (g ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Closing a morphism `f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂'` on the left, with the cup `a` and the cap `b`,
commutes with closing it on the right, with the cup `c` and the cap `d`. -/
theorem _root_.CategoryTheory.MonoidalCategory.partialClosure_comm {X₁ X₁' X₂ X₂' Y₁ Y₂ : C}
    (a : 𝟙_ C ⟶ Y₁ ⊗ X₁) (b : Y₁ ⊗ X₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ X₂ ⊗ Y₂) (d : X₂' ⊗ Y₂ ⟶ 𝟙_ C)
    (f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂') :
    a ≫ Y₁ ◁ ((ρ_ X₁).inv ≫ X₁ ◁ c ≫ (α_ X₁ X₂ Y₂).inv ≫ f ▷ Y₂ ≫ (α_ X₁' X₂' Y₂).hom ≫
        X₁' ◁ d ≫ (ρ_ X₁').hom) ≫ b =
      c ≫ ((λ_ X₂).inv ≫ a ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom ≫ Y₁ ◁ f ≫ (α_ Y₁ X₁' X₂').inv ≫
        b ▷ X₂' ≫ (λ_ X₂').hom) ▷ Y₂ ≫ d := by
  calc
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ (Y₁ ⊗ X₁) ◁ c) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          ((Y₁ ⊗ X₁') ◁ d ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ a ▷ (X₂ ⊗ Y₂)) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          (b ▷ (X₂' ⊗ Y₂) ≫ 𝟙_ C ◁ d) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange a c, whisker_exchange b d]
    _ = _ := by monoidal

end TauCeti

namespace CategoryTheory.Iso

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A A' B B' D P P' Q Q' S S' : C}

/-- Conjugating a left whiskering by `A ⊗ B` amounts to conjugating it by `B` and then by `A`. -/
theorem conj_associator_trans_tensor_whiskerLeft (a : B ⊗ P ≅ Q) (a' : B ⊗ P' ≅ Q')
    (b : A ⊗ Q ≅ S) (b' : A ⊗ Q' ≅ S') (f : P ⟶ P') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ⊗ B) ◁ f ≫
        (α_ A B P' ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ B ◁ f ≫ a'.hom) ≫ b'.hom := by
  simp

/-- A morphism on the second factor of `A ⊗ B` is conjugated inside the whiskering by `A`. -/
theorem conj_associator_trans_whiskerLeft_whiskerRight (a : B ⊗ P ≅ Q) (a' : B' ⊗ P ≅ Q')
    (b : A ⊗ Q ≅ S) (b' : A ⊗ Q' ≅ S') (f : B ⟶ B') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ◁ f) ▷ P ≫
        (α_ A B' P ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ f ▷ P ≫ a'.hom) ≫ b'.hom := by
  simp

/-- A morphism on the first factor of `A ⊗ B` does not see the absorption of the second. -/
theorem conj_associator_trans_whiskerRight_whiskerRight (a : B ⊗ P ≅ Q) (b : A ⊗ Q ≅ S)
    (b' : A' ⊗ Q ≅ S') (f : A ⟶ A') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (f ▷ B) ▷ P ≫
        (α_ A' B P ≪≫ whiskerLeftIso A' a ≪≫ b').hom =
      b.inv ≫ f ▷ Q ≫ b'.hom := by
  simp only [trans_inv, trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc,
    associator_naturality_left_assoc, inv_hom_id_assoc, whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

/-- Conjugating the right whiskering of a composite is the composite of the conjugates, for any
choice of the isomorphism at the middle object. -/
theorem conj_whiskerRight_comp (a : A ⊗ P ≅ Q) (b : B ⊗ P ≅ Q') (c : D ⊗ P ≅ S) (f : A ⟶ B)
    (g : B ⟶ D) : a.inv ≫ (f ≫ g) ▷ P ≫ c.hom =
      (a.inv ≫ f ▷ P ≫ b.hom) ≫ b.inv ≫ g ▷ P ≫ c.hom := by
  simp

/-- Absorbing `D`, then `B`, then `A` commutes with reassociating `(A ⊗ B) ⊗ D`. -/
theorem associator_hom_whiskerRight_comp_associator_trans (a : D ⊗ P ≅ Q) (b : B ⊗ Q ≅ Q')
    (c : A ⊗ Q' ≅ S) :
    (α_ A B D).hom ▷ P ≫ (α_ A (B ⊗ D) P ≪≫
        whiskerLeftIso A (α_ B D P ≪≫ whiskerLeftIso B a ≪≫ b) ≪≫ c).hom =
      (α_ (A ⊗ B) D P ≪≫ whiskerLeftIso (A ⊗ B) a ≪≫
        α_ A B Q ≪≫ whiskerLeftIso A b ≪≫ c).hom := by
  simp

/-- Absorbing the unit on the left of `A` amounts to removing it. -/
theorem leftUnitor_hom_whiskerRight_comp_hom (a : A ⊗ P ≅ Q) :
    (λ_ A).hom ▷ P ≫ a.hom = (α_ (𝟙_ C) A P ≪≫ whiskerLeftIso (𝟙_ C) a ≪≫ λ_ Q).hom := by
  simp

/-- Absorbing the unit on the right of `A` amounts to removing it. -/
theorem rightUnitor_hom_whiskerRight_comp_hom (a : A ⊗ P ≅ Q) :
    (ρ_ A).hom ▷ P ≫ a.hom = (α_ A (𝟙_ C) P ≪≫ whiskerLeftIso A (λ_ P) ≪≫ a).hom := by
  simp

/-- Morphisms `f : S ⟶ S'` and `g : A ⟶ B` intertwined by isomorphisms `i` and `j` stay so after
adding a unit factor on the right and composing with `a` and `b`. -/
theorem conj_rightUnitor_symm_of_comp_eq (i : S ≅ A) (j : S' ≅ B) (a : A ⊗ 𝟙_ C ≅ Q)
    (b : B ⊗ 𝟙_ C ≅ Q') {f : S ⟶ S'} {g : A ⟶ B} (h : f ≫ j.hom = i.hom ≫ g) :
    (i ≪≫ (ρ_ A).symm ≪≫ a).inv ≫ f ≫ (j ≪≫ (ρ_ B).symm ≪≫ b).hom =
      a.inv ≫ g ▷ 𝟙_ C ≫ b.hom := by
  simp [reassoc_of% h]

end CategoryTheory.Iso
