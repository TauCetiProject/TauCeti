/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rotation
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Bending

/-!
# The building block of the half-braiding of an induced object

Let `F : C ⥤ D` be a strong monoidal, additive, `k`-linear functor, where `D` has a `k`-bilinear
tensor product. The object `⨁ S, F S ⊗ V ⊗ F Sᘁ` induced by `V : D` has a half-braiding relative to
`F` whose components are sums of the morphisms

`(F f ≫ δ) ▷ V ▷ F Aᘁ ▷ F Y ≫ F Y' ◁ F B ◁ V ◁ (μ ≫ F m(g)) :
  (F A ⊗ V ⊗ F Aᘁ) ⊗ F Y ⟶ F Y' ⊗ F B ⊗ V ⊗ F Bᘁ`

for `g : Y ⊗ B ⟶ A` and `f : A ⟶ Y' ⊗ B`, up to associators. Here `m(g) : Aᘁ ⊗ Y ⟶ Bᘁ` is the mate
`CategoryTheory.ExactPairing.unrotateEquiv` of `g`, and `μ` and `δ` are the tensor comparisons of
`F`. This file defines this morphism, as a bilinear map in `g` and `f`, and proves the laws from
which the half-braiding axioms follow. Only the objects whose duals occur need a right dual, and no
semisimplicity is used.

For the identity functor this is the building block `CategoryTheory.Center.inductionTerm` of the
half-braiding of an object induced into the Drinfeld centre.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.inductionTerm`: the building block;
* `CategoryTheory.Functor.RelativeCenter.whiskerLeft_comp_inductionTerm`,
  `CategoryTheory.Functor.RelativeCenter.inductionTerm_comp_whiskerRight` and
  `CategoryTheory.Functor.RelativeCenter.whiskerRight_comp_inductionTerm`: naturality;
* `CategoryTheory.Functor.RelativeCenter.whiskerLeft_μ_comp_inductionTerm_tensor` and
  `CategoryTheory.Functor.RelativeCenter.whiskerLeft_ε_comp_inductionTerm_leftUnitor`: the tensor
  and unit identities.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open ExactPairing (unrotateEquiv)

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

/-!
### A string-diagram identity

The compatibility of `inductionTerm` with the tensorator of `F` reduces to the following identity
in `D`, stated for arbitrary morphisms standing for the images of the basis elements and of their
mates, and for the tensorator.
-/

section Coherence

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

private theorem inductionTerm_tensor_aux {V A A' B B' R R' Y Z M : D} (p : A ⟶ Y ⊗ B)
    (p' : B ⟶ Z ⊗ R) (q : A' ⊗ Y ⟶ B') (q' : B' ⊗ Z ⟶ R') (m : Y ⊗ Z ⟶ M) (q'' : A' ⊗ M ⟶ R')
    (hq : A' ◁ m ≫ q'' = (α_ _ _ _).inv ≫ q ▷ Z ≫ q') :
    (A ⊗ V ⊗ A') ◁ m ≫ (𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv ≫ m ▷ R) ▷ V ▷ A' ▷ M ⊗≫
        M ◁ R ◁ V ◁ q'') =
      (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ p ▷ V ▷ A' ▷ Y ⊗≫ Y ◁ B ◁ V ◁ q) ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ (𝟙 _ ⊗≫ p' ▷ V ▷ B' ▷ Z ⊗≫ Z ◁ R ◁ V ◁ q') ≫ (α_ _ _ _).inv ≫
        m ▷ (R ⊗ V ⊗ R') := by
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ ((V ⊗ A') ◁ m) ≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ M)) ⊗≫
          (m ▷ (R ⊗ V ⊗ A' ⊗ M) ≫ M ◁ R ◁ V ◁ q'') := by
      monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ (Y ⊗ Z)) ⊗≫
          ((Y ⊗ Z) ⊗ R) ◁ ((V ⊗ A') ◁ m) ⊗≫ (m ▷ (R ⊗ V ⊗ A' ⊗ M) ≫ M ◁ R ◁ V ◁ q'') := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ (Y ⊗ Z)) ⊗≫
          (Y ⊗ Z) ◁ R ◁ V ◁ (A' ◁ m ≫ q'') ⊗≫ m ▷ (R ⊗ V ⊗ R') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ V ▷ A' ▷ Y ▷ Z ⊗≫
          Y ◁ (p' ▷ (V ⊗ (A' ⊗ Y) ⊗ Z) ≫ (Z ⊗ R) ◁ (V ◁ (q ▷ Z))) ⊗≫ Y ◁ Z ◁ R ◁ V ◁ q' ⊗≫
          m ▷ (R ⊗ V ⊗ R') := by
      rw [hq]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Coherence

section Term

variable (k : Type w) [CommSemiring k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The building block of the half-braiding of the induced object: for `g : Y ⊗ B ⟶ A` and
`f : A ⟶ Y' ⊗ B` in `C`, the morphism `(F A ⊗ V ⊗ F Aᘁ) ⊗ F Y ⟶ F Y' ⊗ F B ⊗ V ⊗ F Bᘁ` of `D`
which applies the image of `f` to `F A` and the image of the mate `Aᘁ ⊗ Y ⟶ Bᘁ` of `g`
(`CategoryTheory.ExactPairing.unrotateEquiv`) to the remaining factors, through the tensor
comparisons of `F`. It is `k`-bilinear in `g` and `f`; the tensor product of `C` need not be
bilinear. -/
def inductionTerm {A B Y Y' : C} [HasRightDual A] [HasRightDual B] :
    (Y ⊗ B ⟶ A) →ₗ[k] (A ⟶ Y' ⊗ B) →ₗ[k]
      ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗ F.obj Y ⟶ F.obj Y' ⊗ F.obj B ⊗ V ⊗ F.obj Bᘁ) :=
  LinearMap.mk₂ k (fun g f ↦ 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
      F.obj Y' ◁ F.obj B ◁ V ◁ (μ F Aᘁ Y ≫
        F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g)))
    -- The image of the mate of `g` is the mate of the image of `g` in `D`, where it is linear.
    (fun g₁ g₂ f ↦ by simp [monoidalComp, map_unrotateEquiv])
    (fun c g f ↦ by simp [monoidalComp, map_unrotateEquiv])
    (fun g f₁ f₂ ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])

/-- `inductionTerm` applies the image of `f` to `F A` and the image of the mate of `g` to
`F Aᘁ ⊗ F Y`. -/
theorem inductionTerm_apply {A B Y Y' : C} [HasRightDual A] [HasRightDual B] (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    inductionTerm k F V g f = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
      F.obj Y' ◁ F.obj B ◁ V ◁
        (μ F Aᘁ Y ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g)) := by
  simp only [inductionTerm, LinearMap.mk₂_apply]

/-- `inductionTerm` is natural in the object braided past from the left. -/
theorem whiskerLeft_comp_inductionTerm {A B Y Y₁ Y' : C} [HasRightDual A] [HasRightDual B]
    (h : Y ⟶ Y₁) (g : Y₁ ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ F.map h ≫ inductionTerm k F V g f =
      inductionTerm k F V (h ▷ B ≫ g) f := by
  rw [inductionTerm_apply, inductionTerm_apply, ← ExactPairing.whiskerLeft_comp_unrotateEquiv,
    F.map_comp, ← μ_natural_right_assoc]
  generalize μ F Aᘁ Y₁ ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g) = q
  calc
    _ = 𝟙 _ ⊗≫ ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ F.map h ≫
          ((F.map f ≫ δ F Y' B) ▷ (V ⊗ F.obj Aᘁ)) ▷ F.obj Y₁) ⊗≫
          F.obj Y' ◁ F.obj B ◁ V ◁ q := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `inductionTerm` is natural in the object braided past to the right. -/
theorem inductionTerm_comp_whiskerRight {A B Y Y' Y'' : C} [HasRightDual A] [HasRightDual B]
    (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) (h : Y' ⟶ Y'') :
    inductionTerm k F V g f ≫ F.map h ▷ (F.obj B ⊗ V ⊗ F.obj Bᘁ) =
      inductionTerm k F V g (f ≫ h ▷ B) := by
  rw [inductionTerm_apply, inductionTerm_apply, F.map_comp, Category.assoc, ← δ_natural_left]
  generalize μ F Aᘁ Y ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g) = q
  calc
    _ = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
          (F.obj Y' ◁ (F.obj B ◁ V ◁ q) ≫ F.map h ▷ (F.obj B ⊗ V ⊗ F.obj Bᘁ)) := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `inductionTerm` is natural in `V`. -/
theorem whiskerRight_comp_inductionTerm {V' : D} (h : V ⟶ V') {A B Y Y' : C}
    [HasRightDual A] [HasRightDual B] (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    (F.obj A ◁ h ▷ F.obj Aᘁ) ▷ F.obj Y ≫ inductionTerm k F V' g f =
      inductionTerm k F V g f ≫ F.obj Y' ◁ F.obj B ◁ h ▷ F.obj Bᘁ := by
  rw [inductionTerm_apply, inductionTerm_apply]
  generalize μ F Aᘁ Y ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g) = q
  calc
    _ = 𝟙 _ ⊗≫ (F.obj A ◁ (h ▷ (F.obj Aᘁ ⊗ F.obj Y)) ≫
          (F.map f ≫ δ F Y' B) ▷ (V' ⊗ F.obj Aᘁ ⊗ F.obj Y)) ⊗≫
          F.obj Y' ◁ F.obj B ◁ V' ◁ q ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
          F.obj Y' ◁ F.obj B ◁ (h ▷ (F.obj Aᘁ ⊗ F.obj Y) ≫ V' ◁ q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `inductionTerm` of composites through `Y ⊗ T` and `Z ⊗ R` is the composite of the terms for
`Y` and for `Z`, through the tensorator of `F`. -/
theorem whiskerLeft_μ_comp_inductionTerm_tensor {Y Z S T R : C} [HasRightDual S] [HasRightDual T]
    [HasRightDual R] (g : Y ⊗ T ⟶ S) (f : S ⟶ Y ⊗ T) (g' : Z ⊗ R ⟶ T) (f' : T ⟶ Z ⊗ R) :
    (F.obj S ⊗ V ⊗ F.obj Sᘁ) ◁ μ F Y Z ≫
        inductionTerm k F V ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      (α_ _ _ _).inv ≫ inductionTerm k F V g f ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionTerm k F V g' f' ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ (F.obj R ⊗ V ⊗ F.obj Rᘁ) := by
  have hl : F.map (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) ≫ δ F (Y ⊗ Z) R =
      (F.map f ≫ δ F Y T) ≫ F.obj Y ◁ (F.map f' ≫ δ F Z R) ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ F.obj R := by
    simp only [Functor.map_comp, map_whiskerLeft, map_associator_inv, Category.assoc, μ_δ,
      μ_δ_assoc, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  have hr : F.obj Sᘁ ◁ μ F Y Z ≫ μ F Sᘁ (Y ⊗ Z) ≫
      F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g)) =
      (α_ _ _ _).inv ≫ (μ F Sᘁ Y ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g)) ▷
          F.obj Z ≫ μ F Tᘁ Z ≫ F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact g') := by
    rw [ExactPairing.unrotateEquiv_tensor _ HasRightDual.exact, F.map_comp, F.map_comp,
      LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc]
    simp
  rw [inductionTerm_apply, inductionTerm_apply, inductionTerm_apply, hl]
  exact inductionTerm_tensor_aux _ _ _ _ _ _ hr

/-- At the unit object, `inductionTerm` of the left unitor and its inverse is the composite of the
unitors, conjugated by the unit of `F`. -/
theorem whiskerLeft_ε_comp_inductionTerm_leftUnitor (A : C) [HasRightDual A] :
    (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ ε F ≫ inductionTerm k F V (λ_ A).hom (λ_ A).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ (F.obj A ⊗ V ⊗ F.obj Aᘁ) := by
  have hl : F.map (λ_ A).inv ≫ δ F (𝟙_ C) A = (λ_ (F.obj A)).inv ≫ ε F ▷ F.obj A := by
    simp only [map_leftUnitor_inv, Category.assoc, μ_δ, Category.comp_id]
  have hr : F.obj Aᘁ ◁ ε F ≫ μ F Aᘁ (𝟙_ C) ≫
      F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact (λ_ A).hom) =
        (ρ_ (F.obj Aᘁ)).hom := by
    rw [ExactPairing.unrotateEquiv_leftUnitor, LaxMonoidal.right_unitality]
  rw [inductionTerm_apply, hl]
  generalize F.map (unrotateEquiv HasRightDual.exact HasRightDual.exact (λ_ A).hom) = q at hr ⊢
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ ε F ≫
          ε F ▷ ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗ F.obj (𝟙_ C))) ⊗≫
          F.obj (𝟙_ C) ◁ F.obj A ◁ V ◁ (μ F Aᘁ (𝟙_ C) ≫ q) := by
      monoidal
    _ = 𝟙 _ ⊗≫ ε F ▷ (F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗≫
          F.obj (𝟙_ C) ◁ F.obj A ◁ V ◁ (F.obj Aᘁ ◁ ε F ≫ μ F Aᘁ (𝟙_ C) ≫ q) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hr]; monoidal

end Term

end CategoryTheory.Functor.RelativeCenter
