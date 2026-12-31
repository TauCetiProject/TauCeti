/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal.Shift

/-!
# Shifts and the associator of the derived tensor product

The derived tensor product has isomorphisms `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧`
(`TauCeti.derivedTensorShift₁Iso`) and `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧` (`TauCeti.derivedTensorShift₂Iso`).
The braiding exchanges the two families (`TauCeti.derivedTensorShift₂Iso_hom_app_app_comp_braiding`,
`TauCeti.derivedTensorShift₁Iso_hom_app_app_comp_braiding`). This file shows that they are
compatible with the associator `TauCeti.derivedTensorAssociator`: moving a shift of any one of the
three factors out of a triple tensor product gives the same result for both ways of placing the
parentheses.

No further sign appears in these statements: the Koszul sign for a shift of the second factor is
part of `TauCeti.derivedTensorShift₂Iso`, which on complexes is multiplication by `(-1)^(p*n)` in
first degree `p`. Interchanging shifts by `m` and `n` gives the sign `(-1)^(m*n)`, in
`TauCeti.derivedTensorCommShift₂Int`.

The proofs take place in the monoidal category `DerivedCategory D`, whose tensor product is
isomorphic to the derived tensor product by `TauCeti.derivedTensorIsoCurriedTensor`. Its braided
monoidal structure is compatible with the shifts (`DerivedCategory.isCompatibleWithShift`), which
gives the statement for each of the three factors.

## Main results

* `TauCeti.map_derivedTensorShift₁Iso_hom_app_app_comp_associator`: shifts of the first factor.
* `TauCeti.map_derivedTensorShift₂Iso_hom_app_app_comp_associator`: shifts of the second
  factor.
* `TauCeti.derivedTensorShift₂Iso_hom_app_app_comp_associator`: shifts of the third factor.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory
open MonoidalCategory (tensorLeft tensorRight)

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

namespace TauCeti

open DerivedCategory

local notation "θ" => derivedTensorIsoCurriedTensor D

@[reassoc]
private lemma associator_comp_hom (X Y Z : DerivedCategory D) :
    (((derivedTensorAssociator D).hom.app X).app Y).app Z ≫
        ((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z) ≫ X ◁ ((θ).hom.app Y).app Z =
      ((θ).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫ ((θ).hom.app X).app Y ▷ Z ≫
        (α_ X Y Z).hom := by
  have h := derivedTensorIsoCurriedTensor_associator X Y Z
  rw [MonoidalCategory.map_app_eq_of_isoCurriedTensor θ,
    MonoidalCategory.obj_map_eq_of_isoCurriedTensor θ] at h
  simpa using h

/-- To compare two morphisms to `(X ⊗ᴸ (Y ⊗ᴸ Z))⟦n⟧`, compare them in `(X ⊗ (Y ⊗ Z))⟦n⟧`. -/
private lemma hom_ext_shift {W X Y Z : DerivedCategory D} {n : ℤ}
    {f g : W ⟶ (((derivedTensor D).obj X).obj (((derivedTensor D).obj Y).obj Z))⟦n⟧}
    (h : f ≫ (((θ).hom.app X).app _)⟦n⟧' ≫ (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      g ≫ (((θ).hom.app X).app _)⟦n⟧' ≫ (X ◁ ((θ).hom.app Y).app Z)⟦n⟧') : f = g := by
  simpa only [← Functor.map_comp, cancel_mono] using h

@[reassoc]
private lemma map_associator_comp (X Y Z : DerivedCategory D) (n : ℤ) :
    ((((derivedTensorAssociator D).hom.app X).app Y).app Z)⟦n⟧' ≫
        (((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z))⟦n⟧' ≫
          (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      (((θ).hom.app (((derivedTensor D).obj X).obj Y)).app Z)⟦n⟧' ≫
        (((θ).hom.app X).app Y ▷ Z)⟦n⟧' ≫ (α_ X Y Z).hom⟦n⟧' := by
  simp only [← Functor.map_comp, associator_comp_hom]

private lemma map_app_shift₁_associator_comp {A X Y Z : DerivedCategory D} {n : ℤ}
    (f : A ⟶ (((derivedTensor D).obj X).obj Y)⟦n⟧) :
    ((derivedTensor D).map f).app Z ≫
        ((derivedTensorShift₁Iso D n).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫
          ((((derivedTensorAssociator D).hom.app X).app Y).app Z)⟦n⟧' ≫
            (((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z))⟦n⟧' ≫
              (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      ((θ).hom.app A).app Z ≫ (f ≫ (((θ).hom.app X).app Y)⟦n⟧') ▷ Z ≫
        ((tensorRight Z).commShiftIso n).hom.app (X ⊗ Y) ≫ (α_ X Y Z).hom⟦n⟧' := by
  rw [map_associator_comp, ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight_assoc,
    MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight_assoc,
    MonoidalCategory.map_app_eq_of_isoCurriedTensor θ, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc, MonoidalCategory.curriedTensor_obj_obj]

private lemma obj_map_shift₂_comp {A X Y Z : DerivedCategory D} {n : ℤ}
    (g : A ⟶ (((derivedTensor D).obj Y).obj Z)⟦n⟧) :
    ((derivedTensor D).obj X).map g ≫
        ((derivedTensorShift₂Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) ≫
          (((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z))⟦n⟧' ≫
            (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      ((θ).hom.app X).app A ≫ X ◁ (g ≫ (((θ).hom.app Y).app Z)⟦n⟧') ≫
        ((tensorLeft X).commShiftIso n).hom.app (Y ⊗ Z) := by
  rw [← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft_assoc,
    MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_whiskerLeft,
    MonoidalCategory.obj_map_eq_of_isoCurriedTensor θ, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc, MonoidalCategory.curriedTensor_obj_obj]

/-- **Shifts and the associator.** The isomorphism `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` is compatible with the
associator of the derived tensor product: the two ways to move a shift of the first factor out of
a triple tensor product agree. No sign appears. -/
@[reassoc]
theorem map_derivedTensorShift₁Iso_hom_app_app_comp_associator (X Y Z : DerivedCategory D) (n : ℤ) :
    ((derivedTensor D).map (((derivedTensorShift₁Iso D n).hom.app X).app Y)).app Z ≫
        ((derivedTensorShift₁Iso D n).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫
          ((((derivedTensorAssociator D).hom.app X).app Y).app Z)⟦n⟧' =
      (((derivedTensorAssociator D).hom.app (X⟦n⟧)).app Y).app Z ≫
        ((derivedTensorShift₁Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) := by
  refine hom_ext_shift ?_
  simp only [Category.assoc]
  rw [map_app_shift₁_associator_comp (A := ((derivedTensor D).obj (X⟦n⟧)).obj Y),
    ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight,
    MonoidalCategory.comp_whiskerRight, Category.assoc,
    MonoidalCategory.commShiftIso_tensorRight_associator,
    ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight_assoc,
    MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft,
    associator_comp_hom_assoc]
  simp only [MonoidalCategory.curriedTensor_obj_obj]

/-- The isomorphisms for a shift of the middle factor of a triple tensor product are compatible with
the associator of the derived tensor product. No sign appears. -/
@[reassoc]
theorem map_derivedTensorShift₂Iso_hom_app_app_comp_associator
    (X Y Z : DerivedCategory D) (n : ℤ) :
    ((derivedTensor D).map (((derivedTensorShift₂Iso D n).hom.app X).app Y)).app Z ≫
        ((derivedTensorShift₁Iso D n).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫
          ((((derivedTensorAssociator D).hom.app X).app Y).app Z)⟦n⟧' =
      (((derivedTensorAssociator D).hom.app X).app (Y⟦n⟧)).app Z ≫
        ((derivedTensor D).obj X).map (((derivedTensorShift₁Iso D n).hom.app Y).app Z) ≫
          ((derivedTensorShift₂Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) := by
  refine hom_ext_shift ?_
  simp only [Category.assoc]
  rw [map_app_shift₁_associator_comp (A := ((derivedTensor D).obj X).obj (Y⟦n⟧)),
    obj_map_shift₂_comp, ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft,
    ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight,
    MonoidalCategory.comp_whiskerRight, Category.assoc,
    BraidedCategory.commShiftIso_tensorLeft_whiskerRight_associator,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_comp_hom_assoc]

/-- The isomorphisms for a shift of the last factor of a triple tensor product are compatible with
the associator of the derived tensor product. No sign appears. -/
@[reassoc]
theorem derivedTensorShift₂Iso_hom_app_app_comp_associator (X Y Z : DerivedCategory D) (n : ℤ) :
    ((derivedTensorShift₂Iso D n).hom.app (((derivedTensor D).obj X).obj Y)).app Z ≫
        ((((derivedTensorAssociator D).hom.app X).app Y).app Z)⟦n⟧' =
      (((derivedTensorAssociator D).hom.app X).app Y).app (Z⟦n⟧) ≫
        ((derivedTensor D).obj X).map (((derivedTensorShift₂Iso D n).hom.app Y).app Z) ≫
          ((derivedTensorShift₂Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) := by
  refine hom_ext_shift ?_
  simp only [Category.assoc]
  rw [obj_map_shift₂_comp, ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft,
    MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_comp_hom_assoc, map_associator_comp,
    ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft_assoc,
    MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_whiskerRight_assoc]
  simp only [MonoidalCategory.curriedTensor_obj_obj,
    BraidedCategory.commShiftIso_tensorLeft_associator]

end TauCeti
