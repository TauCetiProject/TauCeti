/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Shift
import TauCeti.CategoryTheory.Shift.ShiftedHom

/-!
# Associativity and graded commutativity of cup products

For classes `x ∈ Hⁱ(M)`, `y ∈ Hʲ(N)` and `z ∈ Hᵏ(P)` in the cohomology of objects of the derived
category, this file proves that the cup products `CategoryTheory.ShiftedHom.derivedCup` satisfy

* `(x ∪ y) ∪ z = x ∪ (y ∪ z)`, under the associator `(M ⊗ᴸ N) ⊗ᴸ P ≅ M ⊗ᴸ (N ⊗ᴸ P)`;
* `x ∪ y = (-1)^(i*j) • (y ∪ x)`, under the braiding `M ⊗ᴸ N ≅ N ⊗ᴸ M`.

The cup product `x ∪ y` is the composition of `y` with the morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` given by
tensoring with `x`, so associativity reduces to the associativity of the composition of shifted
morphisms and to the compatibility of these morphisms with the associator, for which no sign
appears. The sign in the second formula is that of the interchange of the shifts by `i` and `j`, in
`TauCeti.derivedTensorCommShift₂Int`.

## Main results

* `CategoryTheory.ShiftedHom.derivedCupLeft_derivedCup`: tensoring with `x ∪ y` is tensoring with
  `y` and then with `x`.
* `CategoryTheory.ShiftedHom.derivedCup_assoc`: associativity.
* `CategoryTheory.ShiftedHom.derivedTensorHom_comp_braiding`: graded commutativity of the external
  product of shifted morphisms.
* `CategoryTheory.ShiftedHom.derivedCup_comm`: graded commutativity.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open scoped MonoidalCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

namespace CategoryTheory.ShiftedHom

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  {M N P : DerivedCategory D} {i j k ij jk n : ℤ}

/-- The unit of `D`, placed in degree `0`. -/
local notation "𝟙ᴰ" => Functor.obj (singleFunctor D 0) (𝟙_ D)

/-- Tensoring with a class of `Hⁱ(M)` is compatible with the associator: tensoring the morphism
`N ⟶ (M ⊗ᴸ N)⟦i⟧` with `P` gives the morphism `N ⊗ᴸ P ⟶ (M ⊗ᴸ (N ⊗ᴸ P))⟦i⟧`. No sign appears. -/
lemma map_derivedCupLeft_comp_associator (x : ShiftedHom 𝟙ᴰ M i) (N P : DerivedCategory D) :
    ShiftedHom.map (derivedCupLeft x N) ((derivedTensor D).flip.obj P) ≫
        ((((derivedTensorAssociator D).hom.app M).app N).app P)⟦i⟧' =
      derivedCupLeft x (((derivedTensor D).obj N).obj P) := by
  have h := map_derivedTensorShift₁Iso_hom_app_app_comp_associator M N P i
  have hx := NatTrans.congr_app
    (NatTrans.congr_app ((derivedTensorAssociator D).hom.naturality x) N) P
  have hl : ((derivedTensor D).map ((derivedTensorLeftUnitor D).inv.app N)).app P ≫
      (((derivedTensorAssociator D).hom.app 𝟙ᴰ).app N).app P =
        (derivedTensorLeftUnitor D).inv.app (((derivedTensor D).obj N).obj P) := by
    rw [← cancel_mono ((derivedTensorLeftUnitor D).hom.app (((derivedTensor D).obj N).obj P)),
      Category.assoc, derivedTensorAssociator_leftUnitor, Iso.inv_hom_id_app, ← NatTrans.comp_app,
      ← Functor.map_comp, Iso.inv_hom_id_app]
    simp
  dsimp at hx
  simp only [derivedCupLeft_eq, ShiftedHom.map, commShiftIso_derivedTensor_flip_obj,
    Functor.flip_obj_map, Iso.app_hom, Functor.mapIso_hom, flipFunctor_map_app_app,
    Functor.map_comp, NatTrans.comp_app, Category.assoc, h]
  rw [reassoc_of% hx, reassoc_of% hl]

/-- Tensoring with a cup product `x ∪ y` is tensoring with `y` and then with `x`, up to the
associator. -/
theorem derivedCupLeft_derivedCup (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n)
    (P : DerivedCategory D) :
    derivedCupLeft (derivedCup x y h) P ≫
        ((((derivedTensorAssociator D).hom.app M).app N).app P)⟦n⟧' =
      (derivedCupLeft y P).comp (derivedCupLeft x (((derivedTensor D).obj N).obj P)) h := by
  rw [derivedCupLeft_eq_comp_map, derivedCup_eq_comp_derivedCupLeft, ShiftedHom.map_comp,
    ← map_derivedCupLeft_comp_associator, derivedCupLeft_eq_comp_map y P, Category.assoc,
    comp_comp_shift_map]
  simp only [ShiftedHom.comp, Category.assoc]
  -- The values of `bifunctorComp₂₃` are by definition iterated derived tensor products.
  rfl

/-- **Associativity of the cup product.** The associator `(M ⊗ᴸ N) ⊗ᴸ P ≅ M ⊗ᴸ (N ⊗ᴸ P)` sends
`(x ∪ y) ∪ z` to `x ∪ (y ∪ z)`. -/
theorem derivedCup_assoc (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (z : ShiftedHom 𝟙ᴰ P k)
    (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) :
    derivedCup (derivedCup x y hij) z h ≫
        ((((derivedTensorAssociator D).hom.app M).app N).app P)⟦n⟧' =
      derivedCup x (derivedCup y z hjk) (by rw [← hjk, ← add_assoc, hij, h]) := by
  rw [derivedCup_eq_comp_derivedCupLeft, comp_comp_shift_map, derivedCupLeft_derivedCup,
    derivedCup_eq_comp_derivedCupLeft, derivedCup_eq_comp_derivedCupLeft,
    ShiftedHom.comp_assoc _ _ _ hjk hij (by rw [hij, h])]

/-- **Graded commutativity of the external product.** For `x : A ⟶ M⟦i⟧` and `y : B ⟶ N⟦j⟧`, the
braidings of `A` with `B` and of `M` with `N` exchange the external products of `x` with `y` and of
`y` with `x`, up to the sign `(-1)^(i*j)`. -/
theorem derivedTensorHom_comp_braiding {A B : DerivedCategory D} (x : ShiftedHom A M i)
    (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x y h ≫ (((derivedTensorBraiding D).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • (((derivedTensorBraiding D).hom.app A).app B ≫
        derivedTensorHom y x ((add_comm j i).trans h)) := by
  have hcomm := (derivedTensor D).commShift₂_comm .int N M j i
  have hadd := (shiftFunctorAdd' (DerivedCategory D) i j n h).inv.naturality
    (((derivedTensorBraiding D).hom.app M).app N)
  have h₁ := congrArg (shiftFunctor (DerivedCategory D) j).map
    (derivedTensorShift₁Iso_hom_app_app_comp_braiding M N i)
  have h₂ := derivedTensorShift₂Iso_hom_app_app_comp_braiding (M⟦i⟧) N j
  have h₃ := ((derivedTensorBraiding D).hom.app (M⟦i⟧)).naturality y
  have h₄ := NatTrans.congr_app ((derivedTensorBraiding D).hom.naturality x) B
  have h₅ := ((derivedTensor D).map y).naturality x
  simp only [commShiftIso_derivedTensor_obj, commShiftIso_derivedTensor_flip_obj,
    Iso.app_hom, CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow] at hcomm
  dsimp at hcomm hadd h₁ h₂ h₃ h₄ h₅
  simp only [Functor.map_comp] at h₁
  rw [derivedTensorHom_eq, derivedTensorHom_eq]
  simp only [Category.assoc]
  -- Move the braiding to the left.
  rw [← hadd, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅]
  -- Interchange the shifts by `i` and `j` in the product of `y` and `x`, which gives the sign.
  rw [reassoc_of% hcomm]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, smul_smul]
  rw [mul_comm j i, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_smul]
  rw [shiftFunctorComm_eq _ j i n ((add_comm j i).trans h)]
  simp

/-- **Graded commutativity of the cup product.** For classes `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`, the
braiding `M ⊗ᴸ N ≅ N ⊗ᴸ M` sends `x ∪ y` to `(-1)^(i*j) • (y ∪ x)`. -/
theorem derivedCup_comm (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x y h ≫ (((derivedTensorBraiding D).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • derivedCup y x ((add_comm j i).trans h) := by
  rw [derivedCup_eq, derivedCup_eq, Category.assoc, derivedTensorHom_comp_braiding,
    derivedTensorBraiding_hom_app_unit_app_unit, Category.id_comp, Linear.comp_units_smul]

end CategoryTheory.ShiftedHom
