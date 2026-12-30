/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import TauCeti.CategoryTheory.Monoidal.Shift
import TauCeti.CategoryTheory.Monoidal.Scalar.Shift

/-!
# Braided monoidal categories with a compatible shift

Let `C` be a braided monoidal category with shifts by `A`, whose tensor product commutes with the
shifts in each variable. So there are isomorphisms `X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` and
`X ⊗ Y⟦a⟧ ≅ (X ⊗ Y)⟦a⟧`. This file says what it means that they are compatible with the associator,
the unitors and the braiding: a shift of any factor can be moved out of a tensor product before or
after rearranging the factors. The class `CategoryTheory.BraidedCategory.IsCompatibleWithShift` asks
this for the shift of the first factor and the associator, which is
`CategoryTheory.MonoidalCategory.IsCompatibleWithShift`, and for the shift of the second factor and
the braiding. The other laws follow if the isomorphisms `X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` are also
natural in `Y`, that is, if the transformations `- ◁ f` commute with the shifts. This is part of
Mathlib's `Functor.CommShift₂`.

No sign appears in these laws. In a tensor triangulated category the sign is in the comparison of
the two orders of moving out a shift from both factors, which is Mathlib's `Functor.CommShift₂Int`.
Together with the compatibility with the symmetry it gives the *Koszul sign rule*: up to the
isomorphisms above, the symmetry of `X⟦m⟧` and `Y⟦n⟧` is `(-1) ^ (m * n)` times the shift of the
symmetry of `X` and `Y`. In particular the symmetry of `(𝟙_ C)⟦1⟧` with itself is `-1`.

## Main declarations

* `CategoryTheory.BraidedCategory.IsCompatibleWithShift C A`: the compatibility of the braided
  monoidal structure with the shifts;
* `CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_whiskerRight_associator` and
  `CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_associator`: the associator and a shift of
  the second or the third factor;
* `CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_rightUnitor` and
  `CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_leftUnitor`: the unitors;
* `CategoryTheory.SymmetricCategory.braiding_shift_shift`: the Koszul sign rule;
* `CategoryTheory.MonoidalCategory.selfBraidingScalar_shift`: for an invertible object `X`, the
  self-braidings of `X⟦n⟧` and of `X` are scalars that differ by the sign `(-1) ^ n`;
* `CategoryTheory.MonoidalCategory.selfBraidingScalar_shift_one_tensorUnit`: the self-braiding of
  `(𝟙_ C)⟦1⟧` is `-1`.

## References

* M. Hovey, J. H. Palmieri, N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer. Math.
  Soc. 610 (1997), Appendix A.
* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Remark 2.7.
-/

public section

namespace CategoryTheory.BraidedCategory

open MonoidalCategory

variable (C A : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] [AddMonoid A]
  [HasShift C A] [∀ X : C, (tensorLeft X).CommShift A] [∀ Y : C, (tensorRight Y).CommShift A]

/-- A braided monoidal category `C` is compatible with the shifts if the isomorphisms
`X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` and `X ⊗ Y⟦a⟧ ≅ (X ⊗ Y)⟦a⟧` are compatible with the associator and the
braiding. If the first isomorphism is also natural in `Y`, which is the hypothesis
`NatTrans.CommShift ((curriedTensor C).flip.map f) A` and holds under Mathlib's
`Functor.CommShift₂`, then these two laws imply the laws for the other factors and for the unitors:
`CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_whiskerRight_associator`,
`CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_associator`,
`CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_rightUnitor` and
`CategoryTheory.BraidedCategory.commShiftIso_tensorLeft_leftUnitor`. -/
class IsCompatibleWithShift : Prop extends
    toMonoidalIsCompatibleWithShift : MonoidalCategory.IsCompatibleWithShift C A where
  /-- A shift of the second factor can be moved out before or after applying the braiding. -/
  commShiftIso_tensorLeft_braiding (X Y : C) (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ≫ (β_ X Y).hom⟦a⟧' =
      (β_ X (Y⟦a⟧)).hom ≫ ((tensorRight X).commShiftIso a).hom.app Y

attribute [reassoc] IsCompatibleWithShift.commShiftIso_tensorLeft_braiding

export IsCompatibleWithShift (commShiftIso_tensorLeft_braiding
  commShiftIso_tensorLeft_braiding_assoc)

variable {C A} [IsCompatibleWithShift C A]

/-- The isomorphism between tensoring on the left and on the right with `X`, which is the braiding,
commutes with the shifts. -/
instance commShift_tensorLeftIsoTensorRight_hom (X : C) :
    NatTrans.CommShift (tensorLeftIsoTensorRight X).hom A where
  shift_comm a := by
    ext Y
    simpa using commShiftIso_tensorLeft_braiding X Y a

variable [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- A shift of the second factor of a triple tensor product can be moved out before or after
applying the associator. -/
@[reassoc]
theorem commShiftIso_tensorLeft_whiskerRight_associator (X Y Z : C) (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ▷ Z ≫
        ((tensorRight Z).commShiftIso a).hom.app (X ⊗ Y) ≫ (α_ X Y Z).hom⟦a⟧' =
      (α_ X (Y⟦a⟧) Z).hom ≫ X ◁ ((tensorRight Z).commShiftIso a).hom.app Y ≫
        ((tensorLeft X).commShiftIso a).hom.app (Y ⊗ Z) := by
  have hex : (α_ X Y Z).hom⟦a⟧' ≫ (β_ X (Y ⊗ Z)).hom⟦a⟧' ≫ (α_ Y Z X).hom⟦a⟧' =
      ((β_ X Y).hom ▷ Z)⟦a⟧' ≫ (α_ Y X Z).hom⟦a⟧' ≫ (Y ◁ (β_ X Z).hom)⟦a⟧' := by
    simp only [← Functor.map_comp, hexagon_forward]
  have hβ : ((tensorLeft X).commShiftIso a).hom.app Y ▷ Z ≫ (β_ X Y).hom⟦a⟧' ▷ Z =
      (β_ X (Y⟦a⟧)).hom ▷ Z ≫ ((tensorRight X).commShiftIso a).hom.app Y ▷ Z := by
    rw [← comp_whiskerRight, commShiftIso_tensorLeft_braiding, comp_whiskerRight]
  have h₁ : (β_ X Y).hom⟦a⟧' ▷ Z ≫ ((tensorRight Z).commShiftIso a).hom.app (Y ⊗ X) =
      ((tensorRight Z).commShiftIso a).hom.app (X ⊗ Y) ≫ ((β_ X Y).hom ▷ Z)⟦a⟧' :=
    (tensorRight Z).commShiftIso_hom_naturality (β_ X Y).hom a
  have h₂ : X ◁ ((tensorRight Z).commShiftIso a).hom.app Y ≫ (β_ X ((Y ⊗ Z)⟦a⟧)).hom =
      (β_ X (Y⟦a⟧ ⊗ Z)).hom ≫ ((tensorRight Z).commShiftIso a).hom.app Y ▷ X :=
    braiding_naturality_right _ _
  -- Move `X` past `Y ⊗ Z`, which reduces to a shift of the first factor.
  rw [← cancel_mono ((β_ X (Y ⊗ Z)).hom⟦a⟧' ≫ (α_ Y Z X).hom⟦a⟧')]
  simp only [Category.assoc]
  rw [hex, ← reassoc_of% h₁, reassoc_of% hβ, commShiftIso_tensorRight_associator_assoc,
    commShiftIso_tensorLeft_braiding_assoc, reassoc_of% h₂, commShiftIso_tensorRight_associator,
    hexagon_forward_assoc, commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft]

/-- A shift of the last factor of a triple tensor product can be moved out before or after applying
the associator. -/
@[reassoc]
theorem commShiftIso_tensorLeft_associator (X Y Z : C) (a : A) :
    ((tensorLeft (X ⊗ Y)).commShiftIso a).hom.app Z ≫ (α_ X Y Z).hom⟦a⟧' =
      (α_ X Y (Z⟦a⟧)).hom ≫ X ◁ ((tensorLeft Y).commShiftIso a).hom.app Z ≫
        ((tensorLeft X).commShiftIso a).hom.app (Y ⊗ Z) := by
  have hβ : X ◁ ((tensorLeft Y).commShiftIso a).hom.app Z ≫ X ◁ (β_ Y Z).hom⟦a⟧' =
      X ◁ (β_ Y (Z⟦a⟧)).hom ≫ X ◁ ((tensorRight Y).commShiftIso a).hom.app Z := by
    rw [← whiskerLeft_comp, commShiftIso_tensorLeft_braiding, whiskerLeft_comp]
  have hβ' : ((tensorLeft X).commShiftIso a).hom.app Z ▷ Y ≫ (β_ X Z).hom⟦a⟧' ▷ Y =
      (β_ X (Z⟦a⟧)).hom ▷ Y ≫ ((tensorRight X).commShiftIso a).hom.app Z ▷ Y := by
    rw [← comp_whiskerRight, commShiftIso_tensorLeft_braiding, comp_whiskerRight]
  have hn : X ◁ (β_ Y Z).hom⟦a⟧' ≫ ((tensorLeft X).commShiftIso a).hom.app (Z ⊗ Y) =
      ((tensorLeft X).commShiftIso a).hom.app (Y ⊗ Z) ≫ (X ◁ (β_ Y Z).hom)⟦a⟧' :=
    (tensorLeft X).commShiftIso_hom_naturality (β_ Y Z).hom a
  have hn' : (β_ X Z).hom⟦a⟧' ▷ Y ≫ ((tensorRight Y).commShiftIso a).hom.app (Z ⊗ X) =
      ((tensorRight Y).commShiftIso a).hom.app (X ⊗ Z) ≫ ((β_ X Z).hom ▷ Y)⟦a⟧' :=
    (tensorRight Y).commShiftIso_hom_naturality (β_ X Z).hom a
  have h₁ : (α_ (Z⟦a⟧) X Y).inv ≫ ((tensorRight X).commShiftIso a).hom.app Z ▷ Y ≫
      ((tensorRight Y).commShiftIso a).hom.app (Z ⊗ X) =
        ((tensorRight (X ⊗ Y)).commShiftIso a).hom.app Z ≫ (α_ Z X Y).inv⟦a⟧' := by
    rw [Iso.inv_comp_eq, ← commShiftIso_tensorRight_associator_assoc, Iso.hom_inv_id_map,
      Category.comp_id]
  have h₂ : X ◁ ((tensorRight Y).commShiftIso a).hom.app Z ≫
      ((tensorLeft X).commShiftIso a).hom.app (Z ⊗ Y) ≫ (α_ X Z Y).inv⟦a⟧' =
        (α_ X (Z⟦a⟧) Y).inv ≫ ((tensorLeft X).commShiftIso a).hom.app Z ▷ Y ≫
          ((tensorRight Y).commShiftIso a).hom.app (X ⊗ Z) := by
    rw [Iso.eq_inv_comp, ← commShiftIso_tensorLeft_whiskerRight_associator_assoc,
      Iso.hom_inv_id_map, Category.comp_id]
  have h₃ : ((tensorLeft (X ⊗ Y)).commShiftIso a).hom.app Z ≫ (α_ X Y Z).hom⟦a⟧' ≫
      (X ◁ (β_ Y Z).hom)⟦a⟧' ≫ (α_ X Z Y).inv⟦a⟧' ≫ ((β_ X Z).hom ▷ Y)⟦a⟧' =
        (β_ (X ⊗ Y) (Z⟦a⟧)).hom ≫ ((tensorRight (X ⊗ Y)).commShiftIso a).hom.app Z ≫
          (α_ Z X Y).inv⟦a⟧' := by
    rw [← commShiftIso_tensorLeft_braiding_assoc]
    simp only [← Functor.map_comp, ← hexagon_reverse, Iso.hom_inv_id_assoc]
  -- Move `Z` past `X ⊗ Y`, which reduces to shifts of the first and second factors.
  rw [← cancel_mono ((X ◁ (β_ Y Z).hom)⟦a⟧' ≫ (α_ X Z Y).inv⟦a⟧' ≫ ((β_ X Z).hom ▷ Y)⟦a⟧'),
    ← cancel_epi (α_ X Y (Z⟦a⟧)).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h₃, ← reassoc_of% hn, reassoc_of% hβ, reassoc_of% h₂, ← hn', reassoc_of% hβ',
    ← hexagon_reverse_assoc, h₁]

/-- The left unitor commutes with the shifts. -/
@[reassoc]
theorem commShiftIso_tensorLeft_leftUnitor (X : C) (a : A) :
    ((tensorLeft (𝟙_ C)).commShiftIso a).hom.app X ≫ (λ_ X).hom⟦a⟧' = (λ_ (X⟦a⟧)).hom := by
  rw [← braiding_rightUnitor, Functor.map_comp, commShiftIso_tensorLeft_braiding_assoc,
    commShiftIso_tensorRight_rightUnitor, braiding_rightUnitor]

end CategoryTheory.BraidedCategory

namespace CategoryTheory.SymmetricCategory

open MonoidalCategory TauCeti

/-- In a symmetric monoidal category, a shift of the first factor can be moved out before or after
applying the braiding. -/
@[reassoc]
theorem commShiftIso_tensorRight_braiding {C A : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] [AddMonoid A] [HasShift C A] [∀ X : C, (tensorLeft X).CommShift A]
    [∀ Y : C, (tensorRight Y).CommShift A] [BraidedCategory.IsCompatibleWithShift C A] (X Y : C)
    (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ≫ (β_ X Y).hom⟦a⟧' =
      (β_ (X⟦a⟧) Y).hom ≫ ((tensorLeft Y).commShiftIso a).hom.app X := by
  rw [← cancel_epi (β_ Y (X⟦a⟧)).hom, ← BraidedCategory.commShiftIso_tensorLeft_braiding_assoc,
    ← Functor.map_comp, symmetry, symmetry_assoc]
  simp

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int]
  [BraidedCategory.IsCompatibleWithShift C ℤ]

/-- **The Koszul sign rule.** The symmetry of `X⟦m⟧` and `Y⟦n⟧` is `(-1) ^ (m * n)` times the shift
of the symmetry of `X` and `Y`. On both sides the shift by `m` of `X` and the shift by `n` of `Y`
are moved out of the tensor product. -/
theorem braiding_shift_shift (X Y : C) (m n : ℤ) :
    (β_ (X⟦m⟧) (Y⟦n⟧)).hom ≫ ((tensorRight (X⟦m⟧)).commShiftIso n).hom.app Y ≫
        (((tensorLeft Y).commShiftIso m).hom.app X)⟦n⟧' =
      (m * n).negOnePow • (((tensorRight (Y⟦n⟧)).commShiftIso m).hom.app X ≫
        (((tensorLeft X).commShiftIso n).hom.app Y)⟦m⟧' ≫ (shiftComm (X ⊗ Y) m n).inv ≫
          (β_ X Y).hom⟦m⟧'⟦n⟧') := by
  have h := (curriedTensor C).commShift₂_comm .int X Y m n =≫ (β_ X Y).hom⟦m⟧'⟦n⟧'
  have h' := commShiftIso_tensorRight_braiding X Y m
  have h'' := BraidedCategory.commShiftIso_tensorLeft_braiding_assoc (X⟦m⟧) Y n
    ((((tensorLeft Y).commShiftIso m).hom.app X)⟦n⟧')
  dsimp at h h' h''
  rw [← h'', ← Functor.map_comp, ← h', Functor.map_comp, ← Category.assoc, h]
  simp

end CategoryTheory.SymmetricCategory

namespace CategoryTheory.MonoidalCategory

open SymmetricCategory TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int]
  [BraidedCategory.IsCompatibleWithShift C ℤ]

/-- The self-braiding of `(𝟙_ C)⟦n⟧` is `(-1) ^ n`. This is the case `X = 𝟙_ C` of
`CategoryTheory.MonoidalCategory.selfBraidingScalar_shift`. -/
theorem selfBraidingScalar_shift_tensorUnit (n : ℤ) :
    selfBraidingScalar ((𝟙_ C)⟦n⟧) = n.negOnePow • 𝟙 _ := by
  symm
  rw [eq_selfBraidingScalar_iff, ← scalarRightHom_apply_asHom _ (.of (n.negOnePow • 𝟙 (𝟙_ C)))]
  -- The isomorphism `(𝟙_ C)⟦n⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦n⟧⟦n⟧` carries the self-braiding to the sign.
  let c : (𝟙_ C)⟦n⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦n⟧⟦n⟧ := shiftTensorUnitTensorIso n ((𝟙_ C)⟦n⟧)
  have hc : ((tensorRight ((𝟙_ C)⟦n⟧)).commShiftIso n).hom.app (𝟙_ C) ≫
      (((tensorLeft (𝟙_ C)).commShiftIso n).hom.app (𝟙_ C))⟦n⟧' ≫ (λ_ (𝟙_ C)).hom⟦n⟧'⟦n⟧' =
        c.hom := by
    rw [← Functor.map_comp, BraidedCategory.commShiftIso_tensorLeft_leftUnitor,
      shiftTensorUnitTensorIso_hom]
  have hs : (shiftComm (𝟙_ C ⊗ 𝟙_ C) n n).inv = 𝟙 _ := by
    simp [shiftComm, shiftFunctorComm_eq_refl]
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h : (β_ ((𝟙_ C)⟦n⟧) ((𝟙_ C)⟦n⟧)).hom ≫ c.hom = n.negOnePow • c.hom := by
    have h' : (β_ ((𝟙_ C)⟦n⟧) ((𝟙_ C)⟦n⟧)).hom ≫
        ((tensorRight ((𝟙_ C)⟦n⟧)).commShiftIso n).hom.app (𝟙_ C) ≫
          (((tensorLeft (𝟙_ C)).commShiftIso n).hom.app (𝟙_ C))⟦n⟧' =
        n.negOnePow • (((tensorRight ((𝟙_ C)⟦n⟧)).commShiftIso n).hom.app (𝟙_ C) ≫
          (((tensorLeft (𝟙_ C)).commShiftIso n).hom.app (𝟙_ C))⟦n⟧') := by
      simpa [hs, hβ] using braiding_shift_shift (𝟙_ C) (𝟙_ C) n n
    rw [← hc, reassoc_of% h', Linear.units_smul_comp, Category.assoc]
  rw [← cancel_mono c.hom, h, End.scalarRightHom_naturality, End.scalarRightHom_shift,
    End.scalarRightHom_shift]
  simp [scalarRightHom_tensorUnit]

/-- For an invertible object `X`, the self-braiding of `X⟦n⟧` is `(-1) ^ n` times that of `X`, as
scalars. -/
@[simp]
theorem selfBraidingScalar_shift (X : C) [IsInvertible X] (n : ℤ) :
    selfBraidingScalar (X⟦n⟧) = n.negOnePow • selfBraidingScalar X := by
  rw [← selfBraidingScalar_eq_of_iso (shiftTensorUnitTensorIso n X), selfBraidingScalar_tensorObj,
    selfBraidingScalar_shift_tensorUnit, Linear.units_smul_comp, Category.id_comp]

/-- **The self-braiding of `(𝟙_ C)⟦1⟧` is `-1`** in every symmetric monoidal category whose tensor
product is compatible with the shifts, with the signed interchange law. -/
theorem selfBraidingScalar_shift_one_tensorUnit :
    selfBraidingScalar ((𝟙_ C)⟦(1 : ℤ)⟧) = -𝟙 _ := by
  simp

end CategoryTheory.MonoidalCategory
