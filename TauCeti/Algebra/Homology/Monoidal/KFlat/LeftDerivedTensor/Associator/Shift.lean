/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift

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

For a shift of the first factor the statement is proved on K-flat complexes, where it is
`CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator`. The other two cases follow from the
hexagon identities. The proofs take place in the monoidal category `DerivedCategory D`, whose tensor
product is isomorphic to the derived tensor product by `TauCeti.derivedTensorIsoCurriedTensor`.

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

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

namespace TauCeti

open DerivedCategory

/-! ### Shifts in the monoidal category `DerivedCategory D` -/

local notation "θ" => derivedTensorIsoCurriedTensor D

/-- The isomorphisms `X⟦n⟧ ⊗ᴸ Y ⟶ (X ⊗ᴸ Y)⟦n⟧`, transported along
`derivedTensorIsoCurriedTensor`. -/
private def shift₁NatTrans (n : ℤ) :
    shiftFunctor (DerivedCategory D) n ⋙ MonoidalCategory.curriedTensor (DerivedCategory D) ⟶
      MonoidalCategory.curriedTensor (DerivedCategory D) ⋙
        (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory D) n) :=
  whiskerLeft _ (θ).inv ≫ (derivedTensorShift₁Iso D n).hom ≫ whiskerRight (θ).hom _

/-- The isomorphism `X⟦n⟧ ⊗ᴸ Y ⟶ (X ⊗ᴸ Y)⟦n⟧`, for the tensor product of the derived category. -/
private def shift₁ (X Y : DerivedCategory D) (n : ℤ) : X⟦n⟧ ⊗ Y ⟶ (X ⊗ Y)⟦n⟧ :=
  ((shift₁NatTrans n).app X).app Y

@[reassoc]
private lemma hom_comp_shift₁ (X Y : DerivedCategory D) (n : ℤ) :
    ((θ).hom.app (X⟦n⟧)).app Y ≫ shift₁ X Y n =
      ((derivedTensorShift₁Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  simp [shift₁, shift₁NatTrans]

private lemma shift₁_naturality_left {X X' : DerivedCategory D} (f : X ⟶ X')
    (Y : DerivedCategory D) (n : ℤ) :
    f⟦n⟧' ▷ Y ≫ shift₁ X' Y n = shift₁ X Y n ≫ (f ▷ Y)⟦n⟧' :=
  NatTrans.naturality_app (shift₁NatTrans n) Y f

private lemma shift₁_naturality_right (X : DerivedCategory D) {Y Y' : DerivedCategory D}
    (g : Y ⟶ Y') (n : ℤ) :
    X⟦n⟧ ◁ g ≫ shift₁ X Y' n = shift₁ X Y n ≫ (X ◁ g)⟦n⟧' :=
  NatTrans.app_naturality (shift₁NatTrans n) X g

private lemma shift₁_naturality {X X' Y Y' : DerivedCategory D} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℤ) : (f⟦n⟧' ⊗ₘ g) ≫ shift₁ X' Y' n = shift₁ X Y n ≫ (f ⊗ₘ g)⟦n⟧' := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, shift₁_naturality_right,
    reassoc_of% shift₁_naturality_left f, ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]

private lemma shift₁_comp_μ (K M : CochainComplex D ℤ) (n : ℤ) :
    shift₁ (Q.obj K) (Q.obj M) n ≫ (LaxMonoidal.μ Q K M)⟦n⟧' =
      (Q.commShiftIso n).inv.app K ▷ Q.obj M ≫ LaxMonoidal.μ Q (K⟦n⟧) M ≫
        Q.map (CochainComplex.mapBifunctorShift₁Iso K M
          (MonoidalCategory.curriedTensor D) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ M) := by
  have h := derivedTensorShift₁Iso_hom_app_app_comp_counit K M n
  simp only [← derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q, Functor.map_comp,
    Category.assoc] at h
  rw [← cancel_epi (((θ).hom.app ((Q.obj K)⟦n⟧)).app (Q.obj M)), hom_comp_shift₁_assoc, h,
    MonoidalCategory.map_app_eq_of_isoCurriedTensor θ]
  simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc, Functor.comp_obj]

private lemma shift₁_associator_of_isKFlat (K M N : CochainComplex D ℤ) (n : ℤ)
    [K.IsKFlat] [M.IsKFlat] :
    shift₁ (Q.obj K) (Q.obj M) n ▷ Q.obj N ≫ shift₁ (Q.obj K ⊗ Q.obj M) (Q.obj N) n ≫
        (α_ (Q.obj K) (Q.obj M) (Q.obj N)).hom⟦n⟧' =
      (α_ ((Q.obj K)⟦n⟧) (Q.obj M) (Q.obj N)).hom ≫ shift₁ (Q.obj K) (Q.obj M ⊗ Q.obj N) n := by
  have hα := congrArg (shiftFunctor (DerivedCategory D) n).map
    (LaxMonoidal.associativity Q K M N)
  have hS := congrArg Q.map (CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator K M N n)
  have h₁ := congrArg (· ▷ Q.obj N) (shift₁_comp_μ K M n)
  have h₂ := shift₁_naturality_left (LaxMonoidal.μ Q K M) (Q.obj N) n
  have h₃ := shift₁_naturality_right (Q.obj K) (LaxMonoidal.μ Q M N) n
  have h₄ := (Q.commShiftIso n).hom.naturality (α_ K M N).hom
  rw [← cancel_mono ((Q.obj K ◁ LaxMonoidal.μ Q M N ≫ LaxMonoidal.μ Q K (M ⊗ N))⟦n⟧')]
  simp only [Functor.map_comp, Functor.comp_map, MonoidalCategory.comp_whiskerRight,
    Category.assoc] at hα hS h₁ h₄ ⊢
  -- Evaluate both sides on complexes, where the comparison of shifts is that of total complexes.
  rw [← hα, ← reassoc_of% h₂, reassoc_of% h₁, reassoc_of% shift₁_comp_μ (K ⊗ M) N n, ← h₄,
    ← reassoc_of% h₃, shift₁_comp_μ K (M ⊗ N) n, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.associator_naturality_left_assoc]
  simp only [Functor.comp_obj]
  rw [← LaxMonoidal.associativity_assoc, ← reassoc_of% hS,
    ← MonoidalCategory.comp_whiskerRight_assoc ((Q.commShiftIso n).hom.app (K ⊗ M)),
    Iso.hom_inv_id_app, MonoidalCategory.id_whiskerRight, Category.id_comp]
  -- `K⟦n⟧ ⊗ M` is by definition the total complex on which `mapBifunctorShift₁Iso` is defined.
  exact congrArg (_ ≫ _ ≫ ·) (LaxMonoidal.μ_natural_left_assoc (F := Q) (X := K⟦n⟧ ⊗ M)
    (Y := (K ⊗ M)⟦n⟧) (CochainComplex.mapBifunctorShift₁Iso K M
      (MonoidalCategory.curriedTensor D) n).hom N _)

@[reassoc]
private lemma shift₁_associator (X Y Z : DerivedCategory D) (n : ℤ) :
    shift₁ X Y n ▷ Z ≫ shift₁ (X ⊗ Y) Z n ≫ (α_ X Y Z).hom⟦n⟧' =
      (α_ (X⟦n⟧) Y Z).hom ≫ shift₁ X (Y ⊗ Z) n := by
  obtain ⟨K, _, ⟨i⟩⟩ := exists_isKFlat_Q_obj_iso X
  obtain ⟨M, _, ⟨j⟩⟩ := exists_isKFlat_Q_obj_iso Y
  obtain ⟨N, _, ⟨k⟩⟩ := exists_isKFlat_Q_obj_iso Z
  rw [← cancel_epi ((i.hom⟦n⟧' ⊗ₘ j.hom) ⊗ₘ k.hom), MonoidalCategory.associator_naturality_assoc,
    shift₁_naturality i.hom (j.hom ⊗ₘ k.hom) n,
    MonoidalCategory.tensorHom_comp_whiskerRight_assoc, shift₁_naturality,
    ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc, reassoc_of% shift₁_naturality,
    ← Functor.map_comp, MonoidalCategory.associator_naturality, Functor.map_comp,
    reassoc_of% shift₁_associator_of_isKFlat K M N n]

/-- The isomorphisms `X ⊗ᴸ Y⟦n⟧ ⟶ (X ⊗ᴸ Y)⟦n⟧`, transported along
`derivedTensorIsoCurriedTensor`. -/
private def shift₂NatTrans (n : ℤ) :
    MonoidalCategory.curriedTensor (DerivedCategory D) ⋙
        (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory D) n) ⟶
      MonoidalCategory.curriedTensor (DerivedCategory D) ⋙
        (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory D) n) :=
  whiskerRight (θ).inv _ ≫ (derivedTensorShift₂Iso D n).hom ≫ whiskerRight (θ).hom _

/-- The isomorphism `X ⊗ᴸ Y⟦n⟧ ⟶ (X ⊗ᴸ Y)⟦n⟧`, for the tensor product of the derived category. -/
private def shift₂ (X Y : DerivedCategory D) (n : ℤ) : X ⊗ Y⟦n⟧ ⟶ (X ⊗ Y)⟦n⟧ :=
  ((shift₂NatTrans n).app X).app Y

@[reassoc]
private lemma hom_comp_shift₂ (X Y : DerivedCategory D) (n : ℤ) :
    ((θ).hom.app X).app (Y⟦n⟧) ≫ shift₂ X Y n =
      ((derivedTensorShift₂Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  simp [shift₂, shift₂NatTrans]

private lemma shift₂_naturality_right (X : DerivedCategory D) {Y Y' : DerivedCategory D}
    (g : Y ⟶ Y') (n : ℤ) :
    X ◁ g⟦n⟧' ≫ shift₂ X Y' n = shift₂ X Y n ≫ (X ◁ g)⟦n⟧' :=
  NatTrans.app_naturality (shift₂NatTrans n) X g

private lemma shift₂_naturality_left {X X' : DerivedCategory D} (f : X ⟶ X')
    (Y : DerivedCategory D) (n : ℤ) :
    f ▷ Y⟦n⟧ ≫ shift₂ X' Y n = shift₂ X Y n ≫ (f ▷ Y)⟦n⟧' :=
  NatTrans.naturality_app (shift₂NatTrans n) Y f

@[reassoc]
private lemma shift₂_comp_braiding (X Y : DerivedCategory D) (n : ℤ) :
    shift₂ X Y n ≫ (β_ X Y).hom⟦n⟧' = (β_ X (Y⟦n⟧)).hom ≫ shift₁ Y X n := by
  rw [← cancel_epi (((θ).hom.app X).app (Y⟦n⟧)), hom_comp_shift₂_assoc, ← Functor.map_comp,
    derivedTensorIsoCurriedTensor_braiding, Functor.map_comp,
    derivedTensorShift₂Iso_hom_app_app_comp_braiding_assoc,
    derivedTensorIsoCurriedTensor_braiding_assoc, hom_comp_shift₁]

@[reassoc]
private lemma shift₂_whiskerRight_associator (X Y Z : DerivedCategory D) (n : ℤ) :
    shift₂ X Y n ▷ Z ≫ shift₁ (X ⊗ Y) Z n ≫ (α_ X Y Z).hom⟦n⟧' =
      (α_ X (Y⟦n⟧) Z).hom ≫ X ◁ shift₁ Y Z n ≫ shift₂ X (Y ⊗ Z) n := by
  have hex := congrArg (shiftFunctor (DerivedCategory D) n).map
    (BraidedCategory.hexagon_forward X Y Z)
  have hβ := congrArg (· ▷ Z) (shift₂_comp_braiding X Y n)
  have hn : X ◁ shift₁ Y Z n ≫ (β_ X ((Y ⊗ Z)⟦n⟧)).hom =
      (β_ X (Y⟦n⟧ ⊗ Z)).hom ≫ shift₁ Y Z n ▷ X := BraidedCategory.braiding_naturality_right _ _
  simp only [Functor.map_comp, MonoidalCategory.comp_whiskerRight] at hex hβ
  -- Move `X` past `Y ⊗ Z`, which reduces to a shift of the first factor.
  rw [← cancel_mono ((β_ X (Y ⊗ Z)).hom⟦n⟧' ≫ (α_ Y Z X).hom⟦n⟧')]
  simp only [Category.assoc]
  rw [hex, ← reassoc_of% shift₁_naturality_left (β_ X Y).hom Z n, reassoc_of% hβ,
    shift₁_associator_assoc,
    shift₂_comp_braiding_assoc,
    reassoc_of% hn,
    shift₁_associator, BraidedCategory.hexagon_forward_assoc,
    shift₁_naturality_right]

private lemma shift₂_associator (X Y Z : DerivedCategory D) (n : ℤ) :
    shift₂ (X ⊗ Y) Z n ≫ (α_ X Y Z).hom⟦n⟧' =
      (α_ X Y (Z⟦n⟧)).hom ≫ X ◁ shift₂ Y Z n ≫ shift₂ X (Y ⊗ Z) n := by
  have hex := congrArg (shiftFunctor (DerivedCategory D) n).map
    (BraidedCategory.hexagon_reverse X Y Z)
  have hβ := congrArg (X ◁ ·) (shift₂_comp_braiding Y Z n)
  have hβ' := congrArg (· ▷ Y) (shift₂_comp_braiding X Z n)
  simp only [Functor.map_comp, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp] at hex hβ hβ'
  have h₁ : (α_ (Z⟦n⟧) X Y).inv ≫ shift₁ Z X n ▷ Y ≫ shift₁ (Z ⊗ X) Y n =
      shift₁ Z (X ⊗ Y) n ≫ (α_ Z X Y).inv⟦n⟧' := by
    rw [Iso.inv_comp_eq, ← shift₁_associator_assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    simp
  have h₂ : X ◁ shift₁ Z Y n ≫ shift₂ X (Z ⊗ Y) n ≫ (α_ X Z Y).inv⟦n⟧' =
      (α_ X (Z⟦n⟧) Y).inv ≫ shift₂ X Z n ▷ Y ≫ shift₁ (X ⊗ Z) Y n := by
    rw [Iso.eq_inv_comp, ← shift₂_whiskerRight_associator_assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    simp
  have h₃ : shift₂ (X ⊗ Y) Z n ≫ (α_ X Y Z).hom⟦n⟧' ≫ (X ◁ (β_ Y Z).hom)⟦n⟧' ≫
      (α_ X Z Y).inv⟦n⟧' ≫ ((β_ X Z).hom ▷ Y)⟦n⟧' =
      (β_ (X ⊗ Y) (Z⟦n⟧)).hom ≫ shift₁ Z (X ⊗ Y) n ≫ (α_ Z X Y).inv⟦n⟧' := by
    rw [← hex, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, shift₂_comp_braiding_assoc]
  -- Move `Z` past `X ⊗ Y`, which reduces to shifts of the first and second factors.
  rw [← cancel_mono ((X ◁ (β_ Y Z).hom)⟦n⟧' ≫ (α_ X Z Y).inv⟦n⟧' ≫ ((β_ X Z).hom ▷ Y)⟦n⟧'),
    ← cancel_epi (α_ X Y (Z⟦n⟧)).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h₃, ← reassoc_of% shift₂_naturality_right X (β_ Y Z).hom n, reassoc_of% hβ, reassoc_of% h₂,
    ← shift₁_naturality_left, reassoc_of% hβ', ← BraidedCategory.hexagon_reverse_assoc, h₁]

/-! ### Shifts and the associator of the derived tensor product -/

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
      ((θ).hom.app A).app Z ≫ (f ≫ (((θ).hom.app X).app Y)⟦n⟧') ▷ Z ≫ shift₁ (X ⊗ Y) Z n ≫
        (α_ X Y Z).hom⟦n⟧' := by
  rw [map_associator_comp, ← hom_comp_shift₁_assoc, ← reassoc_of% shift₁_naturality_left,
    MonoidalCategory.map_app_eq_of_isoCurriedTensor θ, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc, MonoidalCategory.curriedTensor_obj_obj]

private lemma obj_map_shift₂_comp {A X Y Z : DerivedCategory D} {n : ℤ}
    (g : A ⟶ (((derivedTensor D).obj Y).obj Z)⟦n⟧) :
    ((derivedTensor D).obj X).map g ≫
        ((derivedTensorShift₂Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) ≫
          (((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z))⟦n⟧' ≫
            (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      ((θ).hom.app X).app A ≫ X ◁ (g ≫ (((θ).hom.app Y).app Z)⟦n⟧') ≫ shift₂ X (Y ⊗ Z) n := by
  rw [← hom_comp_shift₂_assoc, ← shift₂_naturality_right,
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
    ← hom_comp_shift₁, MonoidalCategory.comp_whiskerRight,
    Category.assoc, shift₁_associator, ← hom_comp_shift₁_assoc, ← shift₁_naturality_right,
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
    obj_map_shift₂_comp, ← hom_comp_shift₂,
    ← hom_comp_shift₁, MonoidalCategory.comp_whiskerRight, Category.assoc,
    shift₂_whiskerRight_associator, MonoidalCategory.whiskerLeft_comp, Category.assoc,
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
  rw [obj_map_shift₂_comp, ← hom_comp_shift₂, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_comp_hom_assoc, map_associator_comp,
    ← hom_comp_shift₂_assoc, ← reassoc_of% shift₂_naturality_left]
  simp only [MonoidalCategory.curriedTensor_obj_obj, shift₂_associator]

end TauCeti
