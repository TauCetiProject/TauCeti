/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
public import TauCeti.CategoryTheory.Monoidal.Braided.Shift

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
`CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator`. The proofs take place in the monoidal
category `DerivedCategory D`, whose tensor product is isomorphic to the derived tensor product by
`TauCeti.derivedTensorIsoCurriedTensor`. Along this isomorphism the tensor product of
`DerivedCategory D` commutes with the shifts in both variables
(`DerivedCategory.curriedTensorCommShift₂Int`), compatibly with the braided monoidal structure
(`DerivedCategory.isCompatibleWithShift`). The other two cases hold in every braided monoidal
category with this structure.

## Main results

* `DerivedCategory.curriedTensorCommShift₂Int`: the tensor product of the derived category commutes
  with the shifts in both variables, with the signed interchange law.
* `DerivedCategory.isCompatibleWithShift`: the associator and the braiding of the derived category
  are compatible with the shifts.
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

/-- The tensor product of the derived category commutes with the shifts in both variables, with the
sign `(-1) ^ (m * n)` for the interchange of the shifts by `m` and `n`. This is
`TauCeti.derivedTensorCommShift₂Int`, transported along
`TauCeti.derivedTensorIsoCurriedTensor`. -/
instance _root_.DerivedCategory.curriedTensorCommShift₂Int :
    (MonoidalCategory.curriedTensor (DerivedCategory D)).CommShift₂Int :=
  .ofIso θ .int

/-- The isomorphism between the derived tensor product and the tensor product of the derived
category is compatible with the shifts in both variables. -/
instance commShift₂_derivedTensorIsoCurriedTensor_hom : NatTrans.CommShift₂ (θ).hom .int :=
  CommShift₂.ofIso_compatibility _ _

/-- The isomorphism `X⟦n⟧ ⊗ Y ≅ (X ⊗ Y)⟦n⟧` of the derived category corresponds to
`TauCeti.derivedTensorShift₁Iso`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight (X Y : DerivedCategory D)
    (n : ℤ) :
    ((θ).hom.app (X⟦n⟧)).app Y ≫ ((MonoidalCategory.tensorRight Y).commShiftIso n).hom.app X =
      ((derivedTensorShift₁Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_flipApp (τ := (θ).hom) (h := .int) Y
  simpa [commShiftIso_derivedTensor_flip_obj] using
    (NatTrans.shift_app_comm ((θ).hom.flipApp Y) n X).symm

/-- The isomorphism `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧` of the derived category corresponds to
`TauCeti.derivedTensorShift₂Iso`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft (X Y : DerivedCategory D)
    (n : ℤ) :
    ((θ).hom.app X).app (Y⟦n⟧) ≫ ((MonoidalCategory.tensorLeft X).commShiftIso n).hom.app Y =
      ((derivedTensorShift₂Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_app (τ := (θ).hom) (h := .int) X
  simpa [commShiftIso_derivedTensor_obj] using
    (NatTrans.shift_app_comm ((θ).hom.app X) n Y).symm

/-- The isomorphism `X⟦n⟧ ⊗ Y ⟶ (X ⊗ Y)⟦n⟧`, for the tensor product of the derived category. -/
private abbrev shift₁ (X Y : DerivedCategory D) (n : ℤ) : X⟦n⟧ ⊗ Y ⟶ (X ⊗ Y)⟦n⟧ :=
  ((MonoidalCategory.tensorRight Y).commShiftIso n).hom.app X

private lemma shift₁_naturality {X X' Y Y' : DerivedCategory D} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℤ) : (f⟦n⟧' ⊗ₘ g) ≫ shift₁ X' Y' n = shift₁ X Y n ≫ (f ⊗ₘ g)⟦n⟧' :=
  (MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom f g n).symm

private lemma shift₁_naturality_left {X X' : DerivedCategory D} (f : X ⟶ X')
    (Y : DerivedCategory D) (n : ℤ) :
    f⟦n⟧' ▷ Y ≫ shift₁ X' Y n = shift₁ X Y n ≫ (f ▷ Y)⟦n⟧' :=
  (MonoidalCategory.tensorRight Y).commShiftIso_hom_naturality f n

private lemma shift₁_naturality_right (X : DerivedCategory D) {Y Y' : DerivedCategory D}
    (g : Y ⟶ Y') (n : ℤ) :
    X⟦n⟧ ◁ g ≫ shift₁ X Y' n = shift₁ X Y n ≫ (X ◁ g)⟦n⟧' := by
  simpa using shift₁_naturality (𝟙 X) g n

private lemma shift₁_comp_μ (K M : CochainComplex D ℤ) (n : ℤ) :
    shift₁ (Q.obj K) (Q.obj M) n ≫ (LaxMonoidal.μ Q K M)⟦n⟧' =
      (Q.commShiftIso n).inv.app K ▷ Q.obj M ≫ LaxMonoidal.μ Q (K⟦n⟧) M ≫
        Q.map (CochainComplex.mapBifunctorShift₁Iso K M
          (MonoidalCategory.curriedTensor D) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ M) := by
  have h := derivedTensorShift₁Iso_hom_app_app_comp_counit K M n
  simp only [← derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q, Functor.map_comp,
    Category.assoc] at h
  rw [← cancel_epi (((θ).hom.app ((Q.obj K)⟦n⟧)).app (Q.obj M)),
    derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight_assoc, h,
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

/-- The braided monoidal structure of the derived category is compatible with the shifts. -/
instance _root_.DerivedCategory.isCompatibleWithShift :
    BraidedCategory.IsCompatibleWithShift (DerivedCategory D) ℤ where
  commShiftIso_tensorRight_associator := shift₁_associator
  commShiftIso_tensorLeft_braiding X Y n := by
    rw [← cancel_epi (((θ).hom.app X).app (Y⟦n⟧)),
      derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft_assoc, ← Functor.map_comp,
      derivedTensorIsoCurriedTensor_braiding, Functor.map_comp,
      derivedTensorShift₂Iso_hom_app_app_comp_braiding_assoc,
      derivedTensorIsoCurriedTensor_braiding_assoc,
      derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight]

/-- The isomorphism `X ⊗ Y⟦n⟧ ⟶ (X ⊗ Y)⟦n⟧`, for the tensor product of the derived category. -/
private abbrev shift₂ (X Y : DerivedCategory D) (n : ℤ) : X ⊗ Y⟦n⟧ ⟶ (X ⊗ Y)⟦n⟧ :=
  ((MonoidalCategory.tensorLeft X).commShiftIso n).hom.app Y

private lemma shift₂_naturality_right (X : DerivedCategory D) {Y Y' : DerivedCategory D}
    (g : Y ⟶ Y') (n : ℤ) :
    X ◁ g⟦n⟧' ≫ shift₂ X Y' n = shift₂ X Y n ≫ (X ◁ g)⟦n⟧' :=
  (MonoidalCategory.tensorLeft X).commShiftIso_hom_naturality g n

private lemma shift₂_naturality_left {X X' : DerivedCategory D} (f : X ⟶ X')
    (Y : DerivedCategory D) (n : ℤ) :
    f ▷ Y⟦n⟧ ≫ shift₂ X' Y n = shift₂ X Y n ≫ (f ▷ Y)⟦n⟧' := by
  simpa using
    (MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom f (𝟙 Y) n).symm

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
  rw [map_associator_comp, ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight_assoc,
    ← reassoc_of% shift₁_naturality_left,
    MonoidalCategory.map_app_eq_of_isoCurriedTensor θ, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc, MonoidalCategory.curriedTensor_obj_obj]

private lemma obj_map_shift₂_comp {A X Y Z : DerivedCategory D} {n : ℤ}
    (g : A ⟶ (((derivedTensor D).obj Y).obj Z)⟦n⟧) :
    ((derivedTensor D).obj X).map g ≫
        ((derivedTensorShift₂Iso D n).hom.app X).app (((derivedTensor D).obj Y).obj Z) ≫
          (((θ).hom.app X).app (((derivedTensor D).obj Y).obj Z))⟦n⟧' ≫
            (X ◁ ((θ).hom.app Y).app Z)⟦n⟧' =
      ((θ).hom.app X).app A ≫ X ◁ (g ≫ (((θ).hom.app Y).app Z)⟦n⟧') ≫ shift₂ X (Y ⊗ Z) n := by
  rw [← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft_assoc, ← shift₂_naturality_right,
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
    MonoidalCategory.comp_whiskerRight, Category.assoc, shift₁_associator,
    ← derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight_assoc, ← shift₁_naturality_right,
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
    ← reassoc_of% shift₂_naturality_left]
  simp only [MonoidalCategory.curriedTensor_obj_obj,
    BraidedCategory.commShiftIso_tensorLeft_associator]

end TauCeti
