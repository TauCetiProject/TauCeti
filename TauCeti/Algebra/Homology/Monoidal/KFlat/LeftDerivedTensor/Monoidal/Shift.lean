/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
public import TauCeti.CategoryTheory.Monoidal.Braided.Shift
import TauCeti.CategoryTheory.Monoidal.TensorBifunctor

/-!
# Shifts in the monoidal derived category

The tensor product of the monoidal category `DerivedCategory D` is isomorphic to the derived tensor
product by `TauCeti.derivedTensorIsoCurriedTensor`. Along this isomorphism the commutation of the
derived tensor product with the shifts in both variables, `TauCeti.derivedTensorCommShift₂Int`,
passes to the tensor product of `DerivedCategory D`.

These isomorphisms are compatible with the associator and the braiding
(`DerivedCategory.isCompatibleWithShift`). For the associator this is proved on K-flat complexes,
where it is `CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator`.

## Main results

* `DerivedCategory.curriedTensorCommShift₂Int`: the tensor product of the derived category commutes
  with the shifts in both variables, with the signed interchange law.
* `TauCeti.derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight` and
  `TauCeti.derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft`: the comparison isomorphisms
  correspond to `TauCeti.derivedTensorShift₁Iso` and `TauCeti.derivedTensorShift₂Iso`.
* `DerivedCategory.isCompatibleWithShift`: the associator and the braiding of the derived category
  are compatible with the shifts.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor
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
    ((θ).hom.app (X⟦n⟧)).app Y ≫ ((tensorRight Y).commShiftIso n).hom.app X =
      ((derivedTensorShift₁Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_flipApp (τ := (θ).hom) (h := .int) Y
  simpa [commShiftIso_derivedTensor_flip_obj] using
    (NatTrans.shift_app_comm ((θ).hom.flipApp Y) n X).symm

/-- The isomorphism `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧` of the derived category corresponds to
`TauCeti.derivedTensorShift₂Iso`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft (X Y : DerivedCategory D)
    (n : ℤ) :
    ((θ).hom.app X).app (Y⟦n⟧) ≫ ((tensorLeft X).commShiftIso n).hom.app Y =
      ((derivedTensorShift₂Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_app (τ := (θ).hom) (h := .int) X
  simpa [commShiftIso_derivedTensor_obj] using
    (NatTrans.shift_app_comm ((θ).hom.app X) n Y).symm

private lemma shift₁_comp_μ (K M : CochainComplex D ℤ) (n : ℤ) :
    ((tensorRight (Q.obj M)).commShiftIso n).hom.app (Q.obj K) ≫ (LaxMonoidal.μ Q K M)⟦n⟧' =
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
    ((tensorRight (Q.obj M)).commShiftIso n).hom.app (Q.obj K) ▷ Q.obj N ≫
      ((tensorRight (Q.obj N)).commShiftIso n).hom.app (Q.obj K ⊗ Q.obj M) ≫
        (α_ (Q.obj K) (Q.obj M) (Q.obj N)).hom⟦n⟧' =
      (α_ ((Q.obj K)⟦n⟧) (Q.obj M) (Q.obj N)).hom ≫
        ((tensorRight (Q.obj M ⊗ Q.obj N)).commShiftIso n).hom.app (Q.obj K) := by
  have hα := congrArg (shiftFunctor (DerivedCategory D) n).map
    (LaxMonoidal.associativity Q K M N)
  have hS := congrArg Q.map (CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator K M N n)
  have h₁ := congrArg (· ▷ Q.obj N) (shift₁_comp_μ K M n)
  have h₂ := MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft (Q.obj K)
    (LaxMonoidal.μ Q M N) n
  have h₄ := (Q.commShiftIso n).hom.naturality (α_ K M N).hom
  rw [← cancel_mono ((Q.obj K ◁ LaxMonoidal.μ Q M N ≫ LaxMonoidal.μ Q K (M ⊗ N))⟦n⟧')]
  simp only [Functor.map_comp, Functor.comp_map, MonoidalCategory.comp_whiskerRight,
    Category.assoc] at hα hS h₁ h₄ ⊢
  -- Evaluate both sides on complexes, where the comparison of shifts is that of total complexes.
  rw [← hα, MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight_assoc,
    reassoc_of% h₁, reassoc_of% shift₁_comp_μ (K ⊗ M) N n, ← h₄,
    reassoc_of% h₂, shift₁_comp_μ K (M ⊗ N) n, MonoidalCategory.whisker_exchange_assoc,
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
    ((tensorRight Y).commShiftIso n).hom.app X ▷ Z ≫
        ((tensorRight Z).commShiftIso n).hom.app (X ⊗ Y) ≫ (α_ X Y Z).hom⟦n⟧' =
      (α_ (X⟦n⟧) Y Z).hom ≫ ((tensorRight (Y ⊗ Z)).commShiftIso n).hom.app X := by
  obtain ⟨K, _, ⟨i⟩⟩ := exists_isKFlat_Q_obj_iso X
  obtain ⟨M, _, ⟨j⟩⟩ := exists_isKFlat_Q_obj_iso Y
  obtain ⟨N, _, ⟨k⟩⟩ := exists_isKFlat_Q_obj_iso Z
  rw [← cancel_epi ((i.hom⟦n⟧' ⊗ₘ j.hom) ⊗ₘ k.hom), MonoidalCategory.associator_naturality_assoc,
    ← MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom i.hom
      (j.hom ⊗ₘ k.hom) n,
    MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
    ← MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom i.hom j.hom n,
    ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc,
    ← MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom_assoc,
    ← Functor.map_comp, MonoidalCategory.associator_naturality, Functor.map_comp]
  simp only [Functor.flip_obj_obj, MonoidalCategory.curriedTensor_obj_obj]
  rw [reassoc_of% shift₁_associator_of_isKFlat K M N n]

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

end TauCeti
