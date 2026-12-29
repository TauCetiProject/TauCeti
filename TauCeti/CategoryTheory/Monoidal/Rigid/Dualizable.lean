/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.CommShift
public import TauCeti.CategoryTheory.Monoidal.Closed.Dualizable
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.NatTrans.IsoLocus
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.Retract
import TauCeti.CategoryTheory.Monoidal.Shift

/-!
# The class of dualizable objects

Let `C` be a monoidal category, not necessarily rigid. The objects of `C` that have a left dual form
a class `TauCeti.IsLeftDualizable` of objects. It contains the unit and all invertible objects, and
it is closed under isomorphisms and tensor products. If `C` is closed, or if idempotents split in
`C`, it is also closed under retracts. If `C` has shifts by a group that commute with the functors
`- ⊗ Y`, it is also closed under the shifts.

If `C` is braided, then an object has a left dual if and only if it has a right dual, and the dual
is again dualizable. So the full subcategory of the dualizable objects is a rigid category.

In a closed monoidal category `C`, the candidate for a left dual of `X` is the internal hom
`[X, 𝟙_ C]`, and `X` has a left dual if and only if the dual-tensor comparison
`[X, 𝟙_ C] ⊗ Z ⟶ [X, Z]` is an isomorphism for all `Z`. This is why we use left duals.

## Main declarations

* `TauCeti.IsLeftDualizable`: the class of the objects that have a left dual.
* `TauCeti.isLeftDualizable_iff_nonempty_hasRightDual`: in a braided category, an object has a left
  dual if and only if it has a right dual.
* `TauCeti.isLeftDualizable_iff_forall_isIso_dualTensorIhom_app`: the characterization by the
  dual-tensor comparison.
* `TauCeti.isStableUnderRetracts_isLeftDualizable_of_monoidalClosed` and
  `TauCeti.isStableUnderRetracts_isLeftDualizable_of_isIdempotentComplete`: retracts of dualizable
  objects are dualizable.
* `TauCeti.isStableUnderShift_isLeftDualizable`: shifts of dualizable objects are dualizable.
* `TauCeti.IsLeftDualizable.rigidCategory`: in a braided category, the dualizable objects form a
  rigid category.

## References

* M. Hovey, J. H. Palmieri and N. P. Strickland, *Axiomatic stable homotopy theory*,
  Mem. Amer. Math. Soc. 128 (1997), no. 610, Definition 1.1.2 and Appendix A.2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The class of the objects of a monoidal category that have a left dual. In a braided category
these are also the objects that have a right dual, by
`TauCeti.isLeftDualizable_iff_nonempty_hasRightDual`. -/
def IsLeftDualizable : ObjectProperty C := fun X ↦ Nonempty (HasLeftDual X)

lemma isLeftDualizable_iff {X : C} : IsLeftDualizable X ↔ Nonempty (HasLeftDual X) := .rfl

lemma isLeftDualizable_iff_exists_exactPairing {X : C} :
    IsLeftDualizable X ↔ ∃ Y, Nonempty (ExactPairing Y X) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.leftDual, ⟨h.exact⟩⟩, fun ⟨Y, ⟨_⟩⟩ ↦ ⟨⟨Y⟩⟩⟩

/-- An object with a chosen left dual is dualizable. -/
lemma IsLeftDualizable.of_hasLeftDual (X : C) [h : HasLeftDual X] : IsLeftDualizable X := ⟨h⟩

/-- The second object of an exact pairing is dualizable. -/
lemma IsLeftDualizable.of_exactPairing (X Y : C) [ExactPairing X Y] : IsLeftDualizable Y :=
  ⟨⟨X⟩⟩

/-- Invertible objects are dualizable. -/
lemma IsLeftDualizable.of_isInvertible (X : C) [IsInvertible X] : IsLeftDualizable X :=
  IsInvertible.nonempty_hasLeftDual X

instance : (IsLeftDualizable (C := C)).IsClosedUnderIsomorphisms where
  of_iso {_ Y} e := fun ⟨h⟩ ↦
    ⟨@HasLeftDual.mk _ _ _ Y h.leftDual (exactPairingCongrRight e.symm)⟩

/-- The class of dualizable objects contains the unit and is closed under tensor products. -/
instance : (IsLeftDualizable (C := C)).IsMonoidal where
  prop_unit := .of_hasLeftDual _
  prop_tensor _ _ := fun ⟨_⟩ ⟨_⟩ ↦ ⟨hasLeftDualTensor⟩

/-- In a category where idempotents split, retracts of dualizable objects are dualizable. -/
instance isStableUnderRetracts_isLeftDualizable_of_isIdempotentComplete [IsIdempotentComplete C] :
    (IsLeftDualizable (C := C)).IsStableUnderRetracts where
  of_retract r := fun ⟨h⟩ ↦ h.exact.nonempty_hasLeftDual_of_retract r

/-- If the functors `- ⊗ Y` commute with the shifts by a group, then the shifts of a dualizable
object are dualizable. -/
instance isStableUnderShift_isLeftDualizable {A : Type*} [AddGroup A] [HasShift C A]
    [∀ Y : C, (tensorRight Y).CommShift A] : (IsLeftDualizable (C := C)).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun X hX ↦
    -- The shift of `X` is the tensor product of the shift of the unit with `X`.
    IsLeftDualizable.prop_of_iso (((tensorRight X).commShiftIso a).app (𝟙_ C) ≪≫
      (shiftFunctor C a).mapIso (λ_ X))
        (ObjectProperty.prop_tensor (IsLeftDualizable.of_isInvertible ((𝟙_ C)⟦a⟧)) hX)⟩

/-! ### Closed monoidal categories -/

/-- **Dualizable objects of a closed monoidal category.** An object `X` has a left dual if and only
if the dual-tensor comparison `[X, 𝟙_ C] ⊗ Z ⟶ [X, Z]` is an isomorphism for each object `Z`. By
`TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app` it is enough that this holds for
`Z = X`. -/
theorem isLeftDualizable_iff_forall_isIso_dualTensorIhom_app {X : C} [Closed X] :
    IsLeftDualizable X ↔ ∀ Z, IsIso ((dualTensorIhom X).app Z) :=
  ⟨fun ⟨_⟩ _ ↦ inferInstance, fun h ↦ nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app.2 (h X)⟩

/-- An object `X` of a closed monoidal category has a left dual if and only if, for each `Z`, it
lies in the isomorphism locus of the natural transformation `[-, 𝟙_ C] ⊗ Z ⟶ [-, Z]`. So closure
properties of isomorphism loci give closure properties of the class of dualizable objects. -/
theorem isLeftDualizable_iff_forall_isoLocus_dualTensorIhomFlip [MonoidalClosed C] {X : C} :
    IsLeftDualizable X ↔ ∀ Z, NatTrans.isoLocus (dualTensorIhomFlip Z) (op X) := by
  simp only [NatTrans.isoLocus_iff, dualTensorIhomFlip_app]
  exact isLeftDualizable_iff_forall_isIso_dualTensorIhom_app

/-- In a closed monoidal category, retracts of dualizable objects are dualizable. Idempotents need
not split. -/
instance isStableUnderRetracts_isLeftDualizable_of_monoidalClosed [MonoidalClosed C] :
    (IsLeftDualizable (C := C)).IsStableUnderRetracts where
  of_retract r hY := isLeftDualizable_iff_forall_isoLocus_dualTensorIhomFlip.2 fun Z ↦
    ObjectProperty.prop_of_retract _ r.op
      (isLeftDualizable_iff_forall_isoLocus_dualTensorIhomFlip.1 hY Z)

/-! ### Braided categories -/

section Braided

variable [BraidedCategory C]

/-- In a braided category, an object has a left dual if and only if it has a right dual. -/
theorem isLeftDualizable_iff_nonempty_hasRightDual {X : C} :
    IsLeftDualizable X ↔ Nonempty (HasRightDual X) :=
  ⟨fun ⟨_⟩ ↦ ⟨BraidedCategory.hasRightDualOfHasLeftDual⟩,
    fun ⟨_⟩ ↦ ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩⟩

/-- In a braided category, both objects of an exact pairing are dualizable. This is the first one;
the second one is `TauCeti.IsLeftDualizable.of_exactPairing`. -/
lemma IsLeftDualizable.of_exactPairing_left (X Y : C) [ExactPairing X Y] : IsLeftDualizable X :=
  isLeftDualizable_iff_nonempty_hasRightDual.2 ⟨⟨Y⟩⟩

/-- **The dualizable objects of a braided category form a rigid category.** The duals are chosen
among the duals in `C`. -/
noncomputable instance IsLeftDualizable.rigidCategory :
    RigidCategory (IsLeftDualizable (C := C)).FullSubcategory where
  toRightRigidCategory := ObjectProperty.rightRigidCategoryOfExists fun X hX ↦ by
    obtain ⟨_⟩ := isLeftDualizable_iff_nonempty_hasRightDual.1 hX
    exact ⟨Xᘁ, .of_exactPairing X _, ⟨inferInstance⟩⟩
  toLeftRigidCategory := ObjectProperty.leftRigidCategoryOfExists fun X hX ↦ by
    obtain ⟨_⟩ := isLeftDualizable_iff.1 hX
    exact ⟨HasLeftDual.leftDual X, .of_exactPairing_left _ X, ⟨inferInstance⟩⟩

end Braided

end TauCeti
