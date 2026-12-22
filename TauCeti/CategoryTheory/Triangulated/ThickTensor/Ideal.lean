/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Order.Filter.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorIdeal
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Thick tensor ideals

A thick tensor ideal is a triangulated class of objects closed under retracts and under
left tensoring by arbitrary objects. Intersections of thick tensor ideals are thick tensor
ideals, so any class of objects generates a smallest one. The unit generates the whole
category and the zero objects form the smallest thick tensor ideal when tensoring preserves
zero objects. Directed unions of thick tensor ideals, and limits of families of them along a filter,
are thick tensor ideals. Inverse images along monoidal triangle functors preserve thick tensor
ideals. In particular, `CategoryTheory.Functor.kernel` is a thick tensor ideal when left tensoring
in the target preserves zero morphisms. In a braided category, the ideal quotient of a thick tensor
ideal by an object is a thick tensor ideal.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Definition 1.2 and Notation 1.3.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A thick tensor ideal is a triangulated object property stable under retracts and under
left tensoring by arbitrary objects of the ambient category. -/
class IsThickTensorIdeal (P : ObjectProperty C) : Prop extends P.IsTriangulated,
    P.IsStableUnderRetracts, TensorLE (⊤ : ObjectProperty C) P P

variable (P : ObjectProperty C)

/-- Construct a thick tensor ideal from a triangulated and retract-stable property
that absorbs arbitrary left tensor factors. -/
lemma IsThickTensorIdeal.mk' [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h : ∀ X Y : C, P Y → P (X ⊗ Y)) : P.IsThickTensorIdeal where
  prop_tensor X Y _ hY := h X Y hY

instance {ι : Sort*} (Q : ι → ObjectProperty C) [∀ i, (Q i).IsThickTensorIdeal] :
    (⨅ i, Q i).IsThickTensorIdeal where
  exists_zero := ⟨0, isZero_zero C, by
    simp only [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (Q i).prop_zero⟩
  isStableUnderShiftBy a := ⟨fun X hX ↦ by
    rw [prop_shift_iff]
    simp only [iInf_apply, iInf_Prop_eq] at hX ⊢
    exact fun i ↦ (Q i).le_shift a X (hX i)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ (Q i).ext_of_isTriangulatedClosed₂ T hT (h₁ i) (h₃ i)
  prop_tensor X Y _ hY := by
    simp only [iInf_apply, iInf_Prop_eq] at hY ⊢
    exact fun i ↦ prop_tensor_of_tensorLE_top X (hY i)

/-- The union of a nonempty directed family of thick tensor ideals is a thick tensor ideal. -/
lemma isThickTensorIdeal_sSup {c : Set (ObjectProperty C)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : ∀ Q ∈ c, Q.IsThickTensorIdeal) :
    (sSup c).IsThickTensorIdeal := by
  have mem (X : C) : sSup c X ↔ ∃ Q ∈ c, Q X := by simp [sSup_apply]
  have : (sSup c).IsStableUnderRetracts := ⟨fun r hY ↦ by
    obtain ⟨Q, hQ, hY⟩ := (mem _).mp hY
    have := h Q hQ
    exact (mem _).mpr ⟨Q, hQ, Q.prop_of_retract r hY⟩⟩
  have : (sSup c).IsTriangulated :=
    { exists_zero := by
        obtain ⟨Q, hQ⟩ := hc
        have := h Q hQ
        obtain ⟨Z, hZ, hZQ⟩ := Q.exists_prop_of_containsZero
        exact ⟨Z, hZ, (mem _).mpr ⟨Q, hQ, hZQ⟩⟩
      isStableUnderShiftBy := fun a ↦ ⟨fun X hX ↦ by
        obtain ⟨Q, hQ, hX⟩ := (mem _).mp hX
        have := h Q hQ
        exact (mem _).mpr ⟨Q, hQ, Q.le_shift a X hX⟩⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
        obtain ⟨Q₁, hQ₁, h₁⟩ := (mem _).mp h₁
        obtain ⟨Q₃, hQ₃, h₃⟩ := (mem _).mp h₃
        obtain ⟨Q, hQ, le₁, le₃⟩ := hdir Q₁ hQ₁ Q₃ hQ₃
        have := h Q hQ
        exact (mem _).mpr ⟨Q, hQ, Q.ext_of_isTriangulatedClosed₂ T hT (le₁ _ h₁) (le₃ _ h₃)⟩ }
  refine .mk' _ fun X Y hY ↦ ?_
  obtain ⟨Q, hQ, hY⟩ := (mem _).mp hY
  have := h Q hQ
  exact (mem _).mpr ⟨Q, hQ, prop_tensor_of_tensorLE_top X hY⟩

/-- For a family of thick tensor ideals and a filter on the index type, the objects that belong to
eventually all members of the family form a thick tensor ideal. -/
lemma isThickTensorIdeal_eventually {ι : Type*} (Q : ι → ObjectProperty C) (F : Filter ι)
    [∀ i, (Q i).IsThickTensorIdeal] :
    IsThickTensorIdeal fun X : C ↦ ∀ᶠ i in F, Q i X :=
  have : IsStableUnderRetracts fun X : C ↦ ∀ᶠ i in F, Q i X :=
    ⟨fun r h ↦ h.mono fun i ↦ (Q i).prop_of_retract r⟩
  { exists_zero := ⟨_, isZero_zero C, .of_forall fun i ↦ (Q i).prop_zero⟩
    isStableUnderShiftBy := fun a ↦ ⟨fun X h ↦ h.mono fun i ↦ (Q i).le_shift a X⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ (h₁.and h₃).mono fun i h ↦
      (Q i).ext_of_isTriangulatedClosed₂ T hT h.1 h.2
    prop_tensor := fun X _ _ h ↦ h.mono fun _ ↦ prop_tensor_of_tensorLE_top X }

instance : (⊤ : ObjectProperty C).IsThickTensorIdeal where
  toIsTriangulatedClosed₂ := .mk' fun _ _ _ _ ↦ trivial
  prop_tensor _ _ _ _ := trivial

instance [P.IsThickTensorIdeal] {Q : ObjectProperty C} [Q.IsThickTensorIdeal] :
    (P ⊓ Q).IsThickTensorIdeal :=
  IsThickTensorIdeal.mk' _ fun X _ hY ↦
    ⟨prop_tensor_of_tensorLE_top X hY.1, prop_tensor_of_tensorLE_top X hY.2⟩

/-- The closure operator whose closed object properties are the thick tensor ideals. -/
def thickTensorIdealClosureOperator : ClosureOperator (ObjectProperty C) :=
  ClosureOperator.ofCompletePred IsThickTensorIdeal fun S hS ↦ by
    rw [sInf_eq_iInf']
    let (Q : S) : Q.val.IsThickTensorIdeal := hS Q.val Q.property
    infer_instance

/-- The closed properties for the thick tensor ideal closure operator are precisely the ideals. -/
@[simp]
lemma isClosed_thickTensorIdealClosureOperator_iff :
    (thickTensorIdealClosureOperator (C := C)).IsClosed P ↔ P.IsThickTensorIdeal := Iff.rfl

/-- The smallest thick tensor ideal containing a given class of objects. -/
def thickTensorIdealClosure : ObjectProperty C := thickTensorIdealClosureOperator P

/-- Applying the closure operator gives the thick tensor ideal generated by `P`. -/
@[simp]
lemma thickTensorIdealClosureOperator_apply :
    thickTensorIdealClosureOperator P = P.thickTensorIdealClosure := by
  rw [thickTensorIdealClosure]

instance : P.thickTensorIdealClosure.IsThickTensorIdeal :=
  (isClosed_thickTensorIdealClosureOperator_iff _).1
    (thickTensorIdealClosureOperator.isClosed_closure P)

lemma le_thickTensorIdealClosure : P ≤ P.thickTensorIdealClosure :=
  thickTensorIdealClosureOperator.le_closure P

/-- The universal property of the thick tensor ideal generated by `P`. -/
lemma thickTensorIdealClosure_le_iff {Q : ObjectProperty C} [Q.IsThickTensorIdeal] :
    P.thickTensorIdealClosure ≤ Q ↔ P ≤ Q :=
  ((isClosed_thickTensorIdealClosureOperator_iff Q).2 inferInstance).closure_le_iff

/-- An object lies in the generated ideal exactly when it belongs to every ideal containing `P`. -/
lemma prop_thickTensorIdealClosure_iff (X : C) :
    P.thickTensorIdealClosure X ↔
      ∀ Q : ObjectProperty C, P ≤ Q → Q.IsThickTensorIdeal → Q X := by
  refine ⟨fun h Q hPQ hQ ↦ (thickTensorIdealClosure_le_iff P).mpr hPQ X h, fun h ↦ ?_⟩
  exact h _ (le_thickTensorIdealClosure P) inferInstance

@[simp]
lemma thickTensorIdealClosure_eq_self [P.IsThickTensorIdeal] : P.thickTensorIdealClosure = P :=
  ((isClosed_thickTensorIdealClosureOperator_iff P).2 inferInstance).closure_eq

@[gcongr]
lemma monotone_thickTensorIdealClosure {P Q : ObjectProperty C} (h : P ≤ Q) :
    P.thickTensorIdealClosure ≤ Q.thickTensorIdealClosure :=
  thickTensorIdealClosureOperator.monotone h

/-- The tensor unit generates the entire category as a thick tensor ideal. -/
@[simp]
lemma thickTensorIdealClosure_singleton_unit :
    (singleton (𝟙_ C)).thickTensorIdealClosure = ⊤ := by
  apply eq_top_of_prop_unit
  apply le_thickTensorIdealClosure
  exact (singleton_iff _ _).mpr rfl

section Zero

variable [∀ X : C, (tensorLeft X).PreservesZeroMorphisms]

/-- Zero objects form a thick tensor ideal when each left tensoring functor preserves zero
morphisms. This restriction matters: for the biproduct monoidal structure in a nonzero
triangulated category, tensoring a zero object by a nonzero object gives a nonzero object. -/
instance : IsThickTensorIdeal (IsZero (C := C)) where
  prop_tensor X _ _ hY := (tensorLeft X).map_isZero hY

/-- Zero generates exactly the zero objects if all left tensoring functors preserve zero
morphisms. -/
@[simp]
lemma thickTensorIdealClosure_singleton_zero :
    (singleton (0 : C)).thickTensorIdealClosure = IsZero (C := C) := by
  apply le_antisymm
  · exact (thickTensorIdealClosure_le_iff _).mpr (singleton_le_iff.mpr (isZero_zero C))
  · intro X hX
    exact prop_of_isZero _ hX

end Zero

section Braided

variable [BraidedCategory C]

/-- The ideal quotient of a thick tensor ideal by an object `X`, the class of all `Y` with `X ⊗ Y`
in the ideal, is a thick tensor ideal. -/
instance isThickTensorIdeal_inverseImage_tensorLeft [P.IsThickTensorIdeal] (X : C)
    [(tensorLeft X).CommShift ℤ] [(tensorLeft X).IsTriangulated] :
    (P.inverseImage (tensorLeft X)).IsThickTensorIdeal :=
  .mk' _ fun Y Z hZ ↦ P.prop_of_iso
    ((α_ Y X Z).symm ≪≫ whiskerRightIso (β_ Y X) Z ≪≫ α_ X Y Z)
    (prop_tensor_of_tensorLE_top Y hZ)

end Braided

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

/-- The inverse image of a thick tensor ideal along a monoidal triangle functor is thick
and absorbs tensor products. In particular, the zero-object ideal pulls back to
`CategoryTheory.Functor.kernel` when left tensoring in the target preserves zero morphisms. -/
instance [P.IsThickTensorIdeal] (F : D ⥤ C) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] :
    (P.inverseImage F).IsThickTensorIdeal :=
  IsThickTensorIdeal.mk' _ fun X Y hY ↦
    P.prop_of_iso (Functor.Monoidal.μIso F X Y) (prop_tensor_of_tensorLE_top (F.obj X) hY)

end CategoryTheory.ObjectProperty
