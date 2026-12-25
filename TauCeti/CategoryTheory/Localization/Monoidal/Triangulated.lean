/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Localization.Triangulated
public import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
public import TauCeti.CategoryTheory.Shift.CommShift.Basic
public import TauCeti.CategoryTheory.Shift.CommShift.Two

/-!
# Monoidal localizations of triangulated categories

Let `L : C ⥤ D` be a monoidal functor that is a localization functor and commutes with shifts by
`ℤ`. If the tensor product of `C` commutes with shifts in both variables, then so does the tensor
product of `D`, in such a way that the tensorator `L.obj X ⊗ L.obj Y ⟶ L.obj (X ⊗ Y)` is compatible
with the shifts of `X` and of `Y`. If `L` is a triangulated localization functor and the tensor
product of `C` is exact in one of its variables, then so is the tensor product of `D`.

This applies to the localized monoidal category `CategoryTheory.LocalizedMonoidal L W ε` of a
triangulated localization functor `L`, which carries the triangulated structure of the target of
`L`.

## Main declarations

* `CategoryTheory.Localization.Monoidal.commShift₂IntCurriedTensor`: the commutation with shifts of
  the tensor product of `D`;
* `CategoryTheory.Localization.Monoidal.commShiftIso_tensorLeft_hom_app_μ` and
  `CategoryTheory.Localization.Monoidal.commShiftIso_tensorRight_hom_app_μ`: the tensorator of `L`
  commutes with shifts in each variable;
* `CategoryTheory.Localization.Monoidal.isTriangulated_tensorLeft` and
  `CategoryTheory.Localization.Monoidal.isTriangulated_tensorRight`: exactness of the tensor product
  of `D`;
* `CategoryTheory.Localization.Monoidal.monoidalPreadditive`: additivity of the tensor product of
  `D`;
* `CategoryTheory.Localization.Monoidal.existsUnique_isMonoidal_commShift_isoWhiskerLeft_eq`:
  a monoidal isomorphism that commutes with shifts extends uniquely from `C` to `D`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory

namespace CategoryTheory.Localization.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.Monoidal]

section Lifting

/-- The tensor product of the target of a monoidal functor `L : C ⥤ D` lifts the tensor product of
`C` along `L`, by the tensorator of `L`. -/
instance lifting₂CurriedTensor :
    Lifting₂ L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L) (curriedTensor D) :=
  ⟨Functor.curriedTensorPreIsoPost L⟩

@[simp]
lemma lifting₂CurriedTensor_iso_hom_app_app (X Y : C) :
    ((Lifting₂.iso L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L)
      (curriedTensor D)).hom.app X).app Y = LaxMonoidal.μ L X Y := (rfl)

@[simp]
lemma lifting₂CurriedTensor_iso_inv_app_app (X Y : C) :
    ((Lifting₂.iso L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L)
      (curriedTensor D)).inv.app X).app Y = OplaxMonoidal.δ L X Y := (rfl)

end Lifting

/-- A monoidal isomorphism that commutes with shifts, between restrictions along a monoidal
localization functor, extends to a unique isomorphism, and the extension is monoidal and commutes
with shifts. -/
theorem existsUnique_isMonoidal_commShift_isoWhiskerLeft_eq [L.IsLocalization W] {E : Type*}
    [Category* E] [MonoidalCategory E] {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    [HasShift E A] [L.CommShift A] {F G : D ⥤ E} [F.LaxMonoidal] [G.LaxMonoidal] [F.CommShift A]
    [G.CommShift A] (σ : L ⋙ F ≅ L ⋙ G) [NatTrans.IsMonoidal σ.hom] [NatTrans.CommShift σ.hom A] :
    ∃! τ : F ≅ G, NatTrans.IsMonoidal τ.hom ∧ NatTrans.CommShift τ.hom A ∧
      isoWhiskerLeft L τ = σ := by
  have := essSurj L W
  let hf := fullyFaithfulWhiskeringLeft L W E
  have e : whiskerLeft L (hf.preimageIso σ).hom = σ.hom := hf.map_preimage σ.hom
  have : NatTrans.CommShift (whiskerLeft L (hf.preimageIso σ).hom) A := by rwa [e]
  have hL : L.essImage.retractClosure = ⊤ := top_le_iff.1 fun Y _ ↦
    ObjectProperty.le_retractClosure _ _ (EssSurj.mem_essImage L Y)
  exact ⟨hf.preimageIso σ,
    ⟨(NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hL _).1 (by rwa [e]),
      TauCeti.natTrans_commShift_of_whiskerLeft L, Iso.ext e⟩,
    fun τ h ↦ Iso.ext (hf.map_injective ((congrArg Iso.hom h.2.2).trans e.symm))⟩

variable [L.IsLocalization W] [Preadditive C] [Preadditive D]

section Additive

variable [L.Additive]

include L W in
/-- The tensor product of a monoidal localization of preadditive categories is additive if the
tensor product of the source is. -/
lemma monoidalPreadditive [W.HasLeftCalculusOfFractions] [MonoidalPreadditive C] :
    MonoidalPreadditive D := by
  have := essSurj L W
  have hl (X : D) : (tensorLeft X).Additive := by
    have : (L ⋙ tensorLeft (L.obj (L.objPreimage X))).Additive :=
      additive_of_iso (Functor.Monoidal.commTensorLeft L (L.objPreimage X)).symm
    have := (functor_additive_iff L W (tensorLeft (L.obj (L.objPreimage X)))).2 this
    exact additive_of_iso ((curriedTensor D).mapIso (L.objObjPreimageIso X))
  have hr (X : D) : (tensorRight X).Additive := by
    have : (L ⋙ tensorRight (L.obj (L.objPreimage X))).Additive :=
      additive_of_iso (Functor.Monoidal.commTensorRight L (L.objPreimage X)).symm
    have := (functor_additive_iff L W (tensorRight (L.obj (L.objPreimage X)))).2 this
    exact additive_of_iso ((curriedTensor D).flip.mapIso (L.objObjPreimageIso X))
  exact
    { whiskerLeft_zero := (tensorLeft _).map_zero _ _
      zero_whiskerRight := (tensorRight _).map_zero _ _
      whiskerLeft_add _ _ := (tensorLeft _).map_add
      add_whiskerRight _ _ := (tensorRight _).map_add }

variable [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [L.CommShift ℤ] [(curriedTensor C).CommShift₂Int]

/-- The commutation with shifts of the tensor product of a monoidal localization `D` of `C`, induced
by that of the tensor product of `C`. -/
@[instance_reducible]
def commShift₂IntCurriedTensor : (curriedTensor D).CommShift₂Int :=
  commShift₂OfLocalization L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L) _ .int

/-- The tensorator of a monoidal localization functor commutes with shifts in the second
variable. -/
@[reassoc]
lemma commShiftIso_tensorLeft_hom_app_μ (X Y : C) (n : ℤ) :
    letI := commShift₂IntCurriedTensor L W
    L.obj X ◁ (L.commShiftIso n).hom.app Y ≫
        ((tensorLeft (L.obj X)).commShiftIso n).hom.app (L.obj Y) ≫ (LaxMonoidal.μ L X Y)⟦n⟧' =
      LaxMonoidal.μ L X (Y⟦n⟧) ≫ L.map (((tensorLeft X).commShiftIso n).hom.app Y) ≫
        (L.commShiftIso n).hom.app (X ⊗ Y) := by
  have h := commShift₂OfLocalization_obj_hom_app L L W W
    (curriedTensor C ⋙ (whiskeringRight C C D).obj L) (curriedTensor D) .int X Y n
  rw [commShiftIso_comp_whiskeringRight_obj_hom_app] at h
  replace h := h =≫ (LaxMonoidal.μ L X Y)⟦n⟧'
  simp only [Category.assoc] at h
  exact h.trans (by simp [← Functor.map_comp])

/-- The tensorator of a monoidal localization functor commutes with shifts in the first
variable. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_μ (X Y : C) (n : ℤ) :
    letI := commShift₂IntCurriedTensor L W
    (L.commShiftIso n).hom.app X ▷ L.obj Y ≫
        ((tensorRight (L.obj Y)).commShiftIso n).hom.app (L.obj X) ≫ (LaxMonoidal.μ L X Y)⟦n⟧' =
      LaxMonoidal.μ L (X⟦n⟧) Y ≫ L.map (((tensorRight Y).commShiftIso n).hom.app X) ≫
        (L.commShiftIso n).hom.app (X ⊗ Y) := by
  have h := commShift₂OfLocalization_flip_obj_hom_app L L W W
    (curriedTensor C ⋙ (whiskeringRight C C D).obj L) (curriedTensor D) .int X Y n
  rw [commShiftIso_comp_whiskeringRight_flip_obj_hom_app] at h
  replace h := h =≫ (LaxMonoidal.μ L X Y)⟦n⟧'
  simp only [Category.assoc] at h
  exact h.trans (by simp [← Functor.map_comp])

end Additive

variable [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [L.CommShift ℤ] [(curriedTensor C).CommShift₂Int]
  [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
  [L.IsTriangulated] [W.HasLeftCalculusOfFractions]

/-- Exactness of the tensor product in the second variable passes to a monoidal triangulated
localization. -/
theorem isTriangulated_tensorLeft [∀ X : C, (tensorLeft X).IsTriangulated] (X : D) :
    letI := commShift₂IntCurriedTensor L W
    (tensorLeft X).IsTriangulated :=
  have (X : C) : ((curriedTensor C ⋙ (whiskeringRight C C D).obj L).obj X).IsTriangulated :=
    inferInstanceAs (tensorLeft X ⋙ L).IsTriangulated
  isTriangulated_obj_of_localization L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L) _ X

/-- Exactness of the tensor product in the first variable passes to a monoidal triangulated
localization. -/
theorem isTriangulated_tensorRight [∀ X : C, (tensorRight X).IsTriangulated] (X : D) :
    letI := commShift₂IntCurriedTensor L W
    (tensorRight X).IsTriangulated :=
  have (X : C) : ((curriedTensor C ⋙ (whiskeringRight C C D).obj L).flip.obj X).IsTriangulated :=
    inferInstanceAs (tensorRight X ⋙ L).IsTriangulated
  isTriangulated_flip_obj_of_localization L L W W
    (curriedTensor C ⋙ (whiskeringRight C C D).obj L) _ X

end CategoryTheory.Localization.Monoidal

namespace CategoryTheory

open Localization.Monoidal

/-! ### The triangulated structure of a localized monoidal category -/

namespace LocalizedMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.IsMonoidal] {unit : D}
  (ε : L.obj (𝟙_ C) ≅ unit)

instance instHasZeroObject [HasZeroObject D] : HasZeroObject (LocalizedMonoidal L W ε) :=
  inferInstanceAs (HasZeroObject D)

variable [HasShift D ℤ]

instance instHasShift : HasShift (LocalizedMonoidal L W ε) ℤ := inferInstanceAs (HasShift D ℤ)

instance instCommShiftToMonoidalCategory [HasShift C ℤ] [L.CommShift ℤ] :
    (toMonoidalCategory L W ε).CommShift ℤ :=
  inferInstanceAs (L.CommShift ℤ)

variable [Preadditive D]

instance instPreadditive : Preadditive (LocalizedMonoidal L W ε) :=
  inferInstanceAs (Preadditive D)

instance [Preadditive C] [L.Additive] : (toMonoidalCategory L W ε).Additive :=
  inferInstanceAs L.Additive

instance [Preadditive C] [L.Additive] [W.HasLeftCalculusOfFractions] [MonoidalPreadditive C] :
    MonoidalPreadditive (LocalizedMonoidal L W ε) :=
  monoidalPreadditive (toMonoidalCategory L W ε) W

variable [∀ n : ℤ, (shiftFunctor D n).Additive]

instance (n : ℤ) : (shiftFunctor (LocalizedMonoidal L W ε) n).Additive :=
  inferInstanceAs (shiftFunctor D n).Additive

instance instCommShift₂IntCurriedTensor [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [L.CommShift ℤ] [L.Additive]
    [(curriedTensor C).CommShift₂Int] :
    (curriedTensor (LocalizedMonoidal L W ε)).CommShift₂Int :=
  commShift₂IntCurriedTensor (toMonoidalCategory L W ε) W

variable [HasZeroObject D] [Pretriangulated D]

instance instPretriangulated : Pretriangulated (LocalizedMonoidal L W ε) :=
  inferInstanceAs (Pretriangulated D)

instance [IsTriangulated D] : IsTriangulated (LocalizedMonoidal L W ε) :=
  inferInstanceAs (IsTriangulated D)

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [L.CommShift ℤ] [L.IsTriangulated]

instance : (toMonoidalCategory L W ε).IsTriangulated := inferInstanceAs L.IsTriangulated

variable [(curriedTensor C).CommShift₂Int] [W.HasLeftCalculusOfFractions]

instance [∀ X : C, (tensorLeft X).IsTriangulated] (X : LocalizedMonoidal L W ε) :
    (tensorLeft X).IsTriangulated :=
  isTriangulated_tensorLeft (toMonoidalCategory L W ε) W X

instance [∀ X : C, (tensorRight X).IsTriangulated] (X : LocalizedMonoidal L W ε) :
    (tensorRight X).IsTriangulated :=
  isTriangulated_tensorRight (toMonoidalCategory L W ε) W X

end LocalizedMonoidal

end CategoryTheory
