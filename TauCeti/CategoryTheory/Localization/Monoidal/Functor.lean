/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
public import TauCeti.CategoryTheory.Shift.CommShift.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Universal property of localized monoidal categories

Let `L : C ⥤ D` be a monoidal localization functor for `W`. Its tensorator exhibits the tensor
product of `D` as a lift of the tensor product of `C`
(`CategoryTheory.Localization.Monoidal.lifting₂CurriedTensor`). A monoidal isomorphism that commutes
with shifts, between restrictions along `L`, extends uniquely to `D`, and the extension is monoidal
and commutes with shifts
(`CategoryTheory.Localization.Monoidal.existsUnique_isMonoidal_commShift_isoWhiskerLeft_eq`).

Let `L : C ⥤ D` be a braided monoidal localization functor for `W`, and let `F : D ⥤ E` lift a
braided monoidal functor `G : C ⥤ E` along `L`. Mathlib's
`CategoryTheory.Localization.Monoidal.functorMonoidalOfComp` equips `F` with a strong monoidal
structure making the lifting isomorphism `L ⋙ F ≅ G` monoidal. This file upgrades that structure
to a braided monoidal structure (`CategoryTheory.Localization.Monoidal.functorBraidedOfComp`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open CategoryTheory.Functor LaxMonoidal OplaxMonoidal

namespace CategoryTheory.Localization.Monoidal

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.Monoidal]

/-- The tensor product of the target of a monoidal functor `L : C ⥤ D` lifts the tensor product of
`C` along `L`, by the tensorator of `L`. -/
noncomputable instance lifting₂CurriedTensor :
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

end Monoidal

section Braided

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.Braided]
  (F : D ⥤ E) (G : C ⥤ E) [G.Braided] [W.ContainsIdentities] [Lifting L W G F]

/-- When `L : C ⥤ D` is a braided monoidal localization functor and `F : D ⥤ E` lifts a braided
monoidal functor `G : C ⥤ E` along `L`, the monoidal structure `functorMonoidalOfComp L W F G`
on `F` respects the braiding. -/
theorem curriedTensorPreIsoPost_braiding (M N : D) :
    ((curriedTensorPreIsoPost L W F G).hom.app M).app N ≫ F.map (β_ M N).hom =
      (β_ (F.obj M) (F.obj N)).hom ≫
        ((curriedTensorPreIsoPost L W F G).hom.app N).app M := by
  have := Localization.essSurj L W
  let X := L.objPreimage M
  let Y := L.objPreimage N
  let eM : M ≅ L.obj X := (L.objObjPreimageIso M).symm
  let eN : N ≅ L.obj Y := (L.objObjPreimageIso N).symm
  rw [curriedTensorPreIsoPost_hom_app_app' L W F G eM eN,
    curriedTensorPreIsoPost_hom_app_app' L W F G eN eM]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [BraidedCategory.braiding_naturality, Functor.δ_braiding_assoc L X Y, Functor.map_comp,
    ← reassoc_of% (Lifting.iso L W G F).inv.naturality (β_ X Y).hom,
    reassoc_of% (Functor.LaxBraided.braided (F := G) X Y),
    reassoc_of% (BraidedCategory.braiding_naturality
      (F.map eM.hom ≫ (Lifting.iso L W G F).hom.app X)
      (F.map eN.hom ≫ (Lifting.iso L W G F).hom.app Y))]

-- `@[expose]` is required so `(functorBraidedOfComp L W F G).toLaxBraided.toLaxMonoidal` unfolds to
-- `(functorMonoidalOfComp L W F G).toLaxMonoidal` during downstream typeclass synthesis.
/-- Braided monoidal structure on `F`, given that `F` lifts a braided monoidal functor `G` along a
braided monoidal localization functor `L`. Its underlying monoidal structure is
`functorMonoidalOfComp L W F G`. -/
@[expose, instance_reducible]
noncomputable def functorBraidedOfComp : F.Braided :=
  letI : F.Monoidal := functorMonoidalOfComp L W F G
  { toMonoidal := functorMonoidalOfComp L W F G
    braided M N := curriedTensorPreIsoPost_braiding L W F G M N }

/-- The underlying strong monoidal structure of `functorBraidedOfComp` is
`functorMonoidalOfComp`. -/
@[simp]
theorem functorBraidedOfComp_toMonoidal :
    (functorBraidedOfComp L W F G).toMonoidal = functorMonoidalOfComp L W F G :=
  (rfl)

end Braided

end CategoryTheory.Localization.Monoidal
