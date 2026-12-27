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

If a bifunctor `T` on `D` is isomorphic to the tensor product of `C` along `L`, that is
`T (L X) (L Y) ≅ L (X ⊗ Y)` naturally in `X` and `Y`, then `T` is isomorphic to the tensor product
of `D` (`CategoryTheory.Localization.Monoidal.isoCurriedTensor`). This isomorphism is compatible
with a braiding or a unit isomorphism of `T` as soon as the given one is
(`CategoryTheory.Localization.Monoidal.isoCurriedTensor_braiding`,
`CategoryTheory.Localization.Monoidal.isoCurriedTensor_leftUnitor`,
`CategoryTheory.Localization.Monoidal.isoCurriedTensor_rightUnitor`). For example, `T` can be a left
derived tensor product, or a completed tensor product.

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

section CurriedTensor

variable [L.IsLocalization W] [W.ContainsIdentities] {T : D ⥤ D ⥤ D}
  (e : (((whiskeringLeft₂ D).obj L).obj L).obj T ≅ curriedTensor C ⋙ (whiskeringRight C C D).obj L)

/-- Let `L : C ⥤ D` be a monoidal localization functor. A bifunctor `T` on `D` with natural
isomorphisms `T (L X) (L Y) ≅ L (X ⊗ Y)` is isomorphic to the tensor product of `D`. -/
noncomputable def isoCurriedTensor : T ≅ curriedTensor D :=
  letI : Lifting₂ L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L) T := ⟨e⟩
  lift₂NatIso L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L)
    (curriedTensor C ⋙ (whiskeringRight C C D).obj L) T (curriedTensor D) (Iso.refl _)

/-- On the image of `L`, the isomorphism `isoCurriedTensor` is the given isomorphism
`T (L X) (L Y) ≅ L (X ⊗ Y)` followed by the inverse tensorator of `L`. -/
@[simp]
lemma isoCurriedTensor_hom_app_app (X Y : C) :
    ((isoCurriedTensor L W e).hom.app (L.obj X)).app (L.obj Y) =
      (e.hom.app X).app Y ≫ OplaxMonoidal.δ L X Y := by
  let : Lifting₂ L L W W (curriedTensor C ⋙ (whiskeringRight C C D).obj L) T := ⟨e⟩
  rw [isoCurriedTensor, lift₂NatIso_hom, lift₂NatTrans_app_app,
    lifting₂CurriedTensor_iso_inv_app_app, Iso.refl_hom, NatTrans.id_app, NatTrans.id_app]
  -- The lifting isomorphism of `T` is `e` by definition.
  exact congr(_ ≫ $(Category.id_comp _))

/-- On the image of `L`, the inverse of the isomorphism `isoCurriedTensor` is the tensorator of `L`
followed by the inverse of the given isomorphism `T (L X) (L Y) ≅ L (X ⊗ Y)`. -/
@[simp]
lemma isoCurriedTensor_inv_app_app (X Y : C) :
    ((isoCurriedTensor L W e).inv.app (L.obj X)).app (L.obj Y) =
      LaxMonoidal.μ L X Y ≫ (e.inv.app X).app Y := by
  rw [← cancel_epi (((isoCurriedTensor L W e).hom.app (L.obj X)).app (L.obj Y)),
    ← NatTrans.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id, isoCurriedTensor_hom_app_app]
  simp [← NatTrans.comp_app]

/-- A left unit isomorphism `u` of `T` that agrees with the left unitor of `C` on the image of `L`
agrees with the left unitor of `D`, under the isomorphism `isoCurriedTensor`. -/
theorem isoCurriedTensor_leftUnitor (u : T.obj (𝟙_ D) ⟶ 𝟭 D)
    (hu : ∀ Y : C, u.app (L.obj Y) = (T.map (LaxMonoidal.ε L)).app (L.obj Y) ≫
      (e.hom.app (𝟙_ C)).app Y ≫ L.map (λ_ Y).hom) (M : D) :
    ((isoCurriedTensor L W e).hom.app (𝟙_ D)).app M ≫ (λ_ M).hom = u.app M := by
  suffices h : (isoCurriedTensor L W e).hom.app (𝟙_ D) ≫ (leftUnitorNatIso D).hom = u from
    NatTrans.congr_app h M
  refine natTrans_ext L W fun Y ↦ ?_
  have h := NatTrans.congr_app ((isoCurriedTensor L W e).hom.naturality (LaxMonoidal.ε L)) (L.obj Y)
  dsimp at h ⊢
  rw [hu, leftUnitorNatIso_hom_app, LaxMonoidal.left_unitality, ← reassoc_of% h]
  simp

/-- A right unit isomorphism `u` of `T` that agrees with the right unitor of `C` on the image of `L`
agrees with the right unitor of `D`, under the isomorphism `isoCurriedTensor`. -/
theorem isoCurriedTensor_rightUnitor (u : T.flip.obj (𝟙_ D) ⟶ 𝟭 D)
    (hu : ∀ X : C, u.app (L.obj X) = (T.obj (L.obj X)).map (LaxMonoidal.ε L) ≫
      (e.hom.app X).app (𝟙_ C) ≫ L.map (ρ_ X).hom) (M : D) :
    ((isoCurriedTensor L W e).hom.app M).app (𝟙_ D) ≫ (ρ_ M).hom = u.app M := by
  suffices h : ((flipFunctor D D D).map (isoCurriedTensor L W e).hom).app (𝟙_ D) ≫
      (rightUnitorNatIso D).hom = u from NatTrans.congr_app h M
  refine natTrans_ext L W fun X ↦ ?_
  have h := ((isoCurriedTensor L W e).hom.app (L.obj X)).naturality (LaxMonoidal.ε L)
  dsimp at h ⊢
  rw [hu, rightUnitorNatIso_hom_app, LaxMonoidal.right_unitality, ← reassoc_of% h]
  simp

end CurriedTensor

end Monoidal

section Braided

/-- A natural transformation `τ` from `T` to its flip that agrees with the braiding of `C` on the
image of `L` agrees with the braiding of `D`, under the isomorphism `isoCurriedTensor`. -/
theorem isoCurriedTensor_braiding {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] (L : C ⥤ D)
    (W : MorphismProperty C) [L.IsLocalization W] [L.Braided] [W.ContainsIdentities] {T : D ⥤ D ⥤ D}
    (e : (((whiskeringLeft₂ D).obj L).obj L).obj T ≅
      curriedTensor C ⋙ (whiskeringRight C C D).obj L) (τ : T ⟶ T.flip)
    (hτ : ∀ X Y : C, (τ.app (L.obj X)).app (L.obj Y) ≫ (e.hom.app Y).app X =
      (e.hom.app X).app Y ≫ L.map (β_ X Y).hom) (M N : D) :
    ((isoCurriedTensor L W e).hom.app M).app N ≫ (β_ M N).hom =
      (τ.app M).app N ≫ ((isoCurriedTensor L W e).hom.app N).app M := by
  suffices h : (isoCurriedTensor L W e).hom ≫ (curriedBraidingNatIso D).hom =
      τ ≫ (flipFunctor _ _ _).map (isoCurriedTensor L W e).hom from
    NatTrans.congr_app (NatTrans.congr_app h M) N
  refine natTrans₂_ext L L W W fun X Y ↦ ?_
  dsimp
  simp [reassoc_of% hτ X Y]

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
