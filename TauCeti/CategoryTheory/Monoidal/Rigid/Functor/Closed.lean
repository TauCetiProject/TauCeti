/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Strong monoidal functors and the internal hom out of a dualizable object

Let `F : C ⥤ D` be a strong monoidal functor and let `X` be a left dual of `Y` in `C`.
Then `F.obj X` is a left dual of `F.obj Y`. So if `F.obj Y` is closed in `D`, the internal hom from
`F.obj Y` to an object `F.obj Z` is isomorphic to the image under `F` of the object `X ⊗ Z` of `C`.

## Main definitions

* `CategoryTheory.Functor.mapIsoIhomUnit`: `F.obj X ≅ (F.obj Y ⟶[D] 𝟙_ D)`.
* `CategoryTheory.Functor.mapTensorLeftIsoIhom`: `F.obj (X ⊗ Z) ≅ (F.obj Y ⟶[D] F.obj Z)`,
  naturally in `Z`.

## Main results

* `CategoryTheory.Functor.whiskerLeft_mapIsoIhomUnit_hom_comp_ev` and
  `CategoryTheory.Functor.whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev`: both isomorphisms
  carry the evaluation of the internal hom to the image of the evaluation of the pairing.
* `CategoryTheory.Functor.map_coevaluation_comp_mapTensorLeftIsoIhom_hom_app`: the image of the
  coevaluation of the pairing is the identity of `F.obj Y`, as a map into the internal hom.
* `CategoryTheory.Functor.mapIsoIhomUnit_hom_whiskerRight_comp_dualTensorIhom_app`: together the
  two isomorphisms identify the dual-tensor comparison with the tensor comparison of `F`.
* `CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing`: if `Y` is closed as well, the
  internal Hom comparison `F.obj (Y ⟶[C] B) ⟶ (F.obj Y ⟶[D] F.obj B)` is an isomorphism.
* `CategoryTheory.Functor.map_leftMate_comp_mapIsoIhomUnit_hom` and
  `CategoryTheory.Functor.map_leftMate_whiskerRight_comp_mapTensorLeftIsoIhom_hom_app`: naturality
  in `Y`.
-/

public section

noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] [Closed (F.obj Y)]

/-- If `F` is strong monoidal, `X` is a left dual of `Y` and `F.obj Y` is closed, then `F.obj X` is
the internal dual of `F.obj Y`. -/
def mapIsoIhomUnit : F.obj X ≅ (F.obj Y ⟶[D] 𝟙_ D) :=
  letI := F.mapExactPairing X Y
  (TauCeti.ihomUnitIso (F.obj X) (F.obj Y)).symm

/-- If `F` is strong monoidal, `X` is a left dual of `Y` and `F.obj Y` is closed, then
`F.obj (X ⊗ Z)` is the internal hom from `F.obj Y` to `F.obj Z`, naturally in `Z`. -/
def mapTensorLeftIsoIhom : tensorLeft X ⋙ F ≅ F ⋙ ihom (F.obj Y) :=
  letI := F.mapExactPairing X Y
  (commTensorLeft F X).symm ≪≫ isoWhiskerLeft F (TauCeti.ihomIsoTensorLeft (F.obj X) (F.obj Y)).symm

variable {X Y}

/-- `mapIsoIhomUnit` carries evaluation in `D` to the image of the evaluation of the pairing. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_mapIsoIhomUnit_hom_comp_ev :
    F.obj Y ◁ (F.mapIsoIhomUnit X Y).hom ≫ (ihom.ev (F.obj Y)).app (𝟙_ D) =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F := by
  let := F.mapExactPairing X Y
  -- By definition, `mapIsoIhomUnit` is the inverse of `ihomUnitIso` for the image pairing.
  exact (TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev (F.obj X) (F.obj Y)).trans
    (mapExactPairing_evaluation X Y)

/-- `mapTensorLeftIsoIhom` carries evaluation in `D` to the image of
`Y ⊗ (X ⊗ Z) ≅ (Y ⊗ X) ⊗ Z ⟶ Z`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev (Z : C) :
    F.obj Y ◁ (F.mapTensorLeftIsoIhom X Y).hom.app Z ≫ (ihom.ev (F.obj Y)).app (F.obj Z) =
      μ F Y (X ⊗ Z) ≫ F.map ((α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom) := by
  let := F.mapExactPairing X Y
  simp only [mapTensorLeftIsoIhom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, whiskerLeft_app, commTensorLeft_inv_app, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev]
  rw [← TauCeti.tensorLeftAdjunction_counit_app, ← TauCeti.tensorLeftAdjunction_counit_app,
    map_tensorLeftAdjunction_counit_app, μ_δ_assoc]

/-- `mapIsoIhomUnit` is the transpose of the image of the evaluation of the pairing. -/
theorem mapIsoIhomUnit_hom :
    (F.mapIsoIhomUnit X Y).hom = curry (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) := by
  rw [← whiskerLeft_mapIsoIhomUnit_hom_comp_ev, ← uncurry_eq, curry_uncurry]

/-- `mapTensorLeftIsoIhom` is the transpose of the image of `Y ⊗ (X ⊗ Z) ≅ (Y ⊗ X) ⊗ Z ⟶ Z`. -/
theorem mapTensorLeftIsoIhom_hom_app (Z : C) :
    (F.mapTensorLeftIsoIhom X Y).hom.app Z =
      curry (μ F Y (X ⊗ Z) ≫ F.map ((α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom)) := by
  rw [← whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev, ← uncurry_eq, curry_uncurry]

/-- The identity of `F.obj Y`, as a map into the internal hom, is the image of the coevaluation
of the pairing. -/
@[reassoc (attr := simp)]
theorem map_coevaluation_comp_mapTensorLeftIsoIhom_hom_app :
    ε F ≫ F.map (η_ X Y) ≫ (F.mapTensorLeftIsoIhom X Y).hom.app Y =
      MonoidalClosed.id (F.obj Y) := by
  apply uncurry_injective
  rw [MonoidalClosed.id_eq, uncurry_curry, uncurry_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev]
  rw [μ_natural_right_assoc, ← Functor.map_comp, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- `mapIsoIhomUnit` and `mapTensorLeftIsoIhom` identify the dual-tensor comparison
`(F.obj Y ⟶[D] 𝟙_ D) ⊗ F.obj Z ⟶ (F.obj Y ⟶[D] F.obj Z)` with the tensor comparison of `F`. -/
@[reassoc]
theorem mapIsoIhomUnit_hom_whiskerRight_comp_dualTensorIhom_app (Z : C) :
    (F.mapIsoIhomUnit X Y).hom ▷ F.obj Z ≫ (TauCeti.dualTensorIhom (F.obj Y)).app (F.obj Z) =
      μ F X Z ≫ (F.mapTensorLeftIsoIhom X Y).hom.app Z := by
  let := F.mapExactPairing X Y
  rw [TauCeti.dualTensorIhom_app_eq_ihomUnitIso_hom_whiskerRight_comp (F.obj X), mapIsoIhomUnit,
    Iso.symm_hom, inv_hom_whiskerRight_assoc]
  simp [mapTensorLeftIsoIhom]

/-- A strong monoidal functor `F` inverts the internal Hom comparison at an object `Y` with a left
dual `X`, if `Y` and `F.obj Y` are closed: both `F.obj (Y ⟶[C] B)` and `F.obj Y ⟶[D] F.obj B` are
identified with `F.obj (X ⊗ B)`, by the pairing in `C` and by `mapTensorLeftIsoIhom`. -/
theorem ihomComparison_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] [Closed Y]
    [Closed (F.obj Y)] :
    IsIso (F.ihomComparison Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  refine ihomComparison_isIso_of_tensor_comparison F Y B ((F.mapTensorLeftIsoIhom X Y).app B).symm
    (F.mapIso ((TauCeti.ihomIsoTensorLeft X Y).app B)) ?_
  rw [Iso.symm_inv, Iso.app_hom, Functor.mapIso_hom,
    whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev, Iso.app_hom,
    ← TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation (D := X) (Y := Y)]
  -- Not `rw`: the morphism has target `(tensorLeft X).obj B`, which is `X ⊗ B` by definition.
  exact (μ_natural_right_assoc F Y ((TauCeti.ihomIsoTensorLeft X Y).hom.app B) _).trans
    (by rw [← Functor.map_comp])

variable {X' Y' : C} [ExactPairing X' Y'] [Closed (F.obj Y')]

/-- `mapIsoIhomUnit` is natural in the dualizable object: it takes the mate of `f : Y ⟶ Y'` to
precomposition with `F.map f`. -/
@[reassoc]
theorem map_leftMate_comp_mapIsoIhomUnit_hom (f : Y ⟶ Y') :
    F.map (ExactPairing.leftMate ‹_› ‹_› f) ≫ (F.mapIsoIhomUnit X Y).hom =
      (F.mapIsoIhomUnit X' Y').hom ≫ (pre (F.map f)).app (𝟙_ D) := by
  let := F.mapExactPairing X Y
  let := F.mapExactPairing X' Y'
  rw [map_leftMate, mapIsoIhomUnit, mapIsoIhomUnit, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq,
    Category.assoc, Iso.eq_inv_comp]
  exact TauCeti.ihomUnitIso_hom_comp_leftMate (D := F.obj X) (D' := F.obj X') (F.map f)

/-- `mapTensorLeftIsoIhom` is natural in the dualizable object: it takes the mate of `f : Y ⟶ Y'` to
precomposition with `F.map f`. -/
@[reassoc]
theorem map_leftMate_whiskerRight_comp_mapTensorLeftIsoIhom_hom_app (f : Y ⟶ Y') (Z : C) :
    F.map (ExactPairing.leftMate ‹_› ‹_› f ▷ Z) ≫ (F.mapTensorLeftIsoIhom X Y).hom.app Z =
      (F.mapTensorLeftIsoIhom X' Y').hom.app Z ≫ (pre (F.map f)).app (F.obj Z) := by
  let := F.mapExactPairing X Y
  let := F.mapExactPairing X' Y'
  rw [← cancel_mono ((TauCeti.ihomIsoTensorLeft (F.obj X) (F.obj Y)).hom.app (F.obj Z))]
  simp only [mapTensorLeftIsoIhom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, whiskerLeft_app, commTensorLeft_inv_app, Category.assoc, Iso.inv_hom_id_app]
  rw [← TauCeti.ihomIsoTensorLeft_hom_app_comp_whiskerRight_leftMate (D := F.obj X)
    (D' := F.obj X'), ← map_leftMate]
  simp

end CategoryTheory.Functor
