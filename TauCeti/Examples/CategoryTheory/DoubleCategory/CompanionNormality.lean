/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Normality is necessary for companion and conjoint preservation

This module exhibits why the normality assumption on lax and oplax double functors cannot be dropped
when preserving companions and conjoints:

* A monoid object `X` in a monoidal category `C` defines a lax double functor from the terminal
  pseudo double category `Discrete PUnit` to `MonoidalDouble C` sending the unique loose arrow to
  `X`. It is normal iff `η[X] : 𝟙_ C ⟶ X` is an isomorphism, and whenever `IsEmpty (X ≅ 𝟙_ C)` the
  image `X` of the canonical companion (or conjoint) `Companion.id` is not a companion (or conjoint)
  of `𝟙 (MonoidalDouble.star C)`.
* Dually, a comonoid object `X` in `C` defines an oplax double functor from `Discrete PUnit` to
  `MonoidalDouble C` which is normal iff `ε[X] : X ⟶ 𝟙_ C` is an isomorphism.
* Instantiating `C := Type` with `Bool` (equipped with conjunction monoid and cartesian diagonal
  comonoid structures) provides concrete non-normal counterexamples failing companion and conjoint
  preservation.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, after Example 6.4.
-/

public section

universe u w x

namespace TauCeti

open CategoryTheory MonoidalCategory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped MonObj ComonObj

/-! ### Companions and conjoints of the identity in `MonoidalDouble` -/

namespace MonoidalDouble

/-- Every companion of `𝟙 (star C)` in `MonoidalDouble C` has loose arrow isomorphic in `C` to the
monoidal unit `𝟙_ C`. -/
def companionIdLooseIso {C : Type w} [Category.{x} C] [MonoidalCategory C]
    (F : Companion (𝟙 (MonoidalDouble.star.{u} C))) : F.loose ≅ 𝟙_ C where
  hom := (F.uniqueUpToIso (Companion.id (MonoidalDouble.star C))).hom
  inv := (F.uniqueUpToIso (Companion.id (MonoidalDouble.star C))).inv
  hom_inv_id := (F.uniqueUpToIso (Companion.id (MonoidalDouble.star C))).hom_inv_id
  inv_hom_id := (F.uniqueUpToIso (Companion.id (MonoidalDouble.star C))).inv_hom_id

/-- Every conjoint of `𝟙 (star C)` in `MonoidalDouble C` has loose arrow isomorphic in `C` to the
monoidal unit `𝟙_ C`. -/
def conjointIdLooseIso {C : Type w} [Category.{x} C] [MonoidalCategory C]
    (G : Conjoint (𝟙 (MonoidalDouble.star.{u} C))) : G.loose ≅ 𝟙_ C where
  hom := (G.uniqueUpToIso (Conjoint.id (MonoidalDouble.star C))).hom
  inv := (G.uniqueUpToIso (Conjoint.id (MonoidalDouble.star C))).inv
  hom_inv_id := (G.uniqueUpToIso (Conjoint.id (MonoidalDouble.star C))).hom_inv_id
  inv_hom_id := (G.uniqueUpToIso (Conjoint.id (MonoidalDouble.star C))).inv_hom_id

end MonoidalDouble

/-! ### Lax double functors from monoid objects -/

namespace LaxDoubleFunctor

section

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- The lax double functor from the terminal pseudo double category into `MonoidalDouble C`
picking a monoid object `X` in `C`. -/
@[expose] def ofMonObj (X : C) [MonObj X] :
    @LaxDoubleFunctor (Discrete PUnit.{1}) _ instPseudoDoubleCategoryDiscretePUnit.{0, 0, 0}
      (MonoidalDouble.{u} C) _ _ where
  obj _ := MonoidalDouble.star C
  map _ := 𝟙 (MonoidalDouble.star C)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose _ := X
  mapCell _ := 𝟙 X
  mapCell_id _ := by simp
  mapCell_vcomp _ _ _ _ := by rw [MonoidalDouble.vcomp_def, Category.comp_id]
  mapUnit _ := η[X]
  mapComp _ _ := μ[X]
  mapUnit_naturality _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.vcomp_def, MonoidalDouble.unitCell_def]
    dsimp [PseudoDoubleCategoryStruct.looseId]
    simp
  mapComp_naturality _ _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def]
    dsimp [PseudoDoubleCategoryStruct.looseComp]
    simp
  mapComp_assoc _ _ _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
      Globular.whiskerRight_def, Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.associator_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonObj.mul_assoc]
  mapUnit_left _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.leftUnitor_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      PseudoDoubleCategoryStruct.looseId, MonoidalCategory.tensorHom_id, MonObj.one_mul]
  mapUnit_right _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.rightUnitor_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      PseudoDoubleCategoryStruct.looseId, MonoidalCategory.id_tensorHom, MonObj.mul_one]

@[simp] theorem ofMonObj_obj (X : C) [MonObj X] (a : Discrete PUnit.{1}) :
    (ofMonObj.{u} X).obj a = MonoidalDouble.star C := rfl

@[simp] theorem ofMonObj_mapLoose (X : C) [MonObj X] {a b : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) : (ofMonObj.{u} X).mapLoose m = X := rfl

@[simp] theorem ofMonObj_mapUnit (X : C) [MonObj X] (a : Discrete PUnit.{1}) :
    (ofMonObj.{u} X).mapUnit a = η[X] := rfl

/-- `ofMonObj X` is normal if and only if the unit `η[X] : 𝟙_ C ⟶ X` is an isomorphism. -/
theorem isNormal_ofMonObj_iff (X : C) [MonObj X] :
    (ofMonObj.{u} X).IsNormal ↔ IsIso η[X] := by
  constructor
  · intro h
    obtain ⟨inv, hinv1, hinv2⟩ := h.isIsoCell_mapUnit ⟨PUnit.unit⟩
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv1 hinv2
    exact ⟨⟨inv, hinv1, hinv2⟩⟩
  · rintro ⟨inv, hinv1, hinv2⟩
    refine ⟨fun _ => ⟨⟨inv, ?_, ?_⟩⟩⟩ <;>
      simpa [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def,
        PseudoDoubleCategoryStruct.looseId] using ‹_›

/-- When `X` is not isomorphic to `𝟙_ C`, `ofMonObj X` is not normal. -/
theorem not_isNormal_ofMonObj_of_isEmpty_iso {X : C} [MonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ (ofMonObj.{u} X).IsNormal := by
  rw [isNormal_ofMonObj_iff]
  intro hi
  exact h.false (asIso η[X]).symm

/-- When `X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` has loose
arrow `X` (in particular, the image of `(Companion.id ⟨PUnit.unit⟩).loose` under `ofMonObj X` is
not a companion of `(ofMonObj X).map (𝟙 ⟨PUnit.unit⟩)`). -/
theorem isEmpty_companion_mapLoose_ofMonObj {X : C} [MonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} C)) //
      C₀.loose = (ofMonObj.{u} X).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  ⟨fun ⟨C₀, hC₀⟩ =>
    h.false (eqToIso (hC₀.symm : X = C₀.loose) ≪≫ MonoidalDouble.companionIdLooseIso C₀)⟩

/-- When `X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` has loose
arrow `X`. -/
theorem isEmpty_conjoint_mapLoose_ofMonObj {X : C} [MonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} C)) //
      G₀.loose = (ofMonObj.{u} X).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  ⟨fun ⟨G₀, hG₀⟩ =>
    h.false (eqToIso (hG₀.symm : X = G₀.loose) ≪≫ MonoidalDouble.conjointIdLooseIso G₀)⟩

end

end LaxDoubleFunctor

/-! ### Oplax double functors from comonoid objects -/

namespace OplaxDoubleFunctor

section

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- The oplax double functor from the terminal pseudo double category into `MonoidalDouble C`
picking a comonoid object `X` in `C`. -/
@[expose] def ofComonObj (X : C) [ComonObj X] :
    @OplaxDoubleFunctor (Discrete PUnit.{1}) _ instPseudoDoubleCategoryDiscretePUnit.{0, 0, 0}
      (MonoidalDouble.{u} C) _ _ where
  obj _ := MonoidalDouble.star C
  map _ := 𝟙 (MonoidalDouble.star C)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose _ := X
  mapCell _ := 𝟙 X
  mapCell_id _ := by simp
  mapCell_vcomp _ _ _ _ := by rw [MonoidalDouble.vcomp_def, Category.comp_id]
  mapUnit _ := ε[X]
  mapComp _ _ := Δ[X]
  mapUnit_naturality _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.vcomp_def, MonoidalDouble.unitCell_def]
    dsimp [PseudoDoubleCategoryStruct.looseId]
    simp
  mapComp_naturality _ _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def]
    dsimp [PseudoDoubleCategoryStruct.looseComp]
    simp
  mapComp_assoc _ _ _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.associator_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, ComonObj.comul_assoc]
  mapUnit_left _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.leftUnitor_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      PseudoDoubleCategoryStruct.looseId, MonoidalCategory.tensorHom_id, ← Category.assoc,
      ComonObj.counit_comul]
  mapUnit_right _ := by
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def]
    simp [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.rightUnitor_def,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.looseComp,
      PseudoDoubleCategoryStruct.looseId, MonoidalCategory.id_tensorHom, ← Category.assoc,
      ComonObj.comul_counit]

@[simp] theorem ofComonObj_obj (X : C) [ComonObj X] (a : Discrete PUnit.{1}) :
    (ofComonObj.{u} X).obj a = MonoidalDouble.star C := rfl

@[simp] theorem ofComonObj_mapLoose (X : C) [ComonObj X] {a b : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) : (ofComonObj.{u} X).mapLoose m = X := rfl

@[simp] theorem ofComonObj_mapUnit (X : C) [ComonObj X] (a : Discrete PUnit.{1}) :
    (ofComonObj.{u} X).mapUnit a = ε[X] := rfl

/-- `ofComonObj X` is normal if and only if the counit `ε[X] : X ⟶ 𝟙_ C` is an isomorphism. -/
theorem isNormal_ofComonObj_iff (X : C) [ComonObj X] :
    (ofComonObj.{u} X).IsNormal ↔ IsIso ε[X] := by
  constructor
  · intro h
    obtain ⟨inv, hinv1, hinv2⟩ := h.isIsoCell_mapUnit ⟨PUnit.unit⟩
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv1 hinv2
    exact ⟨⟨inv, hinv1, hinv2⟩⟩
  · rintro ⟨inv, hinv1, hinv2⟩
    refine ⟨fun _ => ⟨⟨inv, ?_, ?_⟩⟩⟩ <;>
      simpa [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def,
        PseudoDoubleCategoryStruct.looseId] using ‹_›

/-- When `X` is not isomorphic to `𝟙_ C`, `ofComonObj X` is not normal. -/
theorem not_isNormal_ofComonObj_of_isEmpty_iso {X : C} [ComonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ (ofComonObj.{u} X).IsNormal := by
  rw [isNormal_ofComonObj_iff]
  intro hi
  exact h.false (asIso ε[X])

/-- When `X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` has loose
arrow `X`. -/
theorem isEmpty_companion_mapLoose_ofComonObj {X : C} [ComonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} C)) //
      C₀.loose = (ofComonObj.{u} X).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  ⟨fun ⟨C₀, hC₀⟩ =>
    h.false (eqToIso (hC₀.symm : X = C₀.loose) ≪≫ MonoidalDouble.companionIdLooseIso C₀)⟩

/-- When `X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` has loose
arrow `X`. -/
theorem isEmpty_conjoint_mapLoose_ofComonObj {X : C} [ComonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} C)) //
      G₀.loose = (ofComonObj.{u} X).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  ⟨fun ⟨G₀, hG₀⟩ =>
    h.false (eqToIso (hG₀.symm : X = G₀.loose) ≪≫ MonoidalDouble.conjointIdLooseIso G₀)⟩

end

end OplaxDoubleFunctor

/-! ### Concrete `Bool` counterexamples in `Type` -/

namespace Examples.CompanionNormality

/-- Conjunction monoid object structure on `Bool` in `Type`. -/
@[instance_reducible] def boolMonObj : MonObj (Bool : Type) where
  one := TypeCat.ofHom fun _ => true
  mul := TypeCat.ofHom fun p => p.1 && p.2
  one_mul := by ext ⟨_, b⟩; cases b <;> rfl
  mul_one := by ext ⟨b, _⟩; cases b <;> rfl
  mul_assoc := by ext ⟨⟨a, b⟩, c⟩; cases a <;> cases b <;> cases c <;> rfl

/-- `Bool` is not isomorphic to `𝟙_ (Type) = PUnit` in `Type`. -/
theorem isEmpty_bool_iso_tensorUnit : IsEmpty ((Bool : Type) ≅ 𝟙_ (Type)) :=
  ⟨fun e => Bool.noConfusion <|
    (e.hom_inv_id_apply false).symm.trans <|
      (congrArg e.inv (Subsingleton.elim (α := PUnit) (e.hom false) (e.hom true))).trans
        (e.hom_inv_id_apply true)⟩

/-- The lax double functor picking `boolMonObj` fails normality. -/
theorem not_isNormal_ofMonObj_bool :
    ¬ (@LaxDoubleFunctor.ofMonObj.{u} (Type) _ _ Bool boolMonObj).IsNormal :=
  @LaxDoubleFunctor.not_isNormal_ofMonObj_of_isEmpty_iso.{u}
    (Type) _ _ Bool boolMonObj isEmpty_bool_iso_tensorUnit

/-- The lax double functor picking `boolMonObj` does not preserve the canonical companion of `𝟙`. -/
theorem isEmpty_companion_mapLoose_ofMonObj_bool :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} (Type))) //
      C₀.loose = (@LaxDoubleFunctor.ofMonObj.{u} (Type) _ _ Bool boolMonObj).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  @LaxDoubleFunctor.isEmpty_companion_mapLoose_ofMonObj.{u}
    (Type) _ _ Bool boolMonObj isEmpty_bool_iso_tensorUnit

/-- The lax double functor picking `boolMonObj` does not preserve the canonical conjoint of `𝟙`. -/
theorem isEmpty_conjoint_mapLoose_ofMonObj_bool :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} (Type))) //
      G₀.loose = (@LaxDoubleFunctor.ofMonObj.{u} (Type) _ _ Bool boolMonObj).mapLoose
        (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  @LaxDoubleFunctor.isEmpty_conjoint_mapLoose_ofMonObj.{u}
    (Type) _ _ Bool boolMonObj isEmpty_bool_iso_tensorUnit

/-- The oplax double functor picking the cartesian comonoid structure on `Bool` fails normality. -/
theorem not_isNormal_ofComonObj_bool :
    ¬ (@OplaxDoubleFunctor.ofComonObj.{u}
      (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon).IsNormal :=
  @OplaxDoubleFunctor.not_isNormal_ofComonObj_of_isEmpty_iso.{u}
    (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon isEmpty_bool_iso_tensorUnit

/-- The oplax double functor picking the cartesian comonoid structure on `Bool` does not preserve
the canonical companion of `𝟙`. -/
theorem isEmpty_companion_mapLoose_ofComonObj_bool :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} (Type))) //
      C₀.loose = (@OplaxDoubleFunctor.ofComonObj.{u}
        (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon).mapLoose
          (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  @OplaxDoubleFunctor.isEmpty_companion_mapLoose_ofComonObj.{u}
    (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon isEmpty_bool_iso_tensorUnit

/-- The oplax double functor picking the cartesian comonoid structure on `Bool` does not preserve
the canonical conjoint of `𝟙`. -/
theorem isEmpty_conjoint_mapLoose_ofComonObj_bool :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} (Type))) //
      G₀.loose = (@OplaxDoubleFunctor.ofComonObj.{u}
        (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon).mapLoose
          (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  @OplaxDoubleFunctor.isEmpty_conjoint_mapLoose_ofComonObj.{u}
    (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon isEmpty_bool_iso_tensorUnit

end Examples.CompanionNormality

end TauCeti
