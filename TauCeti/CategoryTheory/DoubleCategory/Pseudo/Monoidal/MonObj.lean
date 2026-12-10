/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Lax and oplax double functors from monoid and comonoid objects

This module constructs lax and oplax double functors from the terminal pseudo double category
`Discrete PUnit` into `MonoidalDouble C` picking a monoid or comonoid object in a monoidal
category `C`, and characterizes when those functors are normal.

## Main declarations

* `TauCeti.LaxDoubleFunctor.ofMonObj`: the lax double functor
  `LaxDoubleFunctor (Discrete PUnit) (MonoidalDouble C)` induced by a monoid object `X` in `C`,
  normal iff `η[X]` is an isomorphism (`TauCeti.LaxDoubleFunctor.isNormal_ofMonObj_iff`).
* `TauCeti.OplaxDoubleFunctor.ofComonObj`: the oplax double functor
  `OplaxDoubleFunctor (Discrete PUnit) (MonoidalDouble C)` induced by a comonoid object `X` in
  `C`, normal iff `ε[X]` is an isomorphism (`TauCeti.OplaxDoubleFunctor.isNormal_ofComonObj_iff`).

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

/-! ### Lax double functors from monoid objects -/

namespace LaxDoubleFunctor

section

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- The lax double functor from the terminal pseudo double category into `MonoidalDouble C`
picking a monoid object `X` in `C`.
Exposed solely so `obj` and `mapLoose` reduce definitionally in dependent signatures. -/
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

@[simp] theorem ofMonObj_map (X : C) [MonObj X] {a b : Discrete PUnit.{1}} (f : a ⟶ b) :
    (ofMonObj.{u} X).map f = 𝟙 (MonoidalDouble.star C) := rfl

@[simp] theorem ofMonObj_mapLoose (X : C) [MonObj X] {a b : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) : (ofMonObj.{u} X).mapLoose m = X := rfl

@[simp] theorem ofMonObj_mapCell (X : C) [MonObj X] {a b c d : Discrete PUnit.{1}}
    {m : Loose.{0, 0, 0, 0} a b} {n : Loose.{0, 0, 0, 0} c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (ofMonObj.{u} X).mapCell α = 𝟙 X := rfl

@[simp] theorem ofMonObj_mapUnit (X : C) [MonObj X] (a : Discrete PUnit.{1}) :
    (ofMonObj.{u} X).mapUnit a = η[X] := rfl

@[simp] theorem ofMonObj_mapComp (X : C) [MonObj X] {a b c : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) (n : Loose.{0, 0, 0, 0} b c) :
    (ofMonObj.{u} X).mapComp m n = μ[X] := rfl

/-- `ofMonObj X` is normal if and only if the unit `η[X] : 𝟙_ C ⟶ X` is an isomorphism. -/
theorem isNormal_ofMonObj_iff (X : C) [MonObj X] :
    (ofMonObj.{u} X).IsNormal ↔ IsIso η[X] := by
  constructor
  · intro h
    obtain ⟨inv, hinv1, hinv2⟩ := h.isIsoCell_mapUnit ⟨PUnit.unit⟩
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv1 hinv2
    exact ⟨⟨inv, hinv1, hinv2⟩⟩
  · rintro ⟨inv, hinv1, hinv2⟩
    -- In `MonoidalDouble`, vertical composition and cell identities reduce to those of `C`.
    refine ⟨fun _ ↦ ⟨⟨inv, ?_, ?_⟩⟩⟩
    · exact hinv1
    · exact hinv2

/-- When `X` is not isomorphic to `𝟙_ C`, `ofMonObj X` is not normal. -/
theorem not_isNormal_ofMonObj_of_isEmpty_iso {X : C} [MonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ (ofMonObj.{u} X).IsNormal := by
  rw [isNormal_ofMonObj_iff]
  intro hi
  exact h.false (asIso η[X]).symm

end

end LaxDoubleFunctor

/-! ### Oplax double functors from comonoid objects -/

namespace OplaxDoubleFunctor

section

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- The oplax double functor from the terminal pseudo double category into `MonoidalDouble C`
picking a comonoid object `X` in `C`.
Exposed solely so `obj` and `mapLoose` reduce definitionally in dependent signatures. -/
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

@[simp] theorem ofComonObj_map (X : C) [ComonObj X] {a b : Discrete PUnit.{1}} (f : a ⟶ b) :
    (ofComonObj.{u} X).map f = 𝟙 (MonoidalDouble.star C) := rfl

@[simp] theorem ofComonObj_mapLoose (X : C) [ComonObj X] {a b : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) : (ofComonObj.{u} X).mapLoose m = X := rfl

@[simp] theorem ofComonObj_mapCell (X : C) [ComonObj X] {a b c d : Discrete PUnit.{1}}
    {m : Loose.{0, 0, 0, 0} a b} {n : Loose.{0, 0, 0, 0} c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (ofComonObj.{u} X).mapCell α = 𝟙 X := rfl

@[simp] theorem ofComonObj_mapUnit (X : C) [ComonObj X] (a : Discrete PUnit.{1}) :
    (ofComonObj.{u} X).mapUnit a = ε[X] := rfl

@[simp] theorem ofComonObj_mapComp (X : C) [ComonObj X] {a b c : Discrete PUnit.{1}}
    (m : Loose.{0, 0, 0, 0} a b) (n : Loose.{0, 0, 0, 0} b c) :
    (ofComonObj.{u} X).mapComp m n = Δ[X] := rfl

/-- `ofComonObj X` is normal if and only if the counit `ε[X] : X ⟶ 𝟙_ C` is an isomorphism. -/
theorem isNormal_ofComonObj_iff (X : C) [ComonObj X] :
    (ofComonObj.{u} X).IsNormal ↔ IsIso ε[X] := by
  constructor
  · intro h
    obtain ⟨inv, hinv1, hinv2⟩ := h.isIsoCell_mapUnit ⟨PUnit.unit⟩
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv1 hinv2
    exact ⟨⟨inv, hinv1, hinv2⟩⟩
  · rintro ⟨inv, hinv1, hinv2⟩
    -- In `MonoidalDouble`, vertical composition and cell identities reduce to those of `C`.
    refine ⟨fun _ ↦ ⟨⟨inv, ?_, ?_⟩⟩⟩
    · exact hinv1
    · exact hinv2

/-- When `X` is not isomorphic to `𝟙_ C`, `ofComonObj X` is not normal. -/
theorem not_isNormal_ofComonObj_of_isEmpty_iso {X : C} [ComonObj X] (h : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ (ofComonObj.{u} X).IsNormal := by
  rw [isNormal_ofComonObj_iff]
  intro hi
  exact h.false (asIso ε[X])

end

end OplaxDoubleFunctor

end TauCeti
