/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal.MonObj
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Normality cannot be dropped for companion and conjoint preservation

This module exhibits why the normality assumption on lax and oplax double functors cannot be dropped
when preserving companions and conjoints:

* Any object `X : C` with `IsEmpty (X ≅ 𝟙_ C)` cannot occur as the loose arrow of a companion or
  conjoint of `𝟙 (MonoidalDouble.star C)`
  (`TauCeti.MonoidalDouble.isEmpty_companion_id_of_isEmpty_iso` and
  `TauCeti.MonoidalDouble.isEmpty_conjoint_id_of_isEmpty_iso`).
* Instantiating `TauCeti.LaxDoubleFunctor.ofMonObj` and `TauCeti.OplaxDoubleFunctor.ofComonObj` at
  `C := Type` and `X := Bool` (using Mathlib's `BooleanRing Bool` monoid object via
  `MonTypeEquivalenceMon` and cartesian diagonal comonoid structure via `cartesianComon`) produces
  concrete non-normal functors failing companion and conjoint preservation.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, after Example 6.4.
-/

public section

universe u w x

namespace TauCeti

open CategoryTheory MonoidalCategory PseudoDoubleCategoryStruct PseudoDoubleCategory

/-! ### Non-existence of identity companions and conjoints in `MonoidalDouble` -/

namespace MonoidalDouble

/-- When `X : C` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` has
loose arrow `X`. -/
theorem isEmpty_companion_id_of_isEmpty_iso {C : Type w} [Category.{x} C] [MonoidalCategory C]
    {X : C} (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} C)) // C₀.loose = X } :=
  ⟨fun ⟨C₀, hC₀⟩ => h.false (eqToIso hC₀.symm ≪≫
    ((MonoidalDouble.toMonoidalSingleObj C).mapFunctor ⟨_⟩ ⟨_⟩).mapIso (Companion.idIso C₀))⟩

/-- When `X : C` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` has
loose arrow `X`. -/
theorem isEmpty_conjoint_id_of_isEmpty_iso {C : Type w} [Category.{x} C] [MonoidalCategory C]
    {X : C} (h : IsEmpty (X ≅ 𝟙_ C)) :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} C)) // G₀.loose = X } :=
  ⟨fun ⟨G₀, hG₀⟩ => h.false (eqToIso hG₀.symm ≪≫
    ((MonoidalDouble.toMonoidalSingleObj C).mapFunctor ⟨_⟩ ⟨_⟩).mapIso (Conjoint.idIso G₀))⟩

end MonoidalDouble

/-! ### Concrete `Bool` counterexamples in `Type` -/

namespace Examples.CompanionNormality

/-- `Bool` is not isomorphic to `𝟙_ (Type) = PUnit` in `Type`. -/
theorem isEmpty_bool_iso_tensorUnit : IsEmpty ((Bool : Type) ≅ 𝟙_ (Type)) :=
  ⟨fun e => Bool.noConfusion <|
    (e.hom_inv_id_apply false).symm.trans <|
      (congrArg e.inv (Subsingleton.elim (α := PUnit) (e.hom false) (e.hom true))).trans
        (e.hom_inv_id_apply true)⟩

/-- The lax double functor picking Mathlib's `Bool` monoid object fails normality. -/
theorem not_isNormal_ofMonObj_bool :
    ¬ (@LaxDoubleFunctor.ofMonObj.{u}
      (Type) _ _ Bool (MonTypeEquivalenceMon.inverse.obj (MonCat.of Bool)).mon).IsNormal :=
  @LaxDoubleFunctor.not_isNormal_ofMonObj_of_isEmpty_iso.{u}
    (Type) _ _ Bool (MonTypeEquivalenceMon.inverse.obj (MonCat.of Bool)).mon
    isEmpty_bool_iso_tensorUnit

/-- The lax double functor picking Mathlib's `Bool` monoid object does not preserve the canonical
companion of `𝟙`. -/
theorem isEmpty_companion_mapLoose_ofMonObj_bool :
    IsEmpty { C₀ : Companion (𝟙 (MonoidalDouble.star.{u} (Type))) //
      C₀.loose = (@LaxDoubleFunctor.ofMonObj.{u}
        (Type) _ _ Bool (MonTypeEquivalenceMon.inverse.obj (MonCat.of Bool)).mon).mapLoose
          (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  MonoidalDouble.isEmpty_companion_id_of_isEmpty_iso.{u} isEmpty_bool_iso_tensorUnit

/-- The lax double functor picking Mathlib's `Bool` monoid object does not preserve the canonical
conjoint of `𝟙`. -/
theorem isEmpty_conjoint_mapLoose_ofMonObj_bool :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} (Type))) //
      G₀.loose = (@LaxDoubleFunctor.ofMonObj.{u}
        (Type) _ _ Bool (MonTypeEquivalenceMon.inverse.obj (MonCat.of Bool)).mon).mapLoose
          (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  MonoidalDouble.isEmpty_conjoint_id_of_isEmpty_iso.{u} isEmpty_bool_iso_tensorUnit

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
  MonoidalDouble.isEmpty_companion_id_of_isEmpty_iso.{u} isEmpty_bool_iso_tensorUnit

/-- The oplax double functor picking the cartesian comonoid structure on `Bool` does not preserve
the canonical conjoint of `𝟙`. -/
theorem isEmpty_conjoint_mapLoose_ofComonObj_bool :
    IsEmpty { G₀ : Conjoint (𝟙 (MonoidalDouble.star.{u} (Type))) //
      G₀.loose = (@OplaxDoubleFunctor.ofComonObj.{u}
        (Type) _ _ Bool ((cartesianComon (Type)).obj Bool).comon).mapLoose
          (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) PUnit.unit } :=
  MonoidalDouble.isEmpty_conjoint_id_of_isEmpty_iso.{u} isEmpty_bool_iso_tensorUnit

end Examples.CompanionNormality

end TauCeti
