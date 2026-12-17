/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.CategoryTheory.Generator.Basic

import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# The rational circle as an injective cogenerator of abelian groups

The character module `P⁺ = Hom_ℤ(P, ℚ ⧸ ℤ)` of an abelian group `P` (Mathlib's
`CharacterModule P`, with `ℚ ⧸ ℤ` realized as `AddCircle (1 : ℚ)`) is identified with the morphisms
from `P` to the rational circle in `ModuleCat ℤ`, lifted to the universe of `P`
(`ModuleCat.homULiftAddCircleAddEquiv`). The lifted rational circle is an injective cogenerator of
`ModuleCat ℤ` (`ModuleCat.injective_uliftAddCircle`, `ModuleCat.isCoseparator_uliftAddCircle`): it
is injective because it is divisible, and it detects nonzero morphisms because characters separate
the points of an abelian group (`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`).

This is the coefficient module through which Lambek's duality between flat and injective modules is
expressed by character modules.
-/

public section

open CategoryTheory

universe u

namespace ModuleCat

/-- The characters of an abelian group `P` are the morphisms from `P` to the rational circle
`ℚ ⧸ ℤ` in `ModuleCat ℤ`, lifted to the universe of `P`. -/
def homULiftAddCircleAddEquiv (P : ModuleCat.{u} ℤ) :
    (P ⟶ ModuleCat.of ℤ (ULift.{u} (AddCircle (1 : ℚ)))) ≃+ CharacterModule P where
  toFun φ := AddEquiv.ulift.toAddMonoidHom.comp φ.hom.toAddMonoidHom
  invFun χ := ModuleCat.ofHom
    { toFun p := ULift.up (χ p)
      map_add' p q := ULift.ext (map_add χ p q)
      map_smul' n p := ULift.ext (by simpa using map_intCast_smul χ ℤ ℤ n p) }
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_add' _ _ := (rfl)

/-- The character attached to a morphism into the lifted rational circle is its composite with
`ULift.down`. -/
@[simp]
theorem homULiftAddCircleAddEquiv_apply (P : ModuleCat.{u} ℤ)
    (φ : P ⟶ ModuleCat.of ℤ (ULift.{u} (AddCircle (1 : ℚ)))) (p : P) :
    homULiftAddCircleAddEquiv P φ p = (φ p).down :=
  (rfl)

/-- The morphism into the lifted rational circle attached to a character lifts its values. -/
@[simp]
theorem homULiftAddCircleAddEquiv_symm_apply_down (P : ModuleCat.{u} ℤ) (χ : CharacterModule P)
    (p : P) : ((homULiftAddCircleAddEquiv P).symm χ p).down = χ p :=
  (rfl)

/-- The rational circle `ℚ ⧸ ℤ`, lifted to any universe, is an injective `ℤ`-module, since it is
divisible. -/
instance injective_uliftAddCircle :
    Injective (ModuleCat.of ℤ (ULift.{u} (AddCircle (1 : ℚ)))) :=
  Module.injective_object_of_injective_module ℤ _ (inj := Module.ulift_injective_of_injective ℤ
    (Module.Baer.injective (Module.Baer.of_isDivisibleBy (AddCircle (1 : ℚ)))))

/-- The rational circle `ℚ ⧸ ℤ`, lifted to any universe, is a coseparator of `ModuleCat ℤ`: a
morphism whose composites with all morphisms into it vanish is zero, since characters separate
points. -/
theorem isCoseparator_uliftAddCircle :
    IsCoseparator (ModuleCat.of ℤ (ULift.{u} (AddCircle (1 : ℚ)))) := by
  refine (Preadditive.isCoseparator_iff _).2 fun X Y f hf ↦ ?_
  ext x
  by_contra hx
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  exact hχ (congrArg ULift.down
    (ConcreteCategory.congr_hom (hf ((homULiftAddCircleAddEquiv Y).symm χ)) x))

end ModuleCat
