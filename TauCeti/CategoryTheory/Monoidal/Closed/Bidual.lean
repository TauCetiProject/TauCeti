/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import TauCeti.CategoryTheory.Monoidal.Closed.Dualizable
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Biduality with an invertible target

For an invertible object `D`, `bidualIsoOfInvertible` compares the bidual with
respect to `D` with the bidual with respect to the unit. The compatibility of the comparison
with the two evaluation maps remains open. This is the object comparison
for the smooth case of Verdier duality in DiamondSixOperations S6.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  [BraidedCategory C] (A D : C)

/-- The transpose of evaluation into `D` with the two factors exchanged. -/
def doubleDualMapTo : A ⟶ ((A ⟶[C] D) ⟶[C] D) :=
  curry ((β_ (A ⟶[C] D) A).hom ≫ (ihom.ev A).app D)

/-- Uncurrying recovers evaluation after the exchange of factors. -/
@[simp]
theorem uncurry_doubleDualMapTo :
    uncurry (doubleDualMapTo A D) = (β_ (A ⟶[C] D) A).hom ≫ (ihom.ev A).app D :=
  uncurry_curry _

/-- For the unit, the map is the usual double-dual map. -/
@[simp]
theorem doubleDualMapTo_unit : doubleDualMapTo A (𝟙_ C) = doubleDualMap A := by
  apply uncurry_injective
  rw [uncurry_doubleDualMapTo, uncurry_doubleDualMap]

variable [IsInvertible D]

noncomputable section

/-- Use a left dual only for the dual-tensor comparison. -/
local instance chosenLeftDual : HasLeftDual D :=
  Classical.choice (IsInvertible.nonempty_hasLeftDual D)

/-- The chosen dual makes the dual-tensor comparison invertible at the target. -/
local instance : IsIso ((dualTensorIhom A).app D) :=
  isIso_dualTensorIhom_app_of_hasLeftDual A D

/-- The tensor adjunction of an invertible object has invertible unit. -/
instance _root_.CategoryTheory.MonoidalCategory.IsInvertible.isIso_ihom_coev_app (X : C) :
    IsIso ((ihom.coev D).app X) := by
  rw [← ihom.ihom_adjunction_unit]
  infer_instance

/-- Restrict along the dual-tensor comparison, move `D` to the left, and curry.
The tensor adjunction for `D` then identifies `[D,D]` with the unit. -/
noncomputable def bidualIsoOfInvertible :
    ((A ⟶[C] D) ⟶[C] D) ≅ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := by
  exact (asIso (pre ((dualTensorIhom A).app D))).app D ≪≫
    (asIso (pre (β_ D (A ⟶[C] 𝟙_ C)).hom)).app D ≪≫
    ihomCurryIso D (A ⟶[C] 𝟙_ C) D ≪≫
    (ihom (A ⟶[C] 𝟙_ C)).mapIso
      (asIso ((ihom.coev D).app (𝟙_ C)) ≪≫ (ihom D).mapIso (ρ_ D)).symm

/-- The comparison is precomposition followed by currying and cancellation. -/
theorem bidualIsoOfInvertible_hom :
    (bidualIsoOfInvertible A D).hom =
      (pre ((dualTensorIhom A).app D)).app D ≫
      (pre (β_ D (A ⟶[C] 𝟙_ C)).hom).app D ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).hom ≫
      (ihom (A ⟶[C] 𝟙_ C)).map
        ((ihom D).map (ρ_ D).inv ≫ inv ((ihom.coev D).app (𝟙_ C))) := (rfl)

/-- The inverse inserts the tensor adjunction unit and undoes currying and restriction. -/
theorem bidualIsoOfInvertible_inv :
    (bidualIsoOfInvertible A D).inv =
      (ihom (A ⟶[C] 𝟙_ C)).map ((ihom.coev D).app (𝟙_ C) ≫ (ihom D).map (ρ_ D).hom) ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).inv ≫
      ((asIso (pre (β_ D (A ⟶[C] 𝟙_ C)).hom)).app D).inv ≫
      ((asIso (pre ((dualTensorIhom A).app D))).app D).inv := by
  simp only [bidualIsoOfInvertible, Iso.trans_inv, Category.assoc, Functor.mapIso_inv,
    Iso.symm_inv, Iso.trans_hom, Functor.mapIso_hom]
  exact (rfl)

end

end TauCeti
