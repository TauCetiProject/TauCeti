/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The tensor product of a rigid preadditive category is additive

Let `C` be a preadditive monoidal category with binary biproducts. If every object of `C` has a
right dual, or every object has a left dual, then tensoring with a fixed object on either side has
an adjoint, so it preserves binary biproducts and is additive.

## Main results

* `TauCeti.monoidalPreadditive_of_rightRigid` and `TauCeti.monoidalPreadditive_of_leftRigid`: a
  right (resp. left) rigid preadditive category with binary biproducts is monoidal preadditive.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

variable (C : Type*) [Category* C] [Preadditive C] [HasBinaryBiproducts C] [MonoidalCategory C]

private theorem additive_of_isRightAdjoint {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] (F : D ⥤ D) [F.IsRightAdjoint] : F.Additive :=
  have : PreservesLimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsRightAdjoint F).rightAdjoint_preservesLimits
  have := F.preservesZeroMorphisms_of_isRightAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  F.additive_of_preservesBinaryBiproducts

private theorem additive_of_isLeftAdjoint {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] (F : D ⥤ D) [F.IsLeftAdjoint] : F.Additive :=
  have : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have := F.preservesZeroMorphisms_of_isLeftAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  F.additive_of_preservesBinaryBiproducts

/-- In a right rigid preadditive category with binary biproducts, the tensor product is additive in
both variables. -/
theorem monoidalPreadditive_of_rightRigid [RightRigidCategory C] : MonoidalPreadditive C :=
  have (X : C) : (tensorLeft X).Additive := additive_of_isRightAdjoint _
  have (X : C) : (tensorRight X).Additive := additive_of_isLeftAdjoint _
  monoidalPreadditive_of_additive C

/-- In a left rigid preadditive category with binary biproducts, the tensor product is additive in
both variables. -/
theorem monoidalPreadditive_of_leftRigid [LeftRigidCategory C] : MonoidalPreadditive C :=
  have (X : C) : (tensorLeft X).Additive := additive_of_isLeftAdjoint _
  have (X : C) : (tensorRight X).Additive := additive_of_isRightAdjoint _
  monoidalPreadditive_of_additive C

end TauCeti
