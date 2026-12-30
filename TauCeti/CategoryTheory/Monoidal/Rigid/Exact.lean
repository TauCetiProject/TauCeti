/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive

/-!
# Exactness of the tensor product with an object that has a right dual

If `Y` has a right dual `Y'`, then `Y ⊗ -` is right adjoint to `Y' ⊗ -`, so it preserves limits.
Hence it is additive, and in an abelian category it is exact as soon as it preserves epimorphisms.
The tensor product is not assumed to be additive. Dually `- ⊗ Y` is left adjoint to `- ⊗ Y'`, hence
additive. So in a preadditive category with binary products in which every object has a right dual,
the tensor product is additive in both variables.

## Main results

* `CategoryTheory.ExactPairing.additive_tensorLeft`: `Y ⊗ -` is additive.
* `CategoryTheory.ExactPairing.preservesHomology_tensorLeft`: if `Y ⊗ -` preserves epimorphisms,
  then it is exact.
* `CategoryTheory.RightRigidCategory.monoidalPreadditive`: a right rigid preadditive category with
  binary products is monoidal preadditive.
-/

public section

open CategoryTheory.MonoidalCategory CategoryTheory.Limits

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] (Y Y' : C) [ExactPairing Y Y']

include Y' in
/-- The tensor product with an object `Y` that has a right dual `Y'` is a right adjoint, hence
additive. -/
theorem additive_tensorLeft [Preadditive C] [HasBinaryProducts C] : (tensorLeft Y).Additive := by
  have := (tensorLeftAdjunction Y Y').isRightAdjoint
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft Y) :=
    (tensorLeftAdjunction Y Y').rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

include Y' in
/-- The tensor product with an object `Y` that has a right dual `Y'` is a right adjoint, hence left
exact. So it is exact as soon as it preserves epimorphisms. -/
theorem preservesHomology_tensorLeft [Abelian C] [(tensorLeft Y).Additive]
    [(tensorLeft Y).PreservesEpimorphisms] : (tensorLeft Y).PreservesHomology :=
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft Y) :=
    (tensorLeftAdjunction Y Y').rightAdjoint_preservesLimits
  (tensorLeft Y).preservesHomology_of_preservesEpis_and_kernels

end CategoryTheory.ExactPairing

namespace CategoryTheory.RightRigidCategory

/-- **The tensor product of a right rigid preadditive category with binary products is additive**:
since every object has a right dual, `X ⊗ -` is a right adjoint and `- ⊗ X` is a left adjoint. Left
duals are not needed. -/
theorem monoidalPreadditive (C : Type*) [Category* C] [Preadditive C] [HasBinaryProducts C]
    [MonoidalCategory C] [RightRigidCategory C] : MonoidalPreadditive C := by
  have : HasBinaryBiproducts C := .of_hasBinaryProducts
  have (X : C) : (tensorLeft X).Additive := ExactPairing.additive_tensorLeft X Xᘁ
  have (X : C) : (tensorRight X).Additive :=
    have := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorRight X)
    Functor.additive_of_preservesBinaryBiproducts _
  exact TauCeti.monoidalPreadditive_of_additive C

end CategoryTheory.RightRigidCategory
