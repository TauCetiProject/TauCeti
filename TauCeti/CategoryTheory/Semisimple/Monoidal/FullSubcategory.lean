/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Semisimple.FullSubcategory
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing
import TauCeti.CategoryTheory.Linear.FullSubcategory.Finite

/-!
# Simple unit and fusion coefficients of a full monoidal subcategory

Let `C` be a monoidal category with zero morphisms, and let `P` be a property of objects which
contains the unit, is closed under tensor products, and whose inclusion `P.ι` preserves
monomorphisms. If the unit of `C` is simple, so is that of the full subcategory. If moreover `P` is
closed under subobjects and `C` is linear over a field, the fusion coefficients of the full
subcategory are those of `C`, along the identification
`CategoryTheory.ObjectProperty.simpleClassesEquiv` of its simple classes with the simple classes of
`C` which satisfy `P`. Neither statement needs semisimplicity.

Together with `CategoryTheory.ObjectProperty.isFiniteSemisimpleCategory_fullSubcategory`,
`CategoryTheory.ObjectProperty.fullRigidSubcategory`,
`CategoryTheory.ObjectProperty.finite_simpleClasses_fullSubcategory` and the finiteness of morphism
spaces (`CategoryTheory.ObjectProperty.finite_hom`), this shows that a full subcategory of a fusion
category is a fusion category if it contains the unit and is closed under tensor products, duals,
finite direct sums and direct summands.

## Main results

* `CategoryTheory.ObjectProperty.simple_tensorUnit_fullSubcategory`: the unit of the full
  subcategory is simple.
* `CategoryTheory.ObjectProperty.fusionCoeff_simpleClassesEquiv`: the fusion coefficients of the
  full subcategory are those of `C`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory TauCeti

/-- Let `P` contain the unit and be closed under tensor products, and let the inclusion of its full
subcategory preserve monomorphisms. If the unit of `C` is simple, so is the unit of the full
subcategory. -/
instance simple_tensorUnit_fullSubcategory {C : Type*} [Category* C] [HasZeroMorphisms C]
    [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal] [P.ι.PreservesMonomorphisms]
    [Simple (𝟙_ C)] : Simple (𝟙_ P.FullSubcategory) :=
  -- The underlying object of the unit of the full subcategory is the unit of `C`.
  simple_mk P.prop_unit

/-- **A full monoidal subcategory has the ambient fusion coefficients.** Let `C` be a monoidal
category which is linear over a field, let `P` contain the unit and be closed
under tensor products and subobjects, and let the inclusion of its full subcategory preserve
monomorphisms. The fusion coefficient of three simple classes of the full subcategory is that of the
corresponding simple classes of `C`. -/
@[simp]
theorem fusionCoeff_simpleClassesEquiv (k : Type*) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (P : ObjectProperty C)
    [P.IsMonoidal] [P.ι.PreservesMonomorphisms] [P.IsClosedUnderSubobjects]
    (S T U : SimpleClasses P.FullSubcategory) :
    fusionCoeff k (P.simpleClassesEquiv S : SimpleClasses C) (P.simpleClassesEquiv T)
      (P.simpleClassesEquiv U) = fusionCoeff k S T U := by
  rw [fusionCoeff_def, fusionCoeff_def, finrank_hom]
  -- The underlying object of `S.repr ⊗ T.repr` is `S.repr.obj ⊗ T.repr.obj`.
  exact (Linear.homCongr k (P.simpleClassesEquivReprIso S ⊗ᵢ P.simpleClassesEquivReprIso T)
    (P.simpleClassesEquivReprIso U)).finrank_eq

end CategoryTheory.ObjectProperty
