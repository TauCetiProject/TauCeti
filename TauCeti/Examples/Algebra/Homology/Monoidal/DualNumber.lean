/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Stalk
public import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.Homology.Monoidal.KFlat.Triangulated

/-!
# Tensoring the crossing-free unknot over the dual numbers

After forgetting quantum gradings the based unknot is the free rank-one module
over the dual numbers. Its derived tensor square identifies with it by multiplication.
A zero factor annihilates the derived tensor in either variable.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open ZeroObject
open scoped MonoidalCategory TensorProduct

universe u w

namespace TauCeti

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} (DualNumber R))]

local notation "W" => DualNumber R
local notation "U" => ModuleCat.of W W
local notation "X" => CategoryTheory.Functor.obj (singleFunctor (ModuleCat W) 0) U

/-- The derived tensor of two unknot stalks is identified with the unknot by
the map sending a pure tensor to the product of its factors. -/
theorem exists_mul_isIso_derivedTensor_dualNumber :
    ∃ (m : U ⊗ U ⟶ U), (∀ a b : W, m (a ⊗ₜ[W] b) = a * b) ∧
      IsIso ((derivedTensorSingleIso U U 0 0).hom ≫ (singleFunctor _ 0).map m :
        ((derivedTensor (ModuleCat W)).obj X).obj X ⟶ X) :=
  -- The regular module U is the tensor unit of ModuleCat W by definition.
  ⟨(λ_ U).hom, fun a b ↦
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := U) a b).trans (smul_eq_mul a b),
    by infer_instance⟩

example : IsZero (((derivedTensor _).obj X).obj 0) :=
  ((derivedTensor _).obj X).map_isZero (isZero_zero _)

example : IsZero (((derivedTensor (ModuleCat W)).obj 0).obj X) :=
  ((derivedTensor _).flip.obj X).map_isZero (isZero_zero _)

end TauCeti
