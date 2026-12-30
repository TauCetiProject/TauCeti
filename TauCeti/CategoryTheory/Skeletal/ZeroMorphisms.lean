/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Skeletal

/-!
# Zero morphisms of the skeleton

The skeleton of a category with zero morphisms has zero morphisms, namely those of the underlying
objects. This is the case of the fully faithful functor from the skeleton to the category in
Mathlib's `CategoryTheory.Functor.FullyFaithful.hasZeroMorphisms`.

## Main definitions

* `CategoryTheory.Skeleton.instHasZeroMorphisms`: the zero morphisms of the skeleton, with
  `CategoryTheory.Skeleton.zero_hom`.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The zero morphisms of the skeleton are those of the underlying objects. -/
noncomputable instance Skeleton.instHasZeroMorphisms : HasZeroMorphisms (Skeleton C) :=
  (fullyFaithfulInducedFunctor Quotient.out).hasZeroMorphisms

/-- The morphism of `C` underlying a zero morphism of the skeleton is zero. -/
@[simp]
theorem Skeleton.zero_hom (X Y : Skeleton C) : (0 : X ⟶ Y).hom = 0 :=
  (fullyFaithfulInducedFunctor Quotient.out).map_preimage (X := X) (Y := Y) 0

end CategoryTheory
