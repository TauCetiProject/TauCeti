/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Functors that preserve finite coproducts

Let `F : C ⥤ D` be a functor that preserves finite coproducts. In particular it preserves initial
objects. This file shows two consequences for zero objects and zero morphisms.

## Main results

* `CategoryTheory.Limits.preservesColimit_of_finite_setOf_not_isZero`: `F` preserves the coproduct
  of a family of objects, of any size, if only finitely many members are not zero objects.
* `CategoryTheory.Functor.preservesZeroMorphisms_of_preservesFiniteCoproducts`: `F` preserves zero
  morphisms if `C` and `D` have zero morphisms and `C` has an initial object.
-/

public section

namespace CategoryTheory

open Limits

/-- A functor that preserves finite coproducts preserves the coproduct of every family with only
finitely many members that are not zero objects. -/
theorem Limits.preservesColimit_of_finite_setOf_not_isZero {C D J : Type*} [Category* C]
    [Category* D] (F : C ⥤ D) [PreservesFiniteCoproducts F] (f : J → C)
    (hf : {j | ¬ IsZero (f j)}.Finite) : PreservesColimit (Discrete.functor f) F where
  preserves {c} hc := by
    have : Finite {j | ¬ IsZero (f j)} := hf
    -- The nonzero members already have coproduct `c.pt`, and `F` preserves this finite coproduct.
    have h := isColimitCofanMkObjOfIsColimit F _ _ (Cofan.isColimitRestrictOfIsInitial c hc
      {j | ¬ IsZero (f j)} fun j hj ↦ (not_not.mp hj).isInitial)
    refine ⟨(isColimitMapCoconeCofanMkEquiv F f fun j ↦ c.ι.app ⟨j⟩).symm ?_⟩
    classical
    refine Cofan.IsColimit.mk _ (fun t ↦ Cofan.IsColimit.desc h fun j ↦ t.inj j) (fun t j ↦ ?_)
      fun t m hm ↦ Cofan.IsColimit.hom_ext h _ _ fun j ↦ ?_
    · by_cases hj : IsZero (f j)
      · exact (IsInitial.isInitialObj F _ hj.isInitial).hom_ext _ _
      · exact Cofan.IsColimit.fac h (fun j ↦ t.inj j) ⟨j, hj⟩
    · exact (hm j).trans (Cofan.IsColimit.fac h (fun j ↦ t.inj j) j).symm

/-- A functor that preserves finite coproducts preserves zero morphisms, if its source and target
have zero morphisms and its source has an initial object. The initial object is then a zero object,
and the functor maps it to a zero object. -/
theorem Functor.preservesZeroMorphisms_of_preservesFiniteCoproducts {C D : Type*} [Category* C]
    [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D] [HasInitial C] (F : C ⥤ D)
    [PreservesFiniteCoproducts F] : F.PreservesZeroMorphisms :=
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasZeroObject D := (initialIsInitial.isInitialObj F (⊥_ C)).isZero.hasZeroObject
  Functor.preservesZeroMorphisms_of_preserves_initial_object

end CategoryTheory
