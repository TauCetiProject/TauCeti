/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Functors that preserve finite coproducts

A functor that preserves finite coproducts also preserves the coproduct of a family of objects of
any size, if only finitely many members are not zero objects
(`CategoryTheory.Limits.preservesColimit_of_finite_setOf_not_isZero`).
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

end CategoryTheory
