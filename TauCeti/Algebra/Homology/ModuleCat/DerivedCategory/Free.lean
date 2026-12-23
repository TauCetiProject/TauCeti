/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# The rank-one free stalk

Over any ring, maps from a rank-one free stalk to a stalk in the same degree
correspond additively to elements of the target module by evaluation at one.
-/

public section

open CategoryTheory DerivedCategory

universe u

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

local notation "U" => ModuleCat.of R R

variable (i : ℤ)

/-- Evaluation at one identifies maps from the free stalk to a stalk in the same degree
with elements of the target module. -/
noncomputable def homSingleSelfEquiv :
    ((singleFunctor _ i).obj U ⟶ (singleFunctor _ i).obj M) ≃+ M :=
  ((singleFunctor _ i).homLinearEquiv ℤ U M).symm.toAddEquiv.trans
    (ModuleCat.homSelfLinearEquiv ℤ M).toAddEquiv

/-- On a stalk map, the equivalence evaluates the underlying module map at one. -/
@[simp]
lemma homSingleSelfEquiv_map (f : U ⟶ M) :
    homSingleSelfEquiv R M i ((singleFunctor _ i).map f) = f.hom 1 := by
  simp [homSingleSelfEquiv]

/-- The inverse takes an element to the stalk map sending one to that element. -/
@[simp]
lemma homSingleSelfEquiv_symm_apply (m : M) :
    (homSingleSelfEquiv R M i).symm m =
      (singleFunctor _ i).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) := by
  apply (homSingleSelfEquiv R M i).injective
  simp

end TauCeti
