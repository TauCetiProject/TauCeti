/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Comp.Basic
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.TStructure

/-!
# Vanishing of the right derived functors of a composite in low degrees

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories, where `C` and `D`
have enough injectives, `G` is left exact and `F` sends injective objects to right acyclic objects
for `G`. If the right derived functors of `F` vanish at an object `X` in degrees below `a`, then so
do those of `F ⋙ G` (`CategoryTheory.Functor.isZero_rightDerived_comp_obj_of_lt`).

No uniform upper bound on the right derived functors of `G` is needed. This is the lower counterpart
of `CategoryTheory.Functor.isZero_rightDerived_comp_obj`, which bounds the right derived functors of
`F ⋙ G` from above in terms of upper bounds for those of `F` and `G`. If the right derived functors
of `F` at `X` vanish outside degree `a`, those of `F ⋙ G` in degrees `≥ a` are given by
`CategoryTheory.Functor.rightDerivedCompObjIsoOfOneRow`.

The vanishing theorem is adapted from Richard Eager’s unpublished Lean formalization of
Grassmannians.
-/

public section

open CategoryTheory DerivedCategory Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {E : Type*} [Category* E] [Abelian E]

/-- Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors of abelian categories, where `C` and `D`
have enough injectives, `G` is left exact and `F` sends injective objects to right acyclic objects
for `G`. If the right derived functors of `F` vanish at `X` in degrees below `a`, then so do those
of `F ⋙ G`. -/
theorem isZero_rightDerived_comp_obj_of_lt (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {X : C}
    {a : ℕ} (hX : ∀ q < a, IsZero ((F.rightDerived q).obj X)) {m : ℕ} (hm : m < a) :
    IsZero (((F ⋙ G).rightDerived m).obj X) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  let := HasDerivedCategory.standard E
  let Y := F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)
  have : Y.IsGE a := F.isGE_rightDerivedFunctorPlus_obj_singleFunctor_obj hX
  exact (Plus.isZero_homology_of_isGE (G.rightDerivedFunctorPlus.obj Y) a m (by lia)).of_iso
    ((F.rightDerivedCompPlusHomologyIso G
      (fun I hI ↦ (G.isRightAcyclic_iff _).2 ((G.rightAcyclic_iff _).1 (hFG I hI))) m).app X)

end CategoryTheory.Functor
