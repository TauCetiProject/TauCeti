/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Subfunctor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Comma.Over

/-!
# Proper flat families of closed subschemes

For `g : P ⟶ S`, the ideals on `T ×ₛ P` cutting out subschemes proper and flat over `T`
form the subfunctor `properFlatSubfunctor g` of `baseChangeIdealSheafFunctor g`.
It receives the classes of a proper flat relation before one chooses a degree or a
Hilbert polynomial. We do not assume or prove that this subfunctor is representable.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

universe u

/-- The subfunctor of ideal sheaves whose closed subschemes are proper and flat over the test
scheme, with no restriction on degree. -/
def properFlatSubfunctor {S P : Scheme.{u}} (g : P ⟶ S) :
    Subfunctor (baseChangeIdealSheafFunctor g) where
  obj T := {I | IsProper (I.subschemeι ≫ pullback.fst T.unop.hom g) ∧
    Flat (I.subschemeι ≫ pullback.fst T.unop.hom g)}
  map {T U} φ I hI := by
    have H := I.isPullback_subschemeMap_comap (pullback.fst T.unop.hom g)
      (Over.isPullback_pullback_map_left g φ.unop)
    exact ⟨MorphismProperty.of_isPullback H hI.1, MorphismProperty.of_isPullback H hI.2⟩

/-- Membership in the proper flat subfunctor is equivalent to the two projection properties. -/
@[simp]
theorem mem_properFlatSubfunctor_obj_iff {S P : Scheme.{u}} {g : P ⟶ S} {T : (Over S)ᵒᵖ}
    {I : (baseChangeIdealSheafFunctor g).obj T} :
    I ∈ (properFlatSubfunctor g).obj T ↔
      IsProper (I.subschemeι ≫ pullback.fst T.unop.hom g) ∧
        Flat (I.subschemeι ≫ pullback.fst T.unop.hom g) :=
  Iff.rfl

end TauCeti.AlgebraicGeometry
