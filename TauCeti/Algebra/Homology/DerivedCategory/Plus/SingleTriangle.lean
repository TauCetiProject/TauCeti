/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Lift

/-!
# Short exact triangles in the bounded below derived category

A short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category gives a distinguished
triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` of single complexes in the derived category (Mathlib's
`CategoryTheory.ShortComplex.ShortExact.singleTriangle`). Its objects are bounded below, so it
lifts to the bounded below derived category `DerivedCategory.Plus`
(`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle`, an instance of
`CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle`), where it is still distinguished
(`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle_distinguished`). Functors defined only
on the bounded below derived category, such as Mathlib's right derived functors
`CategoryTheory.Functor.rightDerivedFunctorPlus`, can therefore be applied to it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex A}

/-- The triangle of bounded below single objects associated with a short exact sequence: the
lift `CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle` of the derived single triangle to
the bounded below derived category. -/
noncomputable abbrev plusSingleTriangle (hS : S.ShortExact) : Triangle (DerivedCategory.Plus A) :=
  hS.liftSingleTriangle _ (fun _ ↦ ⟨0, inferInstance⟩)

/-- The bounded below single triangle of a short exact sequence is distinguished. -/
lemma plusSingleTriangle_distinguished (hS : S.ShortExact) :
    hS.plusSingleTriangle ∈ distTriang (DerivedCategory.Plus A) :=
  hS.liftSingleTriangle_distinguished _ _

end CategoryTheory.ShortComplex.ShortExact
