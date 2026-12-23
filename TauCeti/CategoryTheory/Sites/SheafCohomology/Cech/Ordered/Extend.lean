/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.Basic

/-!
# Extension of ordered Čech complexes to integer degrees

The ordered Čech complex of a finite family, extended by zero, has vanishing terms in negative
degrees and in degrees at least the size of the index type.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {ι : Type w} (U : ι → C)

/-- The ordered Čech complex of a finite family, extended by zero to the integers, vanishes in
negative degrees and in degrees at least the number of members. -/
lemma isZero_strictMonoCechComplexFunctor_obj_extend_X [HasFiniteProducts C] [Preorder ι]
    [Finite ι] {B : Type*} [Category* B] [Preadditive B] [HasProducts.{w} B] [HasZeroObject B]
    (P : Cᵒᵖ ⥤ B) (p : ℤ) (hp : p < 0 ∨ Nat.card ι ≤ p) :
    IsZero ((((strictMonoCechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat).X p) := by
  by_cases h0 : 0 ≤ p
  · exact IsZero.of_iso (isZero_strictMonoCechComplexFunctor_obj_X U (n := p.toNat) (by omega) P)
      (((strictMonoCechComplexFunctor U).obj P).extendXIso ComplexShape.embeddingUpNat
        (i := p.toNat) (by simpa using Int.toNat_of_nonneg h0))
  · exact ((strictMonoCechComplexFunctor U).obj P).isZero_extend_X _ p fun i hi ↦ by
      -- the nonnegative-grading embedding sends a natural number to its integer cast
      change (i : ℤ) = p at hi
      omega

end TauCeti.CategoryTheory
