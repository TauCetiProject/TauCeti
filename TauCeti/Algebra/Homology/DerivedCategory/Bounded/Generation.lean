/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation

/-!
# Generation by cohomology objects

A cohomologically bounded complex is an iterated extension of its cohomology objects
placed in the corresponding degrees. In particular, degree-zero stalks generate the
bounded part of the unbounded derived category under shifts and extensions.

A bounded complex is also an iterated extension of its terms, so a class of objects of the derived
category that is closed under isomorphisms, shifts and extensions, and contains the terms placed in
degree zero, contains the complex
(`CategoryTheory.ObjectProperty.prop_Q_obj_of_bounded`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
  [P.IsTriangulatedClosed₂]

/-- If all cohomology objects, placed in their degrees, belong to a class closed under
extensions and isomorphisms, then so does the bounded complex. -/
lemma _root_.CategoryTheory.ObjectProperty.prop_of_bounded_of_homology
    {X : DerivedCategory C} (hX : TStructure.t.bounded X)
    (h : ∀ i : ℤ, P ((singleFunctor C i).obj ((homologyFunctor C i).obj X))) : P X := by
  apply TStructure.t.prop_of_bounded_of_truncGELT P hX
  exact fun i ↦ P.prop_of_iso (truncGETruncLTIsoSingleFunctor X i).symm (h i)

/-- The thick closure of the degree-zero stalks contains every bounded object. -/
lemma _root_.TauCeti.DerivedCategory.bounded_le_triangEnvelope_singleFunctor :
    (TStructure.t (C := C)).bounded ≤ (singleFunctor C 0).essImage.triangEnvelope := by
  rw [essImage_singleFunctor_zero]
  exact TStructure.t.bounded_le_triangEnvelope_heart

/-- **Bounded complexes are built from their terms.** A class of objects of the derived category
that is closed under isomorphisms, shifts and extensions, and contains every term of a bounded
complex, placed in degree zero, contains the complex. The analogue for the bounded homotopy category
is `TauCeti.HomotopyCategory.Bounded.prop_quotient_obj`. -/
lemma _root_.CategoryTheory.ObjectProperty.prop_Q_obj_of_bounded
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    [P.IsStableUnderShift ℤ] [P.IsTriangulatedClosed₂]
    {K : CochainComplex C ℤ} (hK : CochainComplex.bounded C K)
    (h : ∀ n, P ((singleFunctor C 0).obj (K.X n))) : P (Q.obj K) := by
  -- The terms above an upper bound of `K` are zero, so `P` contains a zero object.
  obtain ⟨-, b, -, _⟩ := (CochainComplex.bounded_iff C K).1 hK
  have : P.ContainsZero := ⟨_, (singleFunctor C 0).map_isZero
    (K.isZero_of_isStrictlyLE b (b + 1) (by lia)), h (b + 1)⟩
  have : P.IsTriangulated := {}
  -- Pull `P` back to the bounded homotopy category. This generalizes the original proof of
  -- `TauCeti.DerivedDeRham.IsPerfect.isCompactForCoproducts` from the class of compact objects.
  let F : TauCeti.HomotopyCategory.Bounded C ⥤ DerivedCategory C :=
    TauCeti.HomotopyCategory.Bounded.ι C ⋙ Qh
  have hF := TauCeti.HomotopyCategory.Bounded.prop_quotient_obj (P.inverseImage F) ⟨K, hK⟩
    fun n ↦ P.prop_of_iso ((singleFunctorIsoCompQh C 0).app _ ≪≫ Qh.mapIso
      ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso C 0).symm.app (K.X n))) (h n)
  exact P.prop_of_iso (Qh.mapIso
    ((TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).app ⟨K, hK⟩) ≪≫
      (quotientCompQhIso C).app K) hF

end DerivedCategory
