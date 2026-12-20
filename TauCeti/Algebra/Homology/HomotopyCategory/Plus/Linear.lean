/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Linearity on bounded below complexes and their homotopy categories

The bounded below categories of cochain complexes and their homotopy categories are full
subcategories of the corresponding linear categories. The bounded below quotient functor,
the single-complex functors and the functors induced by linear additive functors are linear.
In particular, applying these functors to a scalar multiple of a chain map gives the same
scalar multiple of the image of the chain map.

## Reference

The bounded below scalar interface is adapted from PR 184 of HodgeConjecture, at
<https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Lemmas/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus.lean>.
-/

public section

open CategoryTheory Limits

namespace HomotopyCategory.Plus

variable (R : Type*) (C : Type*) [Category* C] [Preadditive C]

/-- The quotient from bounded below cochain complexes to their homotopy category is linear. -/
instance quotient_linear [Semiring R] [Linear R C] : (quotient C).Linear R := by
  have : (quotient C ⋙ ι C).Linear R :=
    Functor.linear_of_iso R (quotientCompιIso C).symm
  exact Functor.linear_of_comp_faithful R _ (ι C)

/-- The bounded below homotopy category single-complex functor is linear. -/
instance singleFunctor_linear [Semiring R] [Linear R C] [HasZeroObject C] (n : ℤ) :
    (singleFunctor C n).Linear R := by
  have : (CochainComplex.singleFunctor C n).Linear R := by
    constructor
    intro X Y f r
    change (HomologicalComplex.single C (.up ℤ) n).map (r • f) =
      r • (HomologicalComplex.single C (.up ℤ) n).map f
    ext
    simp [HomologicalComplex.single]
  have : (HomotopyCategory.singleFunctor C n).Linear R :=
    inferInstanceAs ((CochainComplex.singleFunctor C n ⋙
      HomotopyCategory.quotient C (.up ℤ)).Linear R)
  have : (singleFunctor C n ⋙ ι C).Linear R :=
    Functor.linear_of_iso R (singleFunctorCompιIso C n).symm
  exact Functor.linear_of_comp_faithful R _ (ι C)

end HomotopyCategory.Plus

namespace CategoryTheory.Functor

variable (R : Type*) [Semiring R]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  (F : C ⥤ D) [F.Additive] [F.Linear R]

/-- An additive linear functor induces a linear functor on bounded below cochain complexes. -/
instance mapCochainComplexPlus_linear : F.mapCochainComplexPlus.Linear R := by
  have : (F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D).Linear R :=
    Functor.linear_of_iso R F.mapCochainComplexPlusCompι.symm
  exact Functor.linear_of_comp_faithful R _ (CochainComplex.Plus.ι D)

/-- An additive linear functor induces a linear functor on bounded below homotopy categories. -/
instance mapHomotopyCategoryPlus_linear : F.mapHomotopyCategoryPlus.Linear R := by
  have : (F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D).Linear R :=
    Functor.linear_of_iso R F.mapHomotopyCategoryPlusCompι.symm
  exact Functor.linear_of_comp_faithful R _ (HomotopyCategory.Plus.ι D)

end CategoryTheory.Functor
