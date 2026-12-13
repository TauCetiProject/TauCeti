/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible

/-!
# Colimits of homological complexes

Mathlib's `Mathlib.Algebra.Homology.HomologicalComplexLimits` computes colimits of homological
complexes degreewise, one shape at a time: a category with colimits of shape `J` gives homological
complexes with colimits of shape `J`. This file packages these into the size-bounded class: a
category with colimits of size `(w, w')` gives homological complexes with colimits of size
`(w, w')` (`HomologicalComplex.hasColimitsOfSize`). Constructions stated for a category with all
small colimits, such as the K-presheaf of germs of a presheaf, then apply to presheaves of
complexes.

It also records that, in an abelian category whose colimits of shape `J` are exact, the homology
functors of homological complexes preserve colimits of shape `J`
(`HomologicalComplex.preservesColimitsOfShape_homologyFunctor`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

universe w w' v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)

/-- Homological complexes in a category with colimits of size `(w, w')` have colimits of that
size, computed degreewise. -/
instance hasColimitsOfSize [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (HomologicalComplex C c) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- In an abelian category whose colimits of shape `J` exist and are exact, the homology functor of
homological complexes in degree `i` preserves colimits of shape `J`: it is isomorphic to the
homology of the short complex at `i` (`HomologicalComplex.homologyFunctorIso`), and both forming
that short complex and taking its homology preserve these colimits. -/
instance preservesColimitsOfShape_homologyFunctor {A : Type*} [Category* A] [Abelian A]
    {J : Type*} [Category* J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (homologyFunctor A c i) :=
  preservesColimitsOfShape_of_natIso (homologyFunctorIso A c i).symm

end HomologicalComplex
