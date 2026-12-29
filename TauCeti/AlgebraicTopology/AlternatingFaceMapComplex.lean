/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Colimits and the alternating face map complex

The terms of the alternating face map complex of a simplicial object are the terms of the simplicial
object. Colimits of simplicial objects and of complexes are computed degreewise, so the functor
`AlgebraicTopology.alternatingFaceMapComplex` preserves the colimits of every shape for which the
category of terms has colimits.
-/

public section

open CategoryTheory Limits

namespace AlgebraicTopology

/-- The alternating face map complex preserves colimits, which are computed degreewise. -/
instance {C : Type*} [Category* C] [Preadditive C] {J : Type*} [Category* J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (alternatingFaceMapComplex C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    -- The term of degree `n` of the complex is that of the simplicial object by definition.
    inferInstanceAs (PreservesColimitsOfShape _
      ((evaluation _ C).obj (Opposite.op (SimplexCategory.mk n))))

end AlgebraicTopology
