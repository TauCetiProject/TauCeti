/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct

/-!
# Simplicial homology preserves exact colimits

The simplicial chain complex of a simplicial set `X`, with coefficients in an object `R` of an
abelian category `A`, commutes with all colimits in `X`. The homology of chain complexes in `A`
commutes with the colimits of shape `J` if these are exact in `A`. Hence so does simplicial homology
with coefficients in `R`. For instance, it commutes with filtered colimits when `A` is the category
of modules over a ring.

## Main results

* `SSet.preservesColimitsOfShape_homologyFunctor`: simplicial homology preserves the colimits of
  every shape whose colimits are exact in the category of coefficients.
-/

public section

open CategoryTheory Limits

universe w v u v' u'

namespace SSet

/-- Simplicial homology with coefficients in an object of an abelian category `A` preserves the
colimits of every shape `J` whose colimits are exact in `A`. -/
instance preservesColimitsOfShape_homologyFunctor {A : Type u} [Category.{v} A] [Abelian A]
    [HasCoproducts.{w} A] {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J (Type w)]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (R : A) (n : ℕ) :
    PreservesColimitsOfShape J (homologyFunctor.{w} R n) :=
  -- By definition `X.homology R n` is the homology of `X.chainComplex R` in degree `n`, and
  -- likewise for morphisms.
  let e : (chainComplexFunctor.{w} A).obj R ⋙ HomologicalComplex.homologyFunctor A _ n ≅
      homologyFunctor R n := Iso.refl _
  preservesColimitsOfShape_of_natIso e

end SSet
