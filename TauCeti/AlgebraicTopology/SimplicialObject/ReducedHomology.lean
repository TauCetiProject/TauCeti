/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Algebra.Category.ModuleCat.ReducedFree
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# The reduced homology of a simplicial pointed set

The reduced chains of a simplicial pointed set `X`, with coefficients in a ring `k`, are the reduced
free `k`-modules on the pointed sets `Xₙ`, with the alternating sum of the faces as differential.
Their homology is the reduced homology of `X`. The reduced homology of a cyclic pointed set is that
of its underlying simplicial pointed set.

## Main definitions

* `CategoryTheory.SimplicialObject.reducedHomology k n`: the reduced homology in degree `n`, as a
  functor on simplicial pointed sets.

Reduced homology preserves the colimits of every shape whose colimits of `k`-modules are exact, such
as coproducts and filtered colimits.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace CategoryTheory.SimplicialObject

variable (k : Type u) [Ring k] (n : ℕ)

/-- The reduced homology in degree `n`, with coefficients in `k`, of a simplicial pointed set: the
homology of the chain complex of its reduced free `k`-modules with the alternating sum of the faces
as differential. -/
abbrev reducedHomology : SimplicialObject Pointed.{u} ⥤ ModuleCat.{u} k :=
  ((SimplicialObject.whiskering _ _).obj (ModuleCat.reducedFree k) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _) ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Reduced homology preserves the colimits of every shape whose colimits of modules are exact. -/
instance {J : Type*} [Category* J] [HasColimitsOfShape J Pointed.{u}]
    [HasColimitsOfShape J (ModuleCat.{u} k)] [HasExactColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J (reducedHomology k n) :=
  have : PreservesColimitsOfShape J ((SimplicialObject.whiskering _ _).obj
      (ModuleCat.reducedFree k) ⋙ AlgebraicTopology.alternatingFaceMapComplex _) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun m ↦
      -- By definition, the term of degree `m` is the reduced free module on the `m`-simplices.
      inferInstanceAs (PreservesColimitsOfShape _
        ((evaluation _ Pointed.{u}).obj (op ⦋m⦌) ⋙ ModuleCat.reducedFree k))
  comp_preservesColimitsOfShape _ _

end CategoryTheory.SimplicialObject
