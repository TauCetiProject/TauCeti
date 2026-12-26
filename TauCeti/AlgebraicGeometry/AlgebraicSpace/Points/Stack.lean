/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Basic
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.AlgebraicGeometry.Stack.PointSet

/-!
# The points of an algebraic space as a stack

An fppf sheaf `F` on schemes, for instance an algebraic space, defines a stack in setoids
`StackInGroupoids.ofSheaf F`. This file shows that the points of this stack, classes of objects over
spectra of fields up to isomorphism over a common extension, are the points `Spaces.pointSet F` of
`F`: isomorphisms in the fibres of the stack are equalities of sections of `F`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofStackEquiv`: the bijection between the points of the
  stack of `F` and the points of `F`; `Spaces.pointSet.ofStackEquiv_pointSetMap` is its naturality.

## References

* [Stacks Project, Definition 66.4.1](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Definition 100.4.2](https://stacks.math.columbia.edu/tag/04XG)
-/

public noncomputable section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.Spaces.pointSet

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

variable {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}

/-- The points of the stack in setoids of an fppf sheaf `F` are the points of `F`. -/
def ofStackEquiv (F : Sheaf Scheme.fppfTopology.{u} (Type u)) :
    (ofSheaf F).toSchPseudofunctor.pointSet ≃ pointSet F.obj :=
  ofPresheafEquiv F.obj

@[simp]
theorem ofStackEquiv_toPoint (x : (ofSheaf F).toSchPseudofunctor.FieldValuedObject) :
    ofStackEquiv F x.toPoint = mk (ofSheaf.objEquiv F _ x.obj) := by
  rw [ofSheaf.objEquiv_def]
  exact ofPresheafEquiv_toPoint x

/-- The bijection between the points of the stack of `F` and the points of `F` is natural
in `F`. -/
@[simp]
theorem ofStackEquiv_pointSetMap (α : F ⟶ G) (p : (ofSheaf F).toSchPseudofunctor.pointSet) :
    ofStackEquiv G (pointSetMap (ofSheafMap α) p) = map α.hom (ofStackEquiv F p) := by
  rw [ofSheafMap_def]
  exact ofPresheafEquiv_pointSetMap α.hom p

end TauCeti.AlgebraicGeometry.Spaces.pointSet
