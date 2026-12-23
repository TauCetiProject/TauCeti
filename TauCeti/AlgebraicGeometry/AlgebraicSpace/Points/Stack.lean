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

/-- The point of `F` given by a field-valued object of the stack of `F`. -/
private def ofFieldValuedObject (x : (ofSheaf F).toSchPseudofunctor.FieldValuedObject) :
    pointSet F.obj :=
  mk (ofSheaf.objEquiv F _ x.obj)

private theorem ofFieldValuedObject_eq_iff
    {x y : (ofSheaf F).toSchPseudofunctor.FieldValuedObject} :
    ofFieldValuedObject x = ofFieldValuedObject y ↔ x.Related y := by
  rw [ofFieldValuedObject, ofFieldValuedObject, mk_eq_mk_iff, FieldValuedObject.related_iff]
  refine exists_congr fun Ω ↦ exists_congr fun _ ↦ exists_congr fun i ↦ exists_congr fun j ↦ ?_
  rw [← ofSheaf.objEquiv_map_toFunctor_obj, ← ofSheaf.objEquiv_map_toFunctor_obj,
    EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h ↦ ⟨eqToIso h⟩, fun ⟨e⟩ ↦ (isDiscrete_ofSheaf_obj F _).eq_of_hom e.hom⟩

/-- The points of the stack in setoids of an fppf sheaf `F` are the points of `F`. -/
def ofStackEquiv (F : Sheaf Scheme.fppfTopology.{u} (Type u)) :
    (ofSheaf F).toSchPseudofunctor.pointSet ≃ pointSet F.obj :=
  .ofBijective (pointSetLift ofFieldValuedObject fun _ _ ↦ ofFieldValuedObject_eq_iff.2) <| by
    refine ⟨fun p q h ↦ ?_, fun p ↦ ?_⟩
    · induction p using pointSetInductionOn with | _ x =>
      induction q using pointSetInductionOn with | _ y =>
      rw [pointSetLift_toPoint, pointSetLift_toPoint] at h
      exact FieldValuedObject.toPoint_eq_iff.2 (ofFieldValuedObject_eq_iff.1 h)
    · induction p with | mk K x =>
      refine ⟨FieldValuedObject.toPoint ⟨K, (ofSheaf.objEquiv F _).symm x⟩, ?_⟩
      rw [pointSetLift_toPoint, ofFieldValuedObject, Equiv.apply_symm_apply]

@[simp]
theorem ofStackEquiv_toPoint (x : (ofSheaf F).toSchPseudofunctor.FieldValuedObject) :
    ofStackEquiv F x.toPoint = mk (ofSheaf.objEquiv F _ x.obj) :=
  pointSetLift_toPoint _ _ x

/-- The bijection between the points of the stack of `F` and the points of `F` is natural
in `F`. -/
@[simp]
theorem ofStackEquiv_pointSetMap (α : F ⟶ G) (p : (ofSheaf F).toSchPseudofunctor.pointSet) :
    ofStackEquiv G (pointSetMap (ofSheafMap α) p) = map α.hom (ofStackEquiv F p) := by
  induction p using pointSetInductionOn with | _ x =>
  simp

end TauCeti.AlgebraicGeometry.Spaces.pointSet
