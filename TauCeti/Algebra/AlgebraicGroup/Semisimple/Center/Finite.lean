/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Connected
import TauCeti.Algebra.AlgebraicGroup.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Center.Descent
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# The center of a semisimple group is finite

The scheme-theoretic center of a semisimple affine group is finite over its ground field,
including in positive characteristic, where it can be nonreduced. This is the finiteness
input for the central isogeny from a semisimple group to its adjoint form.

Over the algebraic closure, the reduced center is smooth. Its identity component is a smooth
connected central subgroup of the ambient semisimple group, hence trivial. Finiteness of
the component group and of the nilpotent thickening then gives finiteness of the full center;
finiteness descends to the ground field.

Over an algebraically closed field the points of the scheme-theoretic center are the elements of the
center of the group of points, so the latter is a finite group. Hence a semisimple closed subgroup
of an affine group has only finitely many points that are central in the ambient group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
* T. A. Springer, *Linear Algebraic Groups*, §8.1.
-/

public section

open CategoryTheory
open TauCeti.FiniteTypeCommHopfAlgCat

namespace TauCeti.semisimpleCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

private theorem reducedCenter_identityComponent_eq_augmentation
    (hH : semisimpleCommHopfAlgProperty k H) :
    HopfAlgebra.identityComponentHopfIdeal
        (k := AlgebraicClosure k)
        (H := CommHopfAlgCat.reducedCenterCoordinateHopfAlgebra
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj) =
      HopfIdeal.augmentation (AlgebraicClosure k)
        (CommHopfAlgCat.reducedCenterCoordinateHopfAlgebra
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj) := by
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  exact (identityComponentHopfIdeal_reducedCenterCoordinateHopfAlgebra_eq_augmentation_iff G).mpr
    (hH.eq_augmentation_of_isCentral _ (isCentral_reducedConnectedCenterDefiningIdeal G)
      (geometricallyConnected_reducedConnectedCenter G) (smooth_reducedConnectedCenter G))

/-- The scheme-theoretic center of a semisimple affine group is finite over its ground field.
No restriction on the characteristic or reducedness of the center is needed. -/
theorem moduleFinite_centerCoordinate (hH : semisimpleCommHopfAlgProperty k H) :
    Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj) := by
  apply (CommHopfAlgCat.moduleFinite_centerCoordinate_baseChange_iff
    (K := AlgebraicClosure k) H.obj).mp
  exact moduleFinite_centerCoordinate_of_reducedCenter_identityComponent_eq_augmentation
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
      (reducedCenter_identityComponent_eq_augmentation hH)

/-- **The group of points of a semisimple group has finite center**, over an algebraically closed
field. -/
theorem finite_center_points [IsAlgClosed k] (hH : semisimpleCommHopfAlgProperty k H) :
    Finite (Subgroup.center (WithConv (H →ₐ[k] k))) := by
  have := hH.moduleFinite_centerCoordinate
  have : IsReduced H.obj :=
    let _ := hH.smooth
    isReduced_of_smooth k H.obj
  exact .of_equiv _ ((CommHopfAlgCat.centerPointsEquiv H.obj).toEquiv.symm.trans
    (WithConv.equiv _)).symm

/-- Over an algebraically closed field, only finitely many points of a semisimple closed subgroup
are central in the ambient group. -/
theorem finite_center_inf_quotientPointsSubgroup [IsAlgClosed k] {I : HopfIdeal k H}
    (hN : semisimpleCommHopfAlgProperty k (quotient H I)) :
    Finite ↥(Subgroup.center (WithConv (H →ₐ[k] k)) ⊓
      CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  -- Points of the subgroup that are central in the ambient group are central in the subgroup.
  have := hN.finite_center_points
  let f := (CommHopfAlgCat.quotientPointsHom H.obj I (CommAlgCat.of k k)).hom
  refine Set.finite_coe_iff.mpr ((Set.toFinite (Subgroup.center (WithConv
    (quotient H I →ₐ[k] k)) : Set _)).image f |>.subset ?_)
  rintro _ ⟨hz, y, rfl⟩
  have hf := CommHopfAlgCat.quotientPointsHom_injective H.obj I (CommAlgCat.of k k)
  exact ⟨y, Subgroup.comap_center_le_center (f := f) hf (Subgroup.mem_comap.mpr hz), rfl⟩

end TauCeti.semisimpleCommHopfAlgProperty
