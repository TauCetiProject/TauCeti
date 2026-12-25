/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Product
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality

/-!
# Algebraic representations of `GLₙ` and `∏ᵢ GLₙᵢ` preserve the Jordan decomposition

Over a perfect field, an algebraic representation `ρ` of `GLₙ`, or of a finite product of general
linear groups, carries the semisimple factor of the multiplicative Jordan–Chevalley decomposition of
an invertible matrix to the semisimple factor of its action. The Jordan decomposition of a point of
the affine group is the decomposition of the matrices, and representations preserve the
decomposition of points.

## Main results

* `TauCeti.GeneralLinear.semisimplePart_generalLinearToPoint`: the semisimple part of a point of
  `GLₙ`.
* `TauCeti.GeneralLinear.semisimplePart_matrixTuplePoint`: the semisimple part of a point of
  `∏ᵢ GLₙᵢ`.
* `TauCeti.GeneralLinear.toHomUnits_matrixAction_semisimplePart`,
  `.toHomUnits_matrixActionPi_semisimplePart`: `ρ(gₛ) = ρ(g)ₛ`.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

namespace TauCeti.GeneralLinear

open _root_.CommHopfAlgCat Comodule _root_.TauCeti.HopfAlgebra LinearMap WithConv

universe u

variable {k : Type u} [Field k] [PerfectField k]

section Single

variable {n : ℕ}

/-- **The semisimple part of a point of `GLₙ`** is the point of the semisimple factor of its
matrix. -/
@[simp]
theorem semisimplePart_generalLinearToPoint (g : Matrix.GeneralLinearGroup (Fin n) k) :
    Point.semisimplePart k (coordinateHopfAlgebra k n) k (generalLinearToPoint n g) =
      generalLinearToPoint n (Matrix.GeneralLinearGroup.semisimplePart g) := by
  let _ := standardComodule k n
  let p := generalLinearToPoint (R := k) n g
  let s := Point.semisimplePart k (coordinateHopfAlgebra k n) k p
  let v := Point.unipotentPart k (coordinateHopfAlgebra k n) k p
  have hs : Module.End.IsSemisimple
      (pointToGeneralLinear n s : Matrix (Fin n) (Fin n) k).mulVecLin := by
    rw [← Matrix.toLin'_apply']
    exact isSemisimplePoint_iff_isSemisimple_toLin'.1 (isSemisimplePoint_semisimplePart p)
  have hv : IsNilpotent ((pointToGeneralLinear n v : Matrix (Fin n) (Fin n) k) - 1) := by
    have h := (Point.isUnipotentPoint_unipotentPart k (coordinateHopfAlgebra k n) k
      p).isNilpotent_basePointsRepresentation_sub_one (Fin n → k)
    have hm : basePointsRepresentation (H := coordinateHopfAlgebra k n) (Fin n → k) v - 1 =
        Matrix.toLinAlgEquiv' ((pointToGeneralLinear n v : Matrix (Fin n) (Fin n) k) - 1) := by
      rw [map_sub, map_one]
      refine congrArg (· - 1) (LinearMap.ext fun x ↦ ?_)
      exact basePointsRepresentation_eq_mulVec k n v x
    refine (IsNilpotent.map_iff
      (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).injective).1 (hm ▸ h)
  have hc : Commute (pointToGeneralLinear n s) (pointToGeneralLinear n v) := by
    rw [← pointsMulEquiv_apply, ← pointsMulEquiv_apply]
    exact (Point.commute_semisimplePart_unipotentPart _ _ _ p).map (pointsMulEquiv n)
  have hmul : pointToGeneralLinear n s * pointToGeneralLinear n v = g := by
    rw [← pointToGeneralLinear_mul, Point.semisimplePart_mul_unipotentPart,
      pointToGeneralLinear_generalLinearToPoint]
  rw [← (Matrix.GeneralLinearGroup.eq_semisimplePart_and_eq_unipotentPart hs hv hc hmul).1,
    generalLinearToPoint_pointToGeneralLinear]

/-- **An algebraic representation of `GLₙ` preserves semisimple factors**: `ρ(gₛ) = ρ(g)ₛ`, over a
perfect field. -/
theorem toHomUnits_matrixAction_semisimplePart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebra k n) M] [FiniteDimensional k M]
    (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (matrixAction M).toHomUnits (Matrix.GeneralLinearGroup.semisimplePart g) =
      GeneralLinearGroup.semisimplePart ((matrixAction M).toHomUnits g) := by
  have h (x : Matrix.GeneralLinearGroup (Fin n) k) : (matrixAction M).toHomUnits x =
      (basePointsRepresentation (H := coordinateHopfAlgebra k n) M).toHomUnits
        (generalLinearToPoint n x) :=
    Units.ext (matrixAction_apply M x)
  rw [h, h, ← semisimplePart_generalLinearToPoint,
    Point.toHomUnits_basePointsRepresentation_semisimplePart]

end Single

section Product

variable {ι : Type*} [Finite ι] {n : ι → ℕ}

/-- **The semisimple part of a point of `∏ᵢ GLₙᵢ`** is the point of the tuple of the semisimple
factors of its matrices. -/
@[simp]
theorem semisimplePart_matrixTuplePoint (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    Point.semisimplePart k (coordinateHopfAlgebraPi k n) k (matrixTuplePoint g) =
      matrixTuplePoint fun i ↦ Matrix.GeneralLinearGroup.semisimplePart (g i) :=
  eq_matrixTuplePoint fun i ↦ by
    rw [← Point.semisimplePart_mapDomain, mapDomain_includeFactor_matrixTuplePoint,
      semisimplePart_generalLinearToPoint]

/-- **An algebraic representation of `∏ᵢ GLₙᵢ` preserves semisimple factors**: `ρ(gₛ) = ρ(g)ₛ`, over
a perfect field, where `gₛ` is the tuple of the semisimple factors of the matrices `g i`. -/
theorem toHomUnits_matrixActionPi_semisimplePart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebraPi k n) M] [FiniteDimensional k M]
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    (matrixActionPi M).toHomUnits (fun i ↦ Matrix.GeneralLinearGroup.semisimplePart (g i)) =
      GeneralLinearGroup.semisimplePart ((matrixActionPi M).toHomUnits g) := by
  have h (x : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) : (matrixActionPi M).toHomUnits x =
      (basePointsRepresentation (H := coordinateHopfAlgebraPi k n) M).toHomUnits
        (matrixTuplePoint x) :=
    Units.ext (matrixActionPi_apply M x)
  rw [h, h, ← semisimplePart_matrixTuplePoint,
    Point.toHomUnits_basePointsRepresentation_semisimplePart]

end Product

end TauCeti.GeneralLinear
