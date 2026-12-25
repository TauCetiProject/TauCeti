/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Product
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality

/-!
# Algebraic representations of `GLₙ` and `∏ᵢ GLₙᵢ` preserve the Jordan decomposition

Over a perfect field, an algebraic representation `ρ` of `GLₙ`, or of a finite product of general
linear groups, carries the semisimple and unipotent factors of the multiplicative Jordan–Chevalley
decomposition of an invertible matrix to the semisimple and unipotent factors of its action. The
Jordan decomposition of a point of the affine group is the decomposition of the matrices, and
representations preserve the decomposition of points.

## Main results

* `TauCeti.GeneralLinear.semisimplePart_generalLinearToPoint`,
  `.unipotentPart_generalLinearToPoint`: the Jordan decomposition of a point of `GLₙ`.
* `TauCeti.GeneralLinear.semisimplePart_matrixTuplePoint`, `.unipotentPart_matrixTuplePoint`: the
  Jordan decomposition of a point of `∏ᵢ GLₙᵢ`.
* `TauCeti.GeneralLinear.toHomUnits_matrixAction_semisimplePart`,
  `.toHomUnits_matrixActionPi_semisimplePart`: `ρ(gₛ) = ρ(g)ₛ`.
* `TauCeti.GeneralLinear.toHomUnits_matrixAction_unipotentPart`,
  `.toHomUnits_matrixActionPi_unipotentPart`: `ρ(gᵤ) = ρ(g)ᵤ`.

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

omit [PerfectField k] in
private theorem toHomUnits_standardComodule (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    letI := standardComodule k n
    (basePointsRepresentation (H := coordinateHopfAlgebra k n) (Fin n → k)).toHomUnits x =
      Matrix.GeneralLinearGroup.toLin (pointToGeneralLinear n x) :=
  Units.ext (LinearMap.ext fun w ↦ basePointsRepresentation_eq_mulVec k n x w)

omit [PerfectField k] in
private theorem toHomUnits_matrixAction (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebra k n) M] (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (matrixAction M).toHomUnits g =
      (basePointsRepresentation (H := coordinateHopfAlgebra k n) M).toHomUnits
        (generalLinearToPoint n g) :=
  Units.ext (matrixAction_apply M g)

/-- **The semisimple part of a point of `GLₙ`** is the point of the semisimple factor of its
matrix. -/
@[simp]
theorem semisimplePart_generalLinearToPoint (g : Matrix.GeneralLinearGroup (Fin n) k) :
    Point.semisimplePart k (coordinateHopfAlgebra k n) k (generalLinearToPoint n g) =
      generalLinearToPoint n (Matrix.GeneralLinearGroup.semisimplePart g) := by
  let _ := standardComodule k n
  rw [← generalLinearToPoint_pointToGeneralLinear n (Point.semisimplePart k _ k _)]
  refine congrArg _ (Matrix.GeneralLinearGroup.toLin.injective ?_)
  rw [Matrix.GeneralLinearGroup.toLin_semisimplePart, ← toHomUnits_standardComodule,
    Point.toHomUnits_basePointsRepresentation_semisimplePart, toHomUnits_standardComodule,
    pointToGeneralLinear_generalLinearToPoint]

/-- **The unipotent part of a point of `GLₙ`** is the point of the unipotent factor of its
matrix. -/
@[simp]
theorem unipotentPart_generalLinearToPoint (g : Matrix.GeneralLinearGroup (Fin n) k) :
    Point.unipotentPart k (coordinateHopfAlgebra k n) k (generalLinearToPoint n g) =
      generalLinearToPoint n (Matrix.GeneralLinearGroup.unipotentPart g) := by
  let _ := standardComodule k n
  rw [← generalLinearToPoint_pointToGeneralLinear n (Point.unipotentPart k _ k _)]
  refine congrArg _ (Matrix.GeneralLinearGroup.toLin.injective ?_)
  rw [Matrix.GeneralLinearGroup.toLin_unipotentPart, ← toHomUnits_standardComodule,
    Point.toHomUnits_basePointsRepresentation_unipotentPart, toHomUnits_standardComodule,
    pointToGeneralLinear_generalLinearToPoint]

/-- **An algebraic representation of `GLₙ` preserves semisimple factors**: `ρ(gₛ) = ρ(g)ₛ`, over a
perfect field. -/
theorem toHomUnits_matrixAction_semisimplePart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebra k n) M] [FiniteDimensional k M]
    (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (matrixAction M).toHomUnits (Matrix.GeneralLinearGroup.semisimplePart g) =
      GeneralLinearGroup.semisimplePart ((matrixAction M).toHomUnits g) := by
  rw [toHomUnits_matrixAction, toHomUnits_matrixAction, ← semisimplePart_generalLinearToPoint,
    Point.toHomUnits_basePointsRepresentation_semisimplePart]

/-- **An algebraic representation of `GLₙ` preserves unipotent factors**: `ρ(gᵤ) = ρ(g)ᵤ`, over a
perfect field. -/
theorem toHomUnits_matrixAction_unipotentPart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebra k n) M] [FiniteDimensional k M]
    (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (matrixAction M).toHomUnits (Matrix.GeneralLinearGroup.unipotentPart g) =
      GeneralLinearGroup.unipotentPart ((matrixAction M).toHomUnits g) := by
  rw [toHomUnits_matrixAction, toHomUnits_matrixAction, ← unipotentPart_generalLinearToPoint,
    Point.toHomUnits_basePointsRepresentation_unipotentPart]

end Single

section Product

variable {ι : Type*} [Finite ι] {n : ι → ℕ}

omit [PerfectField k] in
private theorem toHomUnits_matrixActionPi (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebraPi k n) M]
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    (matrixActionPi M).toHomUnits g =
      (basePointsRepresentation (H := coordinateHopfAlgebraPi k n) M).toHomUnits
        (matrixTuplePoint g) :=
  Units.ext (matrixActionPi_apply M g)

/-- **The semisimple part of a point of `∏ᵢ GLₙᵢ`** is the point of the tuple of the semisimple
factors of its matrices. -/
@[simp]
theorem semisimplePart_matrixTuplePoint (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    Point.semisimplePart k (coordinateHopfAlgebraPi k n) k (matrixTuplePoint g) =
      matrixTuplePoint fun i ↦ Matrix.GeneralLinearGroup.semisimplePart (g i) :=
  eq_matrixTuplePoint fun i ↦ by
    rw [← Point.semisimplePart_mapDomain, mapDomain_includeFactor_matrixTuplePoint,
      semisimplePart_generalLinearToPoint]

/-- **The unipotent part of a point of `∏ᵢ GLₙᵢ`** is the point of the tuple of the unipotent
factors of its matrices. -/
@[simp]
theorem unipotentPart_matrixTuplePoint (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    Point.unipotentPart k (coordinateHopfAlgebraPi k n) k (matrixTuplePoint g) =
      matrixTuplePoint fun i ↦ Matrix.GeneralLinearGroup.unipotentPart (g i) :=
  eq_matrixTuplePoint fun i ↦ by
    rw [← Point.unipotentPart_mapDomain, mapDomain_includeFactor_matrixTuplePoint,
      unipotentPart_generalLinearToPoint]

/-- **An algebraic representation of `∏ᵢ GLₙᵢ` preserves semisimple factors**: `ρ(gₛ) = ρ(g)ₛ`, over
a perfect field, where `gₛ` is the tuple of the semisimple factors of the matrices `g i`. -/
theorem toHomUnits_matrixActionPi_semisimplePart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebraPi k n) M] [FiniteDimensional k M]
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    (matrixActionPi M).toHomUnits (fun i ↦ Matrix.GeneralLinearGroup.semisimplePart (g i)) =
      GeneralLinearGroup.semisimplePart ((matrixActionPi M).toHomUnits g) := by
  rw [toHomUnits_matrixActionPi, toHomUnits_matrixActionPi, ← semisimplePart_matrixTuplePoint,
    Point.toHomUnits_basePointsRepresentation_semisimplePart]

/-- **An algebraic representation of `∏ᵢ GLₙᵢ` preserves unipotent factors**: `ρ(gᵤ) = ρ(g)ᵤ`, over
a perfect field, where `gᵤ` is the tuple of the unipotent factors of the matrices `g i`. -/
theorem toHomUnits_matrixActionPi_unipotentPart (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (coordinateHopfAlgebraPi k n) M] [FiniteDimensional k M]
    (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) :
    (matrixActionPi M).toHomUnits (fun i ↦ Matrix.GeneralLinearGroup.unipotentPart (g i)) =
      GeneralLinearGroup.unipotentPart ((matrixActionPi M).toHomUnits g) := by
  rw [toHomUnits_matrixActionPi, toHomUnits_matrixActionPi, ← unipotentPart_matrixTuplePoint,
    Point.toHomUnits_basePointsRepresentation_unipotentPart]

end Product

end TauCeti.GeneralLinear
