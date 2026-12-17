/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Representation.GeometricSemisimplePoint
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Derived.PointCommutator
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.Coalgebra.BaseChange

/-!
# Connected solvable groups with semisimple points are commutative

Let `G` be a geometrically reduced, geometrically connected affine group of finite type over a
field whose geometric points are semisimple and form a solvable group. Then `G` is commutative.

Over an algebraic closure the geometric fibre of `G` is a reduced connected solvable group, and
a unipotent point of it is semisimple, hence trivial. A reduced connected solvable group over an
algebraically closed field whose only unipotent rational point is the identity is commutative
(`TauCeti.HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one`), and commutativity descends
to the ground field.

No torus enters the statement or its proof. The recognition of tori among such groups is
`TauCeti.torusCommHopfAlgProperty_iff_geometricallySolvable_and_geometricallySemisimplePoints`.

## Main declarations

* `TauCeti.geometricallySolvablePointsCommHopfAlgProperty.isCocomm_of_geometricallySemisimplePoints`
  states that a geometrically reduced, geometrically connected affine group of finite type whose
  geometric points are semisimple and form a solvable group is commutative.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Theorem 19.3.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k]
variable (H : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.IsGeometricallyReduced k H]

/-- A geometrically reduced, geometrically connected affine group of finite type whose geometric
points are semisimple and form a solvable group is commutative. -/
theorem geometricallySolvablePointsCommHopfAlgProperty.isCocomm_of_geometricallySemisimplePoints
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k H.obj)
    (hss : geometricallySemisimplePointsCommHopfAlgProperty k H.obj) :
    Coalgebra.IsCocomm k H := by
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : IsReduced G := inferInstanceAs (IsReduced (K ⊗[k] H))
  let _ : ConnectedSpace (PrimeSpectrum G) := hconn.connectedSpace_algebraicClosureBaseChange
  let _ : Group.IsSolvable (WithConv (G →ₐ[K] K)) :=
    (geometricallySolvablePointsCommHopfAlgProperty.baseChange (K := K) H.obj hsolv).isSolvable
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)
  -- A unipotent point of the geometric fibre is a unipotent geometric point, which is semisimple.
  have hu (g : WithConv (G →ₐ[K] K)) (hg : HopfAlgebra.IsUnipotentPoint g) : g = 1 := by
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [HopfAlgebra.isUnipotentPoint_baseChangePointsMulEquiv_iff] at hg
    rw [((geometricallySemisimplePointsCommHopfAlgProperty_iff k H.obj).mp hss
      g).eq_one_of_isUnipotent hg, map_one]
  let _ : Coalgebra.IsCocomm K G := HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one hu
  exact Coalgebra.IsCocomm.of_baseChange (K := K)

end TauCeti
