/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# Eigenvalues of the semisimple part of a point

Let `G = Spec H` be an affine group over a perfect field `k` and let `g ∈ G(k)`. On every
representation of `G`, the point `g` and its semisimple part have the same maximal generalized
eigenspaces for the scalars in `k`, hence the same eigenvalues in `k`: the unipotent part commutes
with the semisimple part and acts locally unipotently. In particular the two points have the same
eigenvalue group `TauCeti.HopfAlgebra.eigenvalueSubgroup`.

## Main results

* `TauCeti.HopfAlgebra.maxGenEigenspace_basePointsRepresentation_semisimplePart`: the maximal
  generalized eigenspaces.
* `TauCeti.HopfAlgebra.hasEigenvalue_basePointsRepresentation_semisimplePart_iff`: the eigenvalues.
* `TauCeti.HopfAlgebra.eigenvalueSubgroup_semisimplePart`: the eigenvalue group.

## References

* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §4.4.
-/

public section

open WithConv

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H : Type u} [Field k] [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H]
  (g : WithConv (H →ₐ[k] k)) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] (μ : k)

/-- On every representation, a point and its semisimple part have the same maximal generalized
eigenspaces. -/
@[simp]
theorem maxGenEigenspace_basePointsRepresentation_semisimplePart :
    (Comodule.basePointsRepresentation (R := k) (H := H) M
      (Point.semisimplePart k H k g)).maxGenEigenspace μ =
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).maxGenEigenspace μ := by
  have hu : IsUnipotentPoint (Point.unipotentPart k H k g) := by
    simpa using (Point.jordanDecomposition_spec k H k g).2.1
  have h := ((Point.commute_semisimplePart_unipotentPart k H k g).map
    (Comodule.basePointsRepresentation (R := k) (H := H) M)).maxGenEigenspace_mul
      (hu.maxGenEigenspace_basePointsRepresentation_one_eq_top M) μ
  rw [← map_mul, Point.semisimplePart_mul_unipotentPart] at h
  exact h.symm

/-- On every representation, a point and its semisimple part have the same eigenvalues. -/
@[simp]
theorem hasEigenvalue_basePointsRepresentation_semisimplePart_iff :
    (Comodule.basePointsRepresentation (R := k) (H := H) M
      (Point.semisimplePart k H k g)).HasEigenvalue μ ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue μ := by
  rw [← Module.End.maxGenEigenspace_ne_bot_iff, ← Module.End.maxGenEigenspace_ne_bot_iff,
    maxGenEigenspace_basePointsRepresentation_semisimplePart]

/-- A point and its semisimple part have the same eigenvalue group. -/
@[simp]
theorem eigenvalueSubgroup_semisimplePart :
    eigenvalueSubgroup (Point.semisimplePart k H k g) = eigenvalueSubgroup g := by
  have h (M : FGComoduleCat.{u, u, u} k H) (z : kˣ) :
      (Comodule.basePointsRepresentation (R := k) (H := H) M
        (Point.semisimplePart k H k g)).HasEigenvalue (z : k) ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue (z : k) :=
    hasEigenvalue_basePointsRepresentation_semisimplePart_iff g M z
  ext z
  constructor <;> intro hz
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mp hM)
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mpr hM)

end HopfAlgebra

end TauCeti
