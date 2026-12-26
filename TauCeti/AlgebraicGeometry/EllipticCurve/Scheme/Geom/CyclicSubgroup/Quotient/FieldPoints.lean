/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.FieldPoints

/-!
# The kernel of a cyclic quotient on rational points

Let `Q` be the quotient of an elliptic curve over an algebraically closed field by a cyclic
subgroup of order `N`. When `N` is invertible in the field, the rational points that the projection
sends to the origin are exactly the powers of one rational point whose order in the group of
rational points is `N` (`EllipticCurveGeom.SubgroupQuotient.exists_generator_kernel`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}

namespace SubgroupQuotient

/-- At an algebraically closed field where the order is invertible the kernel of the quotient on
points consists of the powers of one point of group-theoretic order exactly `N`. -/
theorem exists_generator_kernel [IsAlgClosed K] {I : E.carrier.IdealSheafData} {N : ℕ}
    (Q : E.SubgroupQuotient I) (h : E.IsCyclicSubgroup I N) (hN : (N : K) ≠ 0) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      orderOf P = N ∧ ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
        x.left ≫ Q.π = Q.zero ↔ ∃ a < N, x = P ^ (a + 1) := by
  obtain ⟨P, hP, rfl⟩ := h.exists_generator_of_isAlgClosed
  exact ⟨P, hP.orderOf_eq hN, Q.comp_π_eq_zero_iff_exists_eq_pow⟩

end SubgroupQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
