/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive

/-!
# The kernel of a cyclic quotient on rational points

Let `P` be a rational point of an elliptic curve over a field, and let `Q` be a quotient by
translations along the divisor `[P] + ⋯ + [NP]`. The rational points that the projection sends to
the origin are exactly `P, 2P, …, NP`
(`EllipticCurveGeom.SubgroupQuotient.comp_π_eq_zero_iff_exists_eq_pow`).

If the field is algebraically closed and `N` is invertible in it, then for the quotient by any
cyclic subgroup of order `N` these are the powers of one rational point whose order in the group of
rational points is `N` (`EllipticCurveGeom.SubgroupQuotient.exists_generator_kernel`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}

namespace SubgroupQuotient

/-- Over a field, let `Q` be a quotient by translations along the divisor `[P] + ⋯ + [NP]`. The
projection to `Q` sends a rational point to the origin if and only if the point is one of
`P, 2P, …, NP`. -/
theorem comp_π_eq_zero_iff_exists_eq_pow {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap}
    {N : ℕ} (Q : E.SubgroupQuotient (E.multiplesDivisor P N))
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) :
    x.left ≫ Q.π = Q.zero ↔ ∃ a < N, x = P ^ (a + 1) := by
  have H := Q.isPullback_subschemeι_π
  constructor
  · intro hx
    let y := H.lift x.left (𝟙 _) (by simpa using hx)
    have hy : y ≫ (E.multiplesDivisor P N).subschemeι = x.left := H.lift_fst _ _ _
    apply exists_eq_pow_of_mem_support_multiplesDivisor x (default : Spec (.of K))
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y (default : Spec (.of K)), by rw [← Scheme.Hom.comp_apply, hy]⟩
  · rintro ⟨a, ha, rfl⟩
    let y := E.multiplesDivisorSection P N ⟨a, ha⟩
    have hf : y ≫ (E.multiplesDivisor P N).subschemeι = (P ^ (a + 1)).left := by
      simp [y]
    rw [← hf, Category.assoc, H.w, ← Category.assoc, ← Category.assoc, hf]
    simp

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
