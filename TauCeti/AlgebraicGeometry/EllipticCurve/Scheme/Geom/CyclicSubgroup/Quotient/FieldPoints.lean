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

Let `Q` be the quotient of an elliptic curve over an algebraically closed field by a cyclic
subgroup of order `N`. When `N` is invertible in the field, the rational points that the quotient
projection sends to the origin are exactly the powers of one rational point whose order in the group
of rational points is `N` (`EllipticCurveGeom.SubgroupQuotient.exists_generator_kernel`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] [IsAlgClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- At an algebraically closed field where the order is invertible the kernel of the quotient on
points consists of the powers of one point of group-theoretic order exactly `N`. -/
theorem SubgroupQuotient.exists_generator_kernel (Q : E.SubgroupQuotient I)
    (h : E.IsCyclicSubgroup I N) (hN : (N : K) ≠ 0) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      orderOf P = N ∧ ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
        x.left ≫ Q.π = Q.zero ↔ ∃ a < N, x = P ^ (a + 1) := by
  obtain ⟨P, hP, hI⟩ := h.exists_generator_of_isAlgClosed
  subst I
  refine ⟨P, hP.orderOf_eq hN, fun x ↦ ?_⟩
  have H : IsPullback (E.multiplesDivisor P N).subschemeι
      ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) Q.π Q.zero :=
    Q.isPullback_subschemeι_π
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

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
