/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Basic

/-!
# The kernel of a quotient of an elliptic curve on rational points

Let `P` be a rational point of an elliptic curve over a field, and let `Q` be a quotient by
translations along the divisor `[P] + ⋯ + [NP]`. The rational points that the projection sends to
the origin are exactly `P, 2P, …, NP`
(`EllipticCurveGeom.SubgroupQuotient.comp_π_eq_zero_iff_exists_eq_pow`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}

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

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
