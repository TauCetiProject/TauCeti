/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.SphericalCap
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Spherical caps of the circle

Let `E` be a real inner product space of dimension `2`, so that its unit sphere is the circle
`S¹` and the spherical caps `{⟪x, p⟫ ≥ cos R}` of
`TauCeti.boundarySecondFundamentalForm_sphericalCap` are the case `n = 0`. For a point `p` of the
circle, a unit vector `q` orthogonal to `p` and `0 ≤ R ≤ π`, the cap `{⟪x, p⟫ ≥ cos R}` is the arc
`{|θ| ≤ R}` in the arc-length coordinate `θ ↦ cos θ p + sin θ q` centred at `p`
(`TauCeti.setOf_sphereHeight_neg_le_eq_image_sphereGreatCircle`). Its boundary has
zero-dimensional tangent spaces, so its second fundamental form is the zero form
(`TauCeti.boundarySecondFundamentalForm_sphericalCap_eq_zero_of_finrank_eq_two`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Bundle Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Spherical caps of the circle are arcs.** On a two-dimensional inner product space, for a
point `p` of the unit circle, a unit vector `q` orthogonal to `p` and `0 ≤ R ≤ π`, the cap
`{⟪x, p⟫ ≥ cos R}` (read as `sphereHeight (-p) x ≤ -cos R`) is the arc `{|θ| ≤ R}` of the
arc-length parametrisation `θ ↦ cos θ p + sin θ q` centred at `p`. -/
theorem setOf_sphereHeight_neg_le_eq_image_sphereGreatCircle [Fact (finrank ℝ E = 0 + 1 + 1)]
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) {R : ℝ} (hR₀ : 0 ≤ R)
    (hRπ : R ≤ Real.pi) :
    {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} =
      sphereGreatCircle p q hpq '' Icc (-R) R := by
  have key (θ : ℝ) : sphereHeight (-p) (sphereGreatCircle p q hpq θ) = -Real.cos θ := by
    rw [sphereHeight_apply, coe_neg_sphere, inner_neg_right, inner_sphereGreatCircle_left]
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_Icc]
  constructor
  · intro hx
    obtain ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩ := exists_mem_Ioc_sphereGreatCircle_eq p q hpq x
    rw [key, neg_le_neg_iff, ← Real.cos_abs θ] at hx
    refine ⟨θ, abs_le.1 (not_lt.1 fun h ↦ ?_), rfl⟩
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi hR₀ (abs_le.2 ⟨hθ₁.le, hθ₂⟩) h).not_ge hx
  · rintro ⟨θ, hθ, rfl⟩
    rw [key, neg_le_neg_iff, ← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hRπ (abs_le.2 hθ)

variable [Fact (finrank ℝ E = 0 + 1 + 1)] (p : sphere (0 : E) 1) {R : ℝ} (hR₀ : 0 < R)
  (hRπ : R < Real.pi)

/-- **The second fundamental form of an arc of the circle** is the zero form: the boundary of the
cap `{⟪x, p⟫ ≥ cos R}` of the circle has zero-dimensional tangent spaces. -/
theorem boundarySecondFundamentalForm_sphericalCap_eq_zero_of_finrank_eq_two
    (q : letI := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
      (𝓡∂ (0 + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := 0) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := 0) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := 0) p hR₀ hRπ
    boundarySecondFundamentalForm q = 0 := by
  let := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
  have := isManifold_sphericalCap (n := 0) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := 0) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := 0) p hR₀ hRπ
  exact boundarySecondFundamentalForm_eq_zero_of_dim_one q

end TauCeti
