/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.Geometry.Manifold.Morse.Sphere.GradientFlow
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian

/-!
# Spherical caps

Let `E` be a real inner product space of dimension `n + 2`, so that the unit sphere `S^{n+1}` of
`E` with its round metric `TauCeti.sphereRoundMetric` is modelled on `𝓡 (n + 1)`, let `p` be a
point of `S^{n+1}` and `0 < R < π`. The cap `C_R = {⟪x, p⟫ ≥ cos R}` of geodesic radius `R` about
`p` is the sublevel `{x | sphereHeight (-p) x ≤ -cos R}` of the height function
`TauCeti.sphereHeight (-p) = ⟪·, -p⟫`, and `-cos R` is a regular value of every height function
(`TauCeti.isRegularValue_sphereHeight_neg_cos`). The round gradient of the height has squared
length `1 - cos² R = sin² R`, so length `sin R`, on the level
(`TauCeti.norm_mgradient_sphereHeight_of_eq_neg_cos`). The round Hessian of the height is
`⟪x, p⟫ g = cos R · g` there, so for the pulled-back metric:

* `II = cot R · h` (`TauCeti.boundarySecondFundamentalForm_sphericalCap`, pointwise
  `TauCeti.boundarySecondFundamentalForm_sphericalCap_apply`), `S = cot R · id`
  (`TauCeti.boundaryWeingarten_sphericalCap`), every principal curvature is `cot R`
  (`TauCeti.boundaryPrincipalCurvatures_sphericalCap`) and so, for `n ≥ 1`, is the mean curvature
  (`TauCeti.boundaryMeanCurvature_sphericalCap`);
* for `n ≥ 1`, `∂C_R` is strictly convex iff `R < π/2`
  (`TauCeti.isStrictlyConvexAt_sphericalCap_iff`), strictly concave iff `π/2 < R`
  (`TauCeti.isStrictlyConcaveAt_sphericalCap_iff`), and `II = 0` at `R = π/2`
  (`TauCeti.boundarySecondFundamentalForm_sphericalCap_pi_div_two`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Bundle Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1 + 1)]

variable (p : sphere (0 : E) 1) {R : ℝ} (hR₀ : 0 < R) (hRπ : R < Real.pi)

include hR₀ hRπ in
/-- For `0 < R < π`, `-cos R` is a regular value of the height function `sphereHeight v` on the
unit sphere, since it is neither `1` nor `-1`. -/
theorem isRegularValue_sphereHeight_neg_cos (v : sphere (0 : E) 1) :
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) (sphereHeight v) (-Real.cos R) :=
  isRegularValue_sphereHeight v
    (by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hR₀.le le_rfl hRπ, Real.cos_pi] :
      -Real.cos R < 1).ne
    (by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hRπ.le hR₀, Real.cos_zero] :
      -1 < -Real.cos R).ne'

include hR₀ hRπ in
/-- On the level `{sphereHeight v = -cos R}`, the round gradient of the height has length
`sin R`. -/
theorem norm_mgradient_sphereHeight_of_eq_neg_cos {v x : sphere (0 : E) 1}
    (hx : sphereHeight v x = -Real.cos R) :
    ‖Manifold.mgradient (𝓡 (n + 1)) (sphereHeight v) x‖ = Real.sin R := by
  have h := norm_mgradient_sphereHeight_sq (n := n + 1) v x
  rw [hx] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hR₀ hRπ).le).1 ?_
  rw [Real.sin_sq, h]
  ring

/-- The half-space atlas of the spherical cap `{⟪x, p⟫ ≥ cos R}`:
`TauCeti.scalarRegularSublevelChartedSpace` for the height `sphereHeight (-p)` at `-cos R`. -/
abbrev sphericalCapChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1))
      {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} :=
  scalarRegularSublevelChartedSpace (contMDiff_sphereHeight (-p))
    (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p)) finrank_euclideanSpace_fin

/-- The spherical cap is a smooth manifold with boundary. -/
theorem isManifold_sphericalCap :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    IsManifold (𝓡∂ (n + 1)) ∞ {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} :=
  isManifold_scalarRegularSublevel (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p))
    finrank_euclideanSpace_fin ENat.LEInfty.out (contMDiff_sphereHeight (-p))

/-- The round metric pulled back to the spherical cap along its inclusion
(`TauCeti.scalarRegularSublevelMetric` for the height at `-cos R`), as a Riemannian bundle
structure. -/
abbrev sphericalCapRiemannianBundle :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    RiemannianBundle (fun x : {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} ↦
      TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
  ⟨(scalarRegularSublevelMetric (contMDiff_sphereHeight (-p))
    (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p))
    finrank_euclideanSpace_fin).toRiemannianMetric⟩

/-- The pulled-back round metric of the spherical cap is smooth. -/
theorem isContMDiffRiemannianBundle_sphericalCap :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel (contMDiff_sphereHeight (-p))
    (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p)) finrank_euclideanSpace_fin

/-- A boundary point `x` of the spherical cap lies on the boundary sphere `⟪x, p⟫ = cos R`, read
as `sphereHeight (-p) x = -cos R`. -/
theorem sphereHeight_eq_of_mem_boundary_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    sphereHeight (-p)
        ((q : {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) : sphere (0 : E) 1) =
      -Real.cos R :=
  (Set.ext_iff.1 (boundary_scalarRegularSublevel (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p))
    finrank_euclideanSpace_fin le_rfl (contMDiff_sphereHeight (-p))) q).1 q.property

/-- **The second fundamental form of a spherical cap, pointwise.** For a point `p` of the unit
sphere and `0 < R < π`, the boundary of the cap `{⟪x, p⟫ ≥ cos R}` of the round sphere has
`II(u, w) = cot R · h(u, w)`. -/
theorem boundarySecondFundamentalForm_sphericalCap_apply
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundarySecondFundamentalForm q u w = Real.cot R * boundaryInducedForm q u w := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  have hx := sphereHeight_eq_of_mem_boundary_sphericalCap p hR₀ hRπ q
  have hH (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 (n + 1)) x) :
      Manifold.hessian (𝓡 (n + 1)) (sphereHeight (-p)) x v w =
        -sphereHeight (-p) x * inner ℝ v w := by
    have hfun : sphereHeight (-p) =
        fun y : sphere (0 : E) 1 ↦ ⟪((-p : sphere (0 : E) 1) : E), (y : E)⟫ :=
      funext fun y ↦ by rw [sphereHeight_apply, real_inner_comm]
    rw [hfun]
    exact hessian_inner_coe_sphere _ x v w
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_sphereHeight (-p))
      (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p)) finrank_euclideanSpace_fin q u w,
    boundaryInducedForm_scalarRegularSublevel_apply (contMDiff_sphereHeight (-p))
      (isRegularValue_sphereHeight_neg_cos hR₀ hRπ (-p)) finrank_euclideanSpace_fin q u w,
    hH, hx, norm_mgradient_sphereHeight_of_eq_neg_cos hR₀ hRπ hx, Real.cot_eq_cos_div_sin]
  ring

/-- **The second fundamental form of a spherical cap.** For a point `p` of the unit sphere and
`0 < R < π`, the boundary of the cap `{⟪x, p⟫ ≥ cos R}` of the round sphere has `II = cot R · h`. -/
theorem boundarySecondFundamentalForm_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundarySecondFundamentalForm q = Real.cot R • boundaryInducedForm q := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  ext u w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact boundarySecondFundamentalForm_sphericalCap_apply p hR₀ hRπ q u w

/-- **The Weingarten map of a spherical cap** is `S = cot R · id`. -/
theorem boundaryWeingarten_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundaryWeingarten q = Real.cot R • LinearMap.id := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  exact (boundaryWeingarten_eq_smul_id_iff q _).2
    (boundarySecondFundamentalForm_sphericalCap p hR₀ hRπ q)

/-- **The principal curvatures of a spherical cap** are all `cot R`. -/
theorem boundaryPrincipalCurvatures_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R})
    (i : Fin n) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundaryPrincipalCurvatures q i = Real.cot R := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  exact boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_sphericalCap p hR₀ hRπ q) i

/-- **The mean curvature of a spherical cap** is `cot R`, for `n ≥ 1`. -/
theorem boundaryMeanCurvature_sphericalCap [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundaryMeanCurvature q = Real.cot R := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  exact boundaryMeanCurvature_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_sphericalCap p hR₀ hRπ q)

/-- **Check: convexity of spherical caps.** For `n ≥ 1`, the boundary of the spherical cap of
radius `R` is strictly convex iff `R < π/2`. -/
theorem isStrictlyConvexAt_sphericalCap_iff [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    IsStrictlyConvexAt q ↔ R < Real.pi / 2 := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  rw [isStrictlyConvexAt_iff_of_eq_mul (fun u hu ↦ boundaryInducedForm_self_pos q hu)
    (fun u ↦ boundarySecondFundamentalForm_sphericalCap_apply p hR₀ hRπ q u u),
    Real.cot_pos_iff_of_mem_Ioo ⟨hR₀, hRπ⟩]

/-- **Check: concavity of spherical caps.** For `n ≥ 1`, the boundary of the spherical cap of
radius `R` is strictly concave iff `π/2 < R`. -/
theorem isStrictlyConcaveAt_sphericalCap_iff [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    IsStrictlyConcaveAt q ↔ Real.pi / 2 < R := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  rw [isStrictlyConcaveAt_iff_of_eq_mul (fun u hu ↦ boundaryInducedForm_self_pos q hu)
    (fun u ↦ boundarySecondFundamentalForm_sphericalCap_apply p hR₀ hRπ q u u),
    Real.cot_neg_iff_of_mem_Ioo ⟨hR₀, hRπ⟩]

/-- **Check: the hemisphere.** At `R = π/2` the boundary of the cap, a great sphere, has
`II = 0`. -/
theorem boundarySecondFundamentalForm_sphericalCap_pi_div_two
    (hR : R = Real.pi / 2)
    (q : letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
    boundarySecondFundamentalForm q = 0 := by
  let := sphericalCapChartedSpace (n := n) p hR₀ hRπ
  have := isManifold_sphericalCap (n := n) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) p hR₀ hRπ
  have hcot : Real.cot R = 0 := by
    rw [hR, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  rw [boundarySecondFundamentalForm_sphericalCap p hR₀ hRπ q, hcot, zero_smul]

end TauCeti
