/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian

/-!
# Spherical caps

Let `E` be a real inner product space of dimension `n + 2`, so that the unit sphere `S^{n+1}` of
`E` with its round metric `TauCeti.sphereRoundMetric` is modelled on `𝓡 (n + 1)`, let `p` be a unit
vector and `0 < R < π`. The cap `C_R = {⟪x, p⟫ ≥ cos R}` of geodesic radius `R` about `p` is the
sublevel `{⟪-p, x⟫ ≤ -cos R}` of the height function `x ↦ ⟪-p, x⟫`, and `-cos R` is a regular value
(`TauCeti.isRegularValue_capHeight`): the round gradient of the height has squared length
`1 - ⟪p, x⟫² = sin² R` on the level (`TauCeti.norm_mgradient_capHeight_of_mem_boundary`). The round
Hessian of the height is `⟪p, x⟫ g = cos R · g` there, so for the pulled-back metric
(RiemannianManifoldsWithConvexBoundary §6.3):

* `II = cot R · h` (`TauCeti.boundarySecondFundamentalForm_sphericalCap`), `S = cot R · id`
  (`TauCeti.boundaryWeingarten_sphericalCap`), every principal curvature is `cot R`
  (`TauCeti.boundaryPrincipalCurvatures_sphericalCap`) and so, for `n ≥ 1`, is the mean curvature
  (`TauCeti.boundaryMeanCurvature_sphericalCap`);
* for `n ≥ 1`, `∂C_R` is strictly convex iff `R < π/2`
  (`TauCeti.isStrictlyConvexAt_sphericalCap_iff`), strictly concave iff `π/2 < R`
  (`TauCeti.isStrictlyConcaveAt_sphericalCap_iff`), and `II = 0` at `R = π/2`
  (`TauCeti.boundarySecondFundamentalForm_sphericalCap_pi_div_two`).

The cap is written `{x | ⟪-p, x⟫ ≤ -cos R}` with `⟪-p, x⟫` the function
`TauCeti.capHeight p x = inner ℝ (-p) (x : E)`.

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

/-- The height function `x ↦ ⟪-p, x⟫` on the unit sphere, whose sublevel `{⟪-p, x⟫ ≤ -cos R}` is the
spherical cap `{⟪x, p⟫ ≥ cos R}`. -/
def capHeight (p : E) (x : sphere (0 : E) 1) : ℝ :=
  inner ℝ (-p) (x : E)

/-- The height function `x ↦ ⟪-p, x⟫` on the unit sphere is smooth. -/
theorem contMDiff_capHeight (p : E) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ (capHeight p : sphere (0 : E) 1 → ℝ) :=
  (contMDiff_inner_coe_sphere (n := n + 1) (-p)).of_le le_top

variable {p : E} (hp : ‖p‖ = 1) {R : ℝ} (hR₀ : 0 < R) (hRπ : R < Real.pi)

include hp hR₀ hRπ in
/-- On the level `{⟪-p, x⟫ = -cos R}`, the round gradient of the height has length `sin R`. -/
theorem norm_mgradient_capHeight_of_eq {x : sphere (0 : E) 1} (hx : capHeight p x = -Real.cos R) :
    ‖Manifold.mgradient (𝓡 (n + 1)) (capHeight p) x‖ = Real.sin R := by
  have h := norm_mgradient_inner_coe_sphere_sq (n := n + 1) (-p) x
  have hx' : inner ℝ (-p) (x : E) = -Real.cos R := hx
  rw [hx', norm_neg, hp] at h
  have hsin : 0 < Real.sin R := Real.sin_pos_of_pos_of_lt_pi hR₀ hRπ
  refine (sq_eq_sq₀ (norm_nonneg _) hsin.le).1 ?_
  rw [Real.sin_sq, show capHeight p = fun q : sphere (0 : E) 1 ↦ inner ℝ (-p) (q : E) from rfl, h]
  ring

include hp hR₀ hRπ in
/-- For a unit vector `p` and `0 < R < π`, `-cos R` is a regular value of the height
`x ↦ ⟪-p, x⟫` on the unit sphere: its round gradient has length `sin R > 0` on the level. -/
theorem isRegularValue_capHeight :
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) (capHeight p : sphere (0 : E) 1 → ℝ) (-Real.cos R) := by
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_mvfderiv_ne_zero, Ne, ← Manifold.mgradient_eq_zero_iff]
  intro h0
  have h := norm_mgradient_capHeight_of_eq (n := n) hp hR₀ hRπ hx
  rw [h0, norm_zero] at h
  exact (Real.sin_pos_of_pos_of_lt_pi hR₀ hRπ).ne h

/-- The half-space atlas of the spherical cap `{⟪x, p⟫ ≥ cos R}`:
`TauCeti.scalarRegularSublevelChartedSpace` for the height `x ↦ ⟪-p, x⟫` at `-cos R`. -/
abbrev sphericalCapChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1))
      {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R} :=
  scalarRegularSublevelChartedSpace ((contMDiff_capHeight p).of_le ENat.LEInfty.out)
    (isRegularValue_capHeight hp hR₀ hRπ) finrank_euclideanSpace_fin

/-- The spherical cap is a smooth manifold with boundary. -/
theorem isManifold_sphericalCap :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    IsManifold (𝓡∂ (n + 1)) ∞ {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R} :=
  isManifold_scalarRegularSublevel (isRegularValue_capHeight hp hR₀ hRπ)
    finrank_euclideanSpace_fin ENat.LEInfty.out (contMDiff_capHeight p)

/-- The round metric pulled back to the spherical cap along its inclusion:
`TauCeti.scalarRegularSublevelMetric` for the height at `-cos R`. -/
abbrev sphericalCapMetric :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R} ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric (contMDiff_capHeight p) (isRegularValue_capHeight hp hR₀ hRπ)
    finrank_euclideanSpace_fin

/-- The Riemannian structure of the spherical cap given by `TauCeti.sphericalCapMetric`. -/
abbrev sphericalCapRiemannianBundle :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    RiemannianBundle (fun x : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R} ↦
      TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  ⟨(sphericalCapMetric (n := n) hp hR₀ hRπ).toRiemannianMetric⟩

/-- The metric `TauCeti.sphericalCapMetric` of the spherical cap is smooth. -/
theorem isContMDiffRiemannianBundle_sphericalCap :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R} ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  ⟨(sphericalCapMetric (n := n) hp hR₀ hRπ).inner,
    (sphericalCapMetric (n := n) hp hR₀ hRπ).contMDiff,
    fun _ _ _ ↦ rfl⟩

/-- A boundary point `x` of the spherical cap lies on the circle `⟪x, p⟫ = cos R`, read as
`⟪-p, x⟫ = -cos R`. -/
theorem capHeight_eq_of_mem_boundary_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    capHeight p ((q : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) : sphere (0 : E) 1) =
      -Real.cos R :=
  (Set.ext_iff.1 (boundary_scalarRegularSublevel (isRegularValue_capHeight hp hR₀ hRπ)
    finrank_euclideanSpace_fin le_rfl ((contMDiff_capHeight p).of_le ENat.LEInfty.out)) q).1
    q.property

/-- **The second fundamental form of a spherical cap.** For a unit vector `p` and `0 < R < π`, the
boundary of the cap `{⟪x, p⟫ ≥ cos R}` of the round sphere has `II = cot R · h`. -/
theorem boundarySecondFundamentalForm_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    boundarySecondFundamentalForm q = Real.cot R • boundaryInducedForm q := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  have hx := capHeight_eq_of_mem_boundary_sphericalCap hp hR₀ hRπ q
  have hx' : inner ℝ (-p) (((q : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
      sphere (0 : E) 1) : E) = -Real.cos R := hx
  have hH (v w : TangentSpace (𝓡 (n + 1))
      ((q : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) : sphere (0 : E) 1)) :
      Manifold.hessian (𝓡 (n + 1)) (capHeight p)
        ((q : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) : sphere (0 : E) 1) v w =
        Real.cos R * inner ℝ v w := by
    have h := hessian_inner_coe_sphere (n := n + 1) (-p)
      ((q : {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) : sphere (0 : E) 1) v w
    rw [hx', neg_neg] at h
    exact h
  ext u w
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_capHeight p)
      (isRegularValue_capHeight hp hR₀ hRπ) finrank_euclideanSpace_fin q u w,
    norm_mgradient_capHeight_of_eq hp hR₀ hRπ hx, hH, LinearMap.smul_apply, LinearMap.smul_apply,
    boundaryInducedForm_apply,
    ← (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel (contMDiff_capHeight p)
      (isRegularValue_capHeight hp hR₀ hRπ) finrank_euclideanSpace_fin).inner_mfderiv,
    Real.cot_eq_cos_div_sin, smul_eq_mul]
  ring

/-- **The Weingarten map of a spherical cap** is `S = cot R · id`. -/
theorem boundaryWeingarten_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    boundaryWeingarten q = Real.cot R • LinearMap.id := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  exact (boundaryWeingarten_eq_smul_id_iff q _).2
    (boundarySecondFundamentalForm_sphericalCap hp hR₀ hRπ q)

/-- **The principal curvatures of a spherical cap** are all `cot R`. -/
theorem boundaryPrincipalCurvatures_sphericalCap
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) (i : Fin n) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    boundaryPrincipalCurvatures q i = Real.cot R := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  exact boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_sphericalCap hp hR₀ hRπ q) i

/-- **The mean curvature of a spherical cap** is `cot R`, for `n ≥ 1`. -/
theorem boundaryMeanCurvature_sphericalCap [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    boundaryMeanCurvature q = Real.cot R := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  exact boundaryMeanCurvature_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_sphericalCap hp hR₀ hRπ q)

include hR₀ hRπ in
/-- On `(0, π)`, `cot R > 0` iff `R < π/2`. -/
private theorem cot_pos_iff : 0 < Real.cot R ↔ R < Real.pi / 2 := by
  have hsin : 0 < Real.sin R := Real.sin_pos_of_pos_of_lt_pi hR₀ hRπ
  rw [Real.cot_eq_cos_div_sin, div_pos_iff_of_pos_right hsin]
  constructor
  · intro h
    by_contra hR
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hR) (by linarith)).not_gt h
  · intro h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩

include hR₀ hRπ in
/-- On `(0, π)`, `cot R < 0` iff `π/2 < R`. -/
private theorem cot_neg_iff : Real.cot R < 0 ↔ Real.pi / 2 < R := by
  have hsin : 0 < Real.sin R := Real.sin_pos_of_pos_of_lt_pi hR₀ hRπ
  rw [Real.cot_eq_cos_div_sin, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 hsin.le)
    · by_contra hR
      exact (Real.cos_nonneg_of_mem_Icc ⟨by linarith, not_lt.1 hR⟩).not_gt h
  · intro h
    exact Or.inr ⟨Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith), hsin⟩

/-- **Check: convexity of spherical caps.** For `n ≥ 1`, the boundary of the spherical cap of
radius `R` is strictly convex iff `R < π/2`. -/
theorem isStrictlyConvexAt_sphericalCap_iff [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    IsStrictlyConvexAt q ↔ R < Real.pi / 2 := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  rw [isStrictlyConvexAt_iff_of_eq_mul (fun u hu ↦ boundaryInducedForm_self_pos q hu)
    (fun u ↦ by
      rw [boundarySecondFundamentalForm_sphericalCap hp hR₀ hRπ q, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul]),
    cot_pos_iff hR₀ hRπ]

/-- **Check: concavity of spherical caps.** For `n ≥ 1`, the boundary of the spherical cap of
radius `R` is strictly concave iff `π/2 < R`. -/
theorem isStrictlyConcaveAt_sphericalCap_iff [NeZero n]
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    IsStrictlyConcaveAt q ↔ Real.pi / 2 < R := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  rw [isStrictlyConcaveAt_iff_of_eq_mul (fun u hu ↦ boundaryInducedForm_self_pos q hu)
    (fun u ↦ by
      rw [boundarySecondFundamentalForm_sphericalCap hp hR₀ hRπ q, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul]),
    cot_neg_iff hR₀ hRπ]

/-- **Check: the hemisphere.** At `R = π/2` the boundary of the cap, a great sphere, has
`II = 0`. -/
theorem boundarySecondFundamentalForm_sphericalCap_pi_div_two
    (hR : R = Real.pi / 2)
    (q : letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
      (𝓡∂ (n + 1)).boundary {x : sphere (0 : E) 1 | capHeight p x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
    haveI := isManifold_sphericalCap (n := n) hp hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
    boundarySecondFundamentalForm q = 0 := by
  let := sphericalCapChartedSpace (n := n) hp hR₀ hRπ
  have := isManifold_sphericalCap (n := n) hp hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := n) hp hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := n) hp hR₀ hRπ
  have hcot : Real.cot R = 0 := by
    rw [hR, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  rw [boundarySecondFundamentalForm_sphericalCap hp hR₀ hRπ q, hcot, zero_smul]

end TauCeti
