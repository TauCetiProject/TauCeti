/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.NormSq
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Closed balls with centre `c` and radius `R` as regular domains

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, `c ∈ E` and
`R > 0`. The closed ball `D(c, R) = {x | ‖x - c‖² ≤ R²}` is the regular sublevel of
`x ↦ ‖x - c‖²` at its regular value `R²` (`TauCeti.isRegularValue_norm_sub_sq`), with its
half-space atlas `TauCeti.closedBallSublevelChartedSpace` and the metric
`TauCeti.closedBallSublevelRiemannianBundle` pulled back along the inclusion `j : D(c, R) → E`,
which is smooth (`TauCeti.contMDiff_subtypeVal_closedBallSublevel`).
The function `x ↦ ‖x - c‖²` has derivative `v ↦ 2 ⟪x - c, v⟫`
(`TauCeti.hasFDerivAt_norm_sq_sub`), gradient `2 (x - c)`
(`TauCeti.Manifold.fromTangentSpace_mgradient_norm_sub_sq_model_space`) and Hessian `2 g`
(`TauCeti.Manifold.hessian_norm_sub_sq_model_space`). The boundary of `D(c, R)` is the
sphere `{‖x - c‖ = R}` (`TauCeti.boundary_closedBallSublevel`), and at a boundary point `x` this
gives:

* `dj(ν_in) = -(x - c) / R` (`TauCeti.mfderiv_inwardUnitNormal_closedBallSublevel`);
* `II = h / R` for the induced metric `h` of the boundary sphere
  (`TauCeti.boundarySecondFundamentalForm_closedBallSublevel_eq_inv_smul_boundaryInducedForm`);
* `S = R⁻¹ id` (`TauCeti.boundaryWeingarten_closedBallSublevel`), every principal curvature is
  `1 / R` (`TauCeti.boundaryPrincipalCurvatures_closedBallSublevel`) and, for `n ≥ 1`, so is the
  mean curvature (`TauCeti.boundaryMeanCurvature_closedBallSublevel`);
* the boundary is strictly convex at every point (`TauCeti.isStrictlyConvexAt_closedBallSublevel`,
  for every `n`).

The sets are written `{x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}`: with an unannotated exponent, a
numeral whose type is still pending inside a binder type blocks the instance search for the
tangent bundle.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.2.1.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (c : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the closed ball `D(c, R) = {‖x - c‖² ≤ R²}`:
`TauCeti.scalarRegularSublevelChartedSpace` for the squared distance to `c` at its regular value
`R²`. -/
abbrev closedBallSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} :=
  scalarRegularSublevelChartedSpace ((contMDiff_norm_sub_sq c).of_le ENat.LEInfty.out)
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn

/-- The closed ball `D(c, R)` is a smooth manifold with boundary. -/
theorem isManifold_closedBallSublevel :
    letI := closedBallSublevelChartedSpace c hR hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} :=
  isManifold_scalarRegularSublevel (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn
    ENat.LEInfty.out (contMDiff_norm_sub_sq c)

/-- The inclusion of the closed ball `D(c, R)` into `E` is smooth. -/
theorem contMDiff_subtypeVal_closedBallSublevel :
    letI := closedBallSublevelChartedSpace c hR hn
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞
      (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) :=
  contMDiff_subtypeVal_scalarRegularSublevel
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn ENat.LEInfty.out
    (contMDiff_norm_sub_sq c)

/-- The flat metric of `E` pulled back to the closed ball `D(c, R)` along its inclusion:
`TauCeti.scalarRegularSublevelMetric` for the squared distance to `c` at `R²`. -/
abbrev closedBallSublevelMetric :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric (contMDiff_norm_sub_sq c)
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn

/-- The Riemannian structure of the closed ball `D(c, R)` given by
`TauCeti.closedBallSublevelMetric`. -/
abbrev closedBallSublevelRiemannianBundle :
    letI := closedBallSublevelChartedSpace c hR hn
    RiemannianBundle
      (fun x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedBallSublevelChartedSpace c hR hn
  haveI := isManifold_closedBallSublevel c hR hn
  ⟨(closedBallSublevelMetric c hR hn).toRiemannianMetric⟩

/-- The metric `TauCeti.closedBallSublevelMetric` of the closed ball `D(c, R)` is smooth. -/
theorem isContMDiffRiemannianBundle_closedBallSublevel :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedBallSublevelChartedSpace c hR hn
  haveI := isManifold_closedBallSublevel c hR hn
  letI := closedBallSublevelRiemannianBundle c hR hn
  ⟨(closedBallSublevelMetric c hR hn).inner, (closedBallSublevelMetric c hR hn).contMDiff,
    fun _ _ _ ↦ rfl⟩

/-- **The boundary of `D(c, R)` is the sphere of radius `R` about `c`.** For its half-space
atlas, the manifold boundary of the closed ball `D(c, R)` consists of its points with
`‖x - c‖ = R`. -/
theorem boundary_closedBallSublevel :
    letI := closedBallSublevelChartedSpace c hR hn
    (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} =
      {x : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} | ‖(x : E) - c‖ = R} := by
  rw [boundary_scalarRegularSublevel (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn
    le_rfl ((contMDiff_norm_sub_sq c).of_le ENat.LEInfty.out)]
  ext x
  exact pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero

/-- A boundary point `x` of the closed ball `D(c, R)` lies on the sphere: `‖x - c‖ = R`. -/
theorem norm_sub_eq_of_mem_boundary_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    ‖((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) : E) - c‖ = R :=
  (Set.ext_iff.1 (boundary_closedBallSublevel c hR hn) q).1 q.property

/-- **The inward unit normal of `D(c, R)`.** The differential of the inclusion `j` maps the
inward unit normal at a boundary point `x` to `-(x - c) / R`. -/
theorem mfderiv_inwardUnitNormal_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) q (inwardUnitNormal q) =
      -(R⁻¹ • (((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) : E) - c)) := by
  rw [mfderiv_inwardUnitNormal_scalarRegularSublevel (contMDiff_norm_sub_sq c)
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn q,
    Manifold.norm_mgradient_norm_sub_sq_model_space,
    norm_sub_eq_of_mem_boundary_closedBallSublevel c hR hn q]
  congr 1
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
  rw [map_smul, Manifold.fromTangentSpace_mgradient_norm_sub_sq_model_space, smul_smul]
  -- The right side applies `fromTangentSpace` to `R⁻¹ • (x - c)`, a vector of `E` rather than of
  -- `TangentSpace 𝓘(ℝ, E) x`, so `rw` and `simp` reject the pattern of `fromTangentSpace_apply`
  -- as ill-typed; the equation is used explicitly instead.
  refine Eq.trans ?_ (NormedSpace.fromTangentSpace_apply _ _).symm
  congr 1
  field_simp

/-- **The second fundamental form of the sphere of radius `R` about `c`.** At a boundary point
`q` of `D(c, R)`, `II_q(u, w) = ⟪dj dι u, dj dι w⟫ / R`, where `j : D(c, R) → E` and
`ι : ∂D(c, R) → D(c, R)` are the inclusions. -/
theorem boundarySecondFundamentalForm_closedBallSublevel_apply
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    boundarySecondFundamentalForm q u w =
      ⟪(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary
                  {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} →
                {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary
                  {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} →
                {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) q w) : E)⟫ / R := by
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_norm_sub_sq c)
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn q u w,
    Manifold.hessian_norm_sub_sq_model_space, Manifold.norm_mgradient_norm_sub_sq_model_space,
    norm_sub_eq_of_mem_boundary_closedBallSublevel c hR hn q, mul_div_mul_left _ _ two_ne_zero,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace]

/-- **`II = h / R` on the sphere of radius `R` about `c`:** the second fundamental form of the
boundary of `D(c, R)` is `1 / R` times its induced metric, so the sphere is totally umbilic. -/
theorem boundarySecondFundamentalForm_closedBallSublevel_eq_inv_smul_boundaryInducedForm
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    boundarySecondFundamentalForm q = R⁻¹ • boundaryInducedForm q := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  ext u w
  rw [boundarySecondFundamentalForm_closedBallSublevel_apply c hR hn q u w,
    LinearMap.smul_apply, LinearMap.smul_apply, boundaryInducedForm_apply,
    ← (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel (contMDiff_norm_sub_sq c)
      (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn).inner_mfderiv,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, smul_eq_mul, div_eq_inv_mul]

/-- **The Weingarten map of the sphere of radius `R` about `c`** is `S = R⁻¹ id`. -/
theorem boundaryWeingarten_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    boundaryWeingarten q = R⁻¹ • LinearMap.id := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  exact (boundaryWeingarten_eq_smul_id_iff q R⁻¹).2
    (boundarySecondFundamentalForm_closedBallSublevel_eq_inv_smul_boundaryInducedForm c hR hn q)

/-- **The principal curvatures of the sphere of radius `R` about `c`** are all `1 / R`. -/
theorem boundaryPrincipalCurvatures_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) (i : Fin n) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    boundaryPrincipalCurvatures q i = R⁻¹ := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  exact boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_closedBallSublevel c hR hn q) i

/-- **The mean curvature of the sphere of radius `R` about `c`** is `H = 1 / R`, for `n ≥ 1`. -/
theorem boundaryMeanCurvature_closedBallSublevel [NeZero n]
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    boundaryMeanCurvature q = R⁻¹ := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  exact boundaryMeanCurvature_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_closedBallSublevel c hR hn q)

/-- **The closed ball `D(c, R)` is strictly convex** at every boundary point:
`II = h / R` with `R > 0`. -/
theorem isStrictlyConvexAt_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    IsStrictlyConvexAt q := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
  rw [isStrictlyConvexAt_iff]
  intro u hu
  rw [boundarySecondFundamentalForm_closedBallSublevel_eq_inv_smul_boundaryInducedForm c hR hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 hR) (boundaryInducedForm_self_pos q hu)

end TauCeti
