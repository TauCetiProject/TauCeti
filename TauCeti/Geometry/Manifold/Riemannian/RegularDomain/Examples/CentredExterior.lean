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
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Closed exteriors of balls with centre `c` and radius `R` as regular domains

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, `c ∈ E` and
`R > 0`. The closed exterior `D = {x | ‖x - c‖ ≥ R}` of the open ball about `c` is the regular
sublevel `{-‖x - c‖² ≤ -R²}` of `f = -‖· - c‖²` at its regular value `-R²`
(`TauCeti.isRegularValue_neg_norm_sub_sq`), with its half-space atlas
`TauCeti.closedExteriorSublevelChartedSpace` and the metric
`TauCeti.closedExteriorSublevelRiemannianBundle` pulled back along the inclusion `j : D → E`. In
the flat metric `f` has gradient `-2 (x - c)` (`TauCeti.mgradient_neg_norm_sub_sq_model_space`)
and Hessian `-2 g` (`TauCeti.hessian_neg_norm_sub_sq_model_space`). The boundary of `D` is the
sphere `{‖x - c‖ = R}` (`TauCeti.boundary_closedExteriorSublevel`), and at a boundary point `x`
this gives:

* `dj(ν_in) = (x - c) / R`: the inward normal of the exterior points away from `c`
  (`TauCeti.mfderiv_inwardUnitNormal_closedExteriorSublevel`);
* `II = -h / R` for the induced metric `h` of the boundary sphere
  (`TauCeti.boundarySecondFundamentalForm_closedExteriorSublevel`);
* `S = -R⁻¹ id` (`TauCeti.boundaryWeingarten_closedExteriorSublevel`), every principal curvature
  is `-1 / R` (`TauCeti.boundaryPrincipalCurvatures_closedExteriorSublevel`) and, for `n ≥ 1`, so
  is the mean curvature (`TauCeti.boundaryMeanCurvature_closedExteriorSublevel`);
* the boundary is strictly concave at every point
  (`TauCeti.isStrictlyConcaveAt_closedExteriorSublevel`, for every `n`).

Tangent lines enter the exterior to second order: for `‖q - c‖ = R` and `v ⊥ q - c`, the
defining function `ρ = ‖x - c‖² - R²` satisfies `ρ(q + t v) = t² ‖v‖²`
(`TauCeti.norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero`), so `q + t v` lies outside the closed
ball for `t ≠ 0` and `v ≠ 0` (`TauCeti.lt_norm_add_smul_sub_of_inner_eq_zero`).

The sets are written `{x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}`: with an unannotated exponent,
a numeral whose type is still pending inside a binder type blocks the instance search for the
tangent bundle.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Definition 2.5.1 and Lemma 2.5.2.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

section NoFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Tangent lines to a sphere.** If `‖q - c‖ = R` and `v ⊥ q - c`, then along the tangent line
`q + t v` the defining function `‖x - c‖² - R²` of the exterior is `t² ‖v‖²`. -/
theorem norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero {c q v : E} {R : ℝ} (hq : ‖q - c‖ = R)
    (hv : ⟪q - c, v⟫ = 0) (t : ℝ) :
    ‖q + t • v - c‖ ^ 2 - R ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
  have h : q + t • v - c = (q - c) + t • v := by abel
  rw [h, norm_add_sq_real, hq, inner_smul_right, hv, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- **Tangent lines leave the closed ball.** If `‖q - c‖ = R`, `v ⊥ q - c`, `v ≠ 0` and `t ≠ 0`,
then `q + t v` lies outside the closed ball of radius `R` about `c`. -/
theorem lt_norm_add_smul_sub_of_inner_eq_zero {c q v : E} {R : ℝ}
    (hq : ‖q - c‖ = R) (hv : ⟪q - c, v⟫ = 0) (hv0 : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    R < ‖q + t • v - c‖ := by
  have h := norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero hq hv t
  have hpos : 0 < t ^ 2 * ‖v‖ ^ 2 := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- The negated squared distance to `c` is smooth. -/
theorem contMDiff_neg_norm_sub_sq (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) :=
  (contMDiff_norm_sub_sq c).neg

/-- Every nonzero value of the negated squared distance to `c` is a regular value. -/
theorem isRegularValue_neg_norm_sub_sq (c : E) {a : ℝ} (ha : a ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) a :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sub_sq c (neg_ne_zero.2 ha))

end NoFiniteDimensional

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the standard flat metric, the gradient of the negated squared distance to `c` is
`-2 (x - c)`. -/
theorem mgradient_neg_norm_sub_sq_model_space (c x : E) :
    NormedSpace.fromTangentSpace x
        (Manifold.mgradient 𝓘(ℝ, E) (fun y : E ↦ -‖y - c‖ ^ (2 : ℕ)) x) =
      -((2 : ℝ) • (x - c)) := by
  rw [← Pi.neg_def, Manifold.mgradient_neg, map_neg,
    Manifold.fromTangentSpace_mgradient_norm_sub_sq_model_space]

/-- In the standard flat metric, the gradient of the negated squared distance to `c` has length
`2 ‖x - c‖`. -/
theorem norm_mgradient_neg_norm_sub_sq_model_space (c x : E) :
    ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : E ↦ -‖y - c‖ ^ (2 : ℕ)) x‖ = 2 * ‖x - c‖ := by
  rw [← Pi.neg_def, Manifold.mgradient_neg, norm_neg,
    Manifold.norm_mgradient_norm_sub_sq_model_space]

/-- In the standard flat metric, the Hessian of the negated squared distance to `c` is `-2` times
the inner product. -/
theorem hessian_neg_norm_sub_sq_model_space (c x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    Manifold.hessian 𝓘(ℝ, E) (fun y : E ↦ -‖y - c‖ ^ (2 : ℕ)) x v w =
      -(2 * ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫) := by
  have h := Manifold.hessian_const_sub 0 ((contMDiff_norm_sub_sq c).contMDiffAt.of_le
    (by simp) (x := x)) v w
  simp only [zero_sub] at h
  rw [h, Manifold.hessian_norm_sub_sq_model_space]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (c : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the closed exterior `{‖x - c‖ ≥ R} = {-‖x - c‖² ≤ -R²}`:
`TauCeti.scalarRegularSublevelChartedSpace` for the negated squared distance to `c` at its
regular value `-R²`. -/
abbrev closedExteriorSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} :=
  scalarRegularSublevelChartedSpace ((contMDiff_neg_norm_sub_sq c).of_le ENat.LEInfty.out)
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn

/-- The closed exterior `{‖x - c‖ ≥ R}` is a smooth manifold with boundary. -/
theorem isManifold_closedExteriorSublevel :
    letI := closedExteriorSublevelChartedSpace c hR hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} :=
  isManifold_scalarRegularSublevel
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn
    ENat.LEInfty.out (contMDiff_neg_norm_sub_sq c)

/-- The flat metric of `E` pulled back to the closed exterior `{‖x - c‖ ≥ R}` along its
inclusion: `TauCeti.scalarRegularSublevelMetric` for the negated squared distance to `c` at
`-R²`. -/
abbrev closedExteriorSublevelMetric :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric (contMDiff_neg_norm_sub_sq c)
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn

/-- The Riemannian structure of the closed exterior `{‖x - c‖ ≥ R}` given by
`TauCeti.closedExteriorSublevelMetric`. -/
abbrev closedExteriorSublevelRiemannianBundle :
    letI := closedExteriorSublevelChartedSpace c hR hn
    RiemannianBundle
      (fun x : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedExteriorSublevelChartedSpace c hR hn
  haveI := isManifold_closedExteriorSublevel c hR hn
  ⟨(closedExteriorSublevelMetric c hR hn).toRiemannianMetric⟩

/-- The metric `TauCeti.closedExteriorSublevelMetric` of the closed exterior is smooth. -/
theorem isContMDiffRiemannianBundle_closedExteriorSublevel :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := closedExteriorSublevelChartedSpace c hR hn
  haveI := isManifold_closedExteriorSublevel c hR hn
  letI := closedExteriorSublevelRiemannianBundle c hR hn
  ⟨(closedExteriorSublevelMetric c hR hn).inner, (closedExteriorSublevelMetric c hR hn).contMDiff,
    fun _ _ _ ↦ rfl⟩

/-- **The boundary of the closed exterior is the sphere of radius `R` about `c`.** For its
half-space atlas, the manifold boundary of `{‖x - c‖ ≥ R}` consists of its points with
`‖x - c‖ = R`. -/
theorem boundary_closedExteriorSublevel :
    letI := closedExteriorSublevelChartedSpace c hR hn
    (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} =
      {x : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} | ‖(x : E) - c‖ = R} := by
  rw [boundary_scalarRegularSublevel
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn le_rfl
    ((contMDiff_neg_norm_sub_sq c).of_le ENat.LEInfty.out)]
  ext x
  exact neg_inj.trans (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero)

/-- A boundary point `x` of the closed exterior lies on the sphere: `‖x - c‖ = R`. -/
theorem norm_sub_eq_of_mem_boundary_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    ‖((q : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) : E) - c‖ = R :=
  (Set.ext_iff.1 (boundary_closedExteriorSublevel c hR hn) q).1 q.property

/-- **The inward unit normal of the closed exterior.** The differential of the inclusion `j` maps
the inward unit normal at a boundary point `x` to `(x - c) / R`, pointing away from `c`. -/
theorem mfderiv_inwardUnitNormal_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} → E) q
        (inwardUnitNormal q) =
      R⁻¹ • (((q : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) : E) - c) := by
  rw [mfderiv_inwardUnitNormal_scalarRegularSublevel (contMDiff_neg_norm_sub_sq c)
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn q,
    norm_mgradient_neg_norm_sub_sq_model_space,
    norm_sub_eq_of_mem_boundary_closedExteriorSublevel c hR hn q]
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
  rw [map_neg, map_smul, mgradient_neg_norm_sub_sq_model_space, smul_neg, neg_neg, smul_smul]
  -- The right side applies `fromTangentSpace` to `R⁻¹ • (x - c)`, a vector of `E` rather than of
  -- `TangentSpace 𝓘(ℝ, E) x`, so the equation `fromTangentSpace_apply` is used explicitly.
  refine Eq.trans ?_ (NormedSpace.fromTangentSpace_apply _ _).symm
  congr 1
  field_simp

/-- **`II = -h / R` on the boundary of the closed exterior.** At a boundary point `q` of
`{‖x - c‖ ≥ R}`, the second fundamental form is `-1 / R` times the induced metric. -/
theorem boundarySecondFundamentalForm_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
    boundarySecondFundamentalForm q = -R⁻¹ • boundaryInducedForm q := by
  let := closedExteriorSublevelChartedSpace c hR hn
  have := isManifold_closedExteriorSublevel c hR hn
  let := closedExteriorSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
  ext u w
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_neg_norm_sub_sq c)
    (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn q u w,
    hessian_neg_norm_sub_sq_model_space, norm_mgradient_neg_norm_sub_sq_model_space,
    norm_sub_eq_of_mem_boundary_closedExteriorSublevel c hR hn q, LinearMap.smul_apply,
    LinearMap.smul_apply, boundaryInducedForm_apply,
    ← (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel (contMDiff_neg_norm_sub_sq c)
      (isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))) hn).inner_mfderiv,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, smul_eq_mul]
  field_simp

/-- **The Weingarten map of the closed exterior** is `S = -R⁻¹ id`. -/
theorem boundaryWeingarten_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
    boundaryWeingarten q = -R⁻¹ • LinearMap.id :=
  letI := closedExteriorSublevelChartedSpace c hR hn
  haveI := isManifold_closedExteriorSublevel c hR hn
  letI := closedExteriorSublevelRiemannianBundle c hR hn
  haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
  (boundaryWeingarten_eq_smul_id_iff q _).2
    (boundarySecondFundamentalForm_closedExteriorSublevel c hR hn q)

/-- **Every principal curvature of the closed exterior is `-1 / R`.** -/
theorem boundaryPrincipalCurvatures_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) (i : Fin n) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
    boundaryPrincipalCurvatures q i = -R⁻¹ :=
  letI := closedExteriorSublevelChartedSpace c hR hn
  haveI := isManifold_closedExteriorSublevel c hR hn
  letI := closedExteriorSublevelRiemannianBundle c hR hn
  haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
  boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_closedExteriorSublevel c hR hn q) i

/-- **The mean curvature of the closed exterior is `H = -1 / R`**, for `n ≥ 1`. -/
theorem boundaryMeanCurvature_closedExteriorSublevel [NeZero n]
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
    boundaryMeanCurvature q = -R⁻¹ :=
  letI := closedExteriorSublevelChartedSpace c hR hn
  haveI := isManifold_closedExteriorSublevel c hR hn
  letI := closedExteriorSublevelRiemannianBundle c hR hn
  haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
  boundaryMeanCurvature_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_closedExteriorSublevel c hR hn q)

/-- **The closed exterior `{‖x - c‖ ≥ R}` is strictly concave** at every boundary point:
`II = -h / R` with `R > 0`. -/
theorem isStrictlyConcaveAt_closedExteriorSublevel
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
    IsStrictlyConcaveAt q := by
  let := closedExteriorSublevelChartedSpace c hR hn
  have := isManifold_closedExteriorSublevel c hR hn
  let := closedExteriorSublevelRiemannianBundle c hR hn
  have := isContMDiffRiemannianBundle_closedExteriorSublevel c hR hn
  rw [isStrictlyConcaveAt_iff]
  intro u hu
  rw [boundarySecondFundamentalForm_closedExteriorSublevel c hR hn q, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, neg_mul]
  exact neg_neg_of_pos (mul_pos (inv_pos.2 hR) (boundaryInducedForm_self_pos q hu))

end TauCeti
