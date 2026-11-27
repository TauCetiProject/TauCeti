/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.PrincipalCurvatures
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.RegularValue.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Projected-norm sublevels as regular domains, and the solid cylinder

Let `E` be a finite-dimensional real inner product space with its flat metric, `K ⊆ E` a subspace
with orthogonal projection `P`, and `c > 0`. The set `D = {x | ‖P x‖² ≤ c}` is the regular sublevel
of `ρ = ‖P ·‖²` at its regular value `c` (`TauCeti.isRegularValue_norm_sq_starProjection`): `ρ` has
gradient `2 P x` and Hessian `2 ⟪P v, w⟫`. With the metric pulled back along the inclusion
`j : D → E`, the formulas of `TauCeti.mfderiv_inwardUnitNormal_scalarRegularSublevel` and
`TauCeti.boundarySecondFundamentalForm_scalarRegularSublevel_apply` give, at a boundary point `q`
(where `‖P q‖ = √c`) and writing `U = dj dι u` for the inclusion `ι : ∂D → D`:

* `dj(ν_in) = -P q / √c` (`TauCeti.mfderiv_inwardUnitNormal_starProjectionSublevel`);
* the vectors `U` are exactly those orthogonal to `P q`
  (`TauCeti.exists_mfderiv_boundary_starProjectionSublevel_eq_iff`);
* `II_q(u, w) = ⟪P U, W⟫ / √c`
  (`TauCeti.boundarySecondFundamentalForm_starProjectionSublevel_apply`);
* the Weingarten map is `P / √c` read through `dj dι`:
  `dj dι (S_q u) = P U / √c` (`TauCeti.mfderiv_boundaryWeingarten_starProjectionSublevel`).

For `K = E` this is the ball of radius `√c`. For the plane `K = e₂ᗮ` of `ℝ³` and `c = 1` it is the
solid cylinder `{x₀² + x₁² ≤ 1}`, the Check of RiemannianManifoldsWithConvexBoundary §1.5: at every
boundary point the principal curvatures are `1` and `0`
(`TauCeti.boundaryPrincipalCurvatures_solidCylinder`), with eigenvectors the circle direction and
the axis, and the mean curvature is `1/2` (`TauCeti.boundaryMeanCurvature_solidCylinder`). Hence the
solid cylinder is convex but nowhere strictly convex (`TauCeti.isConvexAt_solidCylinder`,
`TauCeti.not_isStrictlyConvexAt_solidCylinder`), the Check of §2.1.

The sets are written `{x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}`: with an unannotated exponent, a
numeral whose type is still pending inside a binder type blocks the instance search for the tangent
bundle.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8,
  the convention reference of the RiemannianManifoldsWithConvexBoundary roadmap.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Submodule ℝ E)

/-! ### Calculus of the projected squared norm -/

section Calculus

/-- The squared norm of the orthogonal projection onto `K` has derivative `v ↦ 2 ⟪P x, v⟫`. -/
theorem hasFDerivAt_norm_sq_starProjection (x : E) :
    HasFDerivAt (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ))
      ((2 : ℝ) • innerSL ℝ (K.starProjection x)) x := by
  have h := (K.starProjection.hasFDerivAt (x := x)).norm_sq
  convert h using 1
  ext v
  have hP : K.starProjection (K.starProjection v) = K.starProjection v :=
    congrFun (congrArg DFunLike.coe K.isIdempotentElem_starProjection.eq) v
  simp [K.inner_starProjection_left_eq_right, two_mul, hP]

/-- The squared norm of the orthogonal projection onto `K` has gradient `2 P x`. -/
theorem hasGradientAt_norm_sq_starProjection (x : E) :
    HasGradientAt (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) ((2 : ℝ) • K.starProjection x)
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_norm_sq_starProjection K x using 1
  ext v
  simp

/-- The squared norm of the orthogonal projection onto `K` is smooth. -/
theorem contMDiff_norm_sq_starProjection :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp K.starProjection.contDiff).contMDiff

/-- Every nonzero value of `x ↦ ‖P x‖²` is a regular value: the derivative `v ↦ 2 ⟪P x, v⟫` at a
point with `P x ≠ 0` is onto. -/
theorem isRegularValue_norm_sq_starProjection {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) c := by
  rw [isRegularValue_iff]
  intro x hx
  have hx2 : ‖K.starProjection x‖ ^ 2 ≠ 0 := by
    intro h
    exact hc (hx.symm.trans h)
  rw [isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_norm_sq_starProjection K x).fderiv]
  intro t
  refine ⟨(t / (2 * ‖K.starProjection x‖ ^ 2)) • K.starProjection x, ?_⟩
  have hx1 : ‖K.starProjection x‖ ≠ 0 := fun h ↦ hx2 (by rw [h]; ring)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp

/-- In the standard flat metric, the gradient of `x ↦ ‖P x‖²`, read in `E`, is `2 P x`. -/
theorem fromTangentSpace_mgradient_norm_sq_starProjection (x : E) :
    NormedSpace.fromTangentSpace x
        (Manifold.mgradient 𝓘(ℝ, E) (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) x) =
      (2 : ℝ) • K.starProjection x := by
  rw [Manifold.mgradient_eq_gradient_of_eq rfl, (hasGradientAt_norm_sq_starProjection K x).gradient]
  rfl

/-- In the standard flat metric, the Hessian of `x ↦ ‖P x‖²` is `2 ⟪P v, w⟫`. -/
theorem hessian_norm_sq_starProjection (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    Manifold.hessian 𝓘(ℝ, E) (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) x v w =
      2 * ⟪K.starProjection (NormedSpace.fromTangentSpace x v),
        NormedSpace.fromTangentSpace x w⟫ := by
  have hgrad : gradient (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) =
      ⇑((2 : ℝ) • K.starProjection) :=
    funext fun y ↦ (hasGradientAt_norm_sq_starProjection K y).gradient
  have hd : fderiv ℝ (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) =
      ⇑((2 : ℝ) • (innerSL ℝ).comp K.starProjection) := by
    funext y
    rw [(hasFDerivAt_norm_sq_starProjection K y).fderiv]
    ext v
    simp
  rw [Manifold.hessian_eq_iteratedFDeriv_model_space
      (by rw [hgrad]; exact ContinuousLinearMap.differentiableAt _),
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hd,
    ContinuousLinearMap.fderiv]
  simp

end Calculus

/-! ### The sublevel `{‖P x‖² ≤ c}` -/

section Sublevel

variable {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of `{‖P x‖² ≤ c}`: `TauCeti.scalarRegularSublevelChartedSpace` for the
squared norm of the projection onto `K` at its regular value `c`. -/
abbrev starProjectionSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} :=
  scalarRegularSublevelChartedSpace ((contMDiff_norm_sq_starProjection K).of_le ENat.LEInfty.out)
    (isRegularValue_norm_sq_starProjection K hc.ne') hn

/-- The flat metric of `E` pulled back to `{‖P x‖² ≤ c}` along its inclusion:
`TauCeti.scalarRegularSublevelMetric` for `x ↦ ‖P x‖²` at its regular value `c`. -/
abbrev starProjectionSublevelMetric :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric (contMDiff_norm_sq_starProjection K)
    (isRegularValue_norm_sq_starProjection K hc.ne') hn

/-- The Riemannian structure of `{‖P x‖² ≤ c}` given by `TauCeti.starProjectionSublevelMetric`. -/
abbrev starProjectionSublevelRiemannianBundle :
    letI := starProjectionSublevelChartedSpace K hc hn
    RiemannianBundle
      (fun x : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := starProjectionSublevelChartedSpace K hc hn
  haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
    ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
  ⟨(starProjectionSublevelMetric K hc hn).toRiemannianMetric⟩

/-- The metric `TauCeti.starProjectionSublevelMetric` of `{‖P x‖² ≤ c}` is smooth. -/
theorem isContMDiffRiemannianBundle_starProjectionSublevel :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    letI := starProjectionSublevelRiemannianBundle K hc hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := starProjectionSublevelChartedSpace K hc hn
  haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
    ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
  letI := starProjectionSublevelRiemannianBundle K hc hn
  ⟨(starProjectionSublevelMetric K hc hn).inner, (starProjectionSublevelMetric K hc hn).contMDiff,
    fun _ _ _ ↦ rfl⟩

/-- A boundary point `q` of `{‖P x‖² ≤ c}` satisfies `‖P q‖ = √c`. -/
theorem norm_starProjection_eq_sqrt_of_mem_boundary
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) :
    ‖K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E)‖ = √c := by
  have h := (Set.ext_iff.1 (boundary_scalarRegularSublevel
    (isRegularValue_norm_sq_starProjection K hc.ne') hn le_rfl
    ((contMDiff_norm_sq_starProjection K).of_le ENat.LEInfty.out)) q).1 q.property
  have h' : ‖K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E)‖ ^ 2 = c :=
    h
  rw [← Real.sqrt_sq (norm_nonneg _), h']

/-- The gradient of `x ↦ ‖P x‖²` has length `2 √c` at a boundary point of `{‖P x‖² ≤ c}`. -/
private theorem norm_mgradient_of_mem_boundary
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) :
    ‖Manifold.mgradient 𝓘(ℝ, E) (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ))
        ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E)‖ = 2 * √c := by
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_mgradient_norm_sq_starProjection, norm_smul,
    Real.norm_two, norm_starProjection_eq_sqrt_of_mem_boundary K hc hn q]

/-- **The inward unit normal of `{‖P x‖² ≤ c}`.** The differential of the inclusion `j` maps the
inward unit normal at a boundary point `q` to `-P q / √c`. -/
theorem mfderiv_inwardUnitNormal_starProjectionSublevel
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    letI := starProjectionSublevelRiemannianBundle K hc hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q (inwardUnitNormal q) =
      -((√c)⁻¹ • K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E)) := by
  rw [mfderiv_inwardUnitNormal_scalarRegularSublevel (contMDiff_norm_sq_starProjection K)
    (isRegularValue_norm_sq_starProjection K hc.ne') hn q, norm_mgradient_of_mem_boundary K hc hn q]
  congr 1
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
  rw [map_smul, fromTangentSpace_mgradient_norm_sq_starProjection, smul_smul]
  refine Eq.trans ?_ (NormedSpace.fromTangentSpace_apply _ _).symm
  have : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  congr 1
  field_simp

/-- **The tangent space of the boundary of `{‖P x‖² ≤ c}`.** Read in `E` through the inclusions
`ι : ∂D → D` and `j : D → E`, the tangent vectors of the boundary at `q` are exactly the vectors
orthogonal to `P q`. -/
theorem exists_mfderiv_boundary_starProjectionSublevel_eq_iff
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) (U : E) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    letI := starProjectionSublevelRiemannianBundle K hc hn
    (∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E) = U) ↔
      ⟪U, K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E)⟫ = 0 := by
  let := starProjectionSublevelChartedSpace K hc hn
  have := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
    ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
  let := starProjectionSublevelRiemannianBundle K hc hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
    (contMDiff_norm_sq_starProjection K) (isRegularValue_norm_sq_starProjection K hc.ne') hn
  have hs : (√c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hc).ne'
  -- A tangent vector `V` of `D` is tangent to the boundary iff `dj V ⊥ P q`.
  have key (V : TangentSpace (𝓡∂ (n + 1)) (q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})) :
      @inner ℝ E _
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
          (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q V)
        (K.starProjection q.val.val) = 0 ↔ V ∈ boundaryTangentSpace q := by
    rw [mem_boundaryTangentSpace_iff_inner_inwardUnitNormal_eq_zero, ← hj.inner_mfderiv,
      mfderiv_inwardUnitNormal_starProjectionSublevel K hc hn q]
    have aux (X y : E) : ⟪X, y⟫ = 0 ↔ ⟪X, -((√c)⁻¹ • y)⟫ = 0 := by
      rw [inner_neg_right, inner_smul_right, neg_eq_zero, mul_eq_zero, or_iff_right hs]
    exact aux _ _
  constructor
  · rintro ⟨u, rfl⟩
    exact (key _).2 (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)
  · intro hU
    obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      ((contMDiff_norm_sq_starProjection K).of_le ENat.LEInfty.out)
      (isRegularValue_norm_sq_starProjection K hc.ne') hn q.val
    obtain ⟨V, hV⟩ := e.surjective U
    have hV' :
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
          (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q V : E) = U := by
      rw [← he]
      exact hV
    rw [← hV', key, boundaryTangentSpace_def, LinearMap.mem_range] at hU
    obtain ⟨u, hu⟩ := hU
    exact ⟨u, by rw [← hV']; exact congrArg _ hu⟩

/-- **The second fundamental form of `{‖P x‖² ≤ c}`.** At a boundary point `q`,
`II_q(u, w) = ⟪P U, W⟫ / √c`, where `U = dj dι u`, `W = dj dι w` for the inclusions `ι : ∂D → D`
and `j : D → E`. -/
theorem boundarySecondFundamentalForm_starProjectionSublevel_apply
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    letI := starProjectionSublevelRiemannianBundle K hc hn
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
    boundarySecondFundamentalForm q u w =
      ⟪K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q w) : E)⟫ / √c := by
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply
    (contMDiff_norm_sq_starProjection K) (isRegularValue_norm_sq_starProjection K hc.ne') hn q u w,
    hessian_norm_sq_starProjection, norm_mgradient_of_mem_boundary K hc hn q,
    mul_div_mul_left _ _ two_ne_zero]
  rfl

/-- **The Weingarten map of `{‖P x‖² ≤ c}`** is `P / √c` read through the inclusions: at a
boundary point `q`, `dj dι (S_q u) = P (dj dι u) / √c`. -/
theorem mfderiv_boundaryWeingarten_starProjectionSublevel
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    letI := starProjectionSublevelRiemannianBundle K hc hn
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q (boundaryWeingarten q u)) : E) =
      (√c)⁻¹ • K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E) := by
  let := starProjectionSublevelChartedSpace K hc hn
  have := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
    ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
  let := starProjectionSublevelRiemannianBundle K hc hn
  have := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
    (contMDiff_norm_sq_starProjection K) (isRegularValue_norm_sq_starProjection K hc.ne') hn
  have hP (v : E) : K.starProjection (K.starProjection v) = K.starProjection v :=
    congrFun (congrArg DFunLike.coe K.isIdempotentElem_starProjection.eq) v
  have hU := (exists_mfderiv_boundary_starProjectionSublevel_eq_iff K hc hn q _).1 ⟨u, rfl⟩
  obtain ⟨b, hb⟩ := (exists_mfderiv_boundary_starProjectionSublevel_eq_iff K hc hn q
    ((√c)⁻¹ • K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) 
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E))).2 (by
      have aux (X z : E) (hX : ⟪X, K.starProjection z⟫ = 0) :
          ⟪(√c)⁻¹ • K.starProjection X, K.starProjection z⟫ = 0 := by
        rw [inner_smul_left, K.inner_starProjection_left_eq_right, hP, hX, mul_zero]
      exact aux _ _ hU)
  rw [← hb]
  -- `S_q u = b`, since both pair with every `w` through `h` to `II_q(u, w)`.
  have hSb : boundaryWeingarten q u - b = 0 := by
    refine (boundaryInducedForm_nondegenerate q).1 _ fun w ↦ ?_
    rw [LinearMap.map_sub₂, boundaryInducedForm_boundaryWeingarten,
      boundarySecondFundamentalForm_starProjectionSublevel_apply K hc hn q u w,
      boundaryInducedForm_apply, ← hj.inner_mfderiv]
    have aux (X W : E) :
        ⟪K.starProjection X, W⟫ / √c - ⟪(√c)⁻¹ • K.starProjection X, W⟫ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul, sub_self]
    rw [hb]
    exact aux _ _
  rw [sub_eq_zero.1 hSb]

/-- The differential of the composite inclusion `∂D → D → E` of `D = {‖P x‖² ≤ c}` is injective. -/
theorem injective_mfderiv_boundary_starProjectionSublevel
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
      ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
    Function.Injective ((mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q) ∘
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
          {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q)) := by
  let := starProjectionSublevelChartedSpace K hc hn
  have := isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection K hc.ne') hn
    ENat.LEInfty.out (contMDiff_norm_sq_starProjection K)
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
    ((contMDiff_norm_sq_starProjection K).of_le ENat.LEInfty.out)
    (isRegularValue_norm_sq_starProjection K hc.ne') hn q.val
  have hj : Function.Injective
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q) := by
    rw [← he]
    exact e.injective
  exact hj.comp (injective_mfderiv_subtypeVal_boundary q)

end Sublevel

/-! ### The solid cylinder -/

section SolidCylinder

/-- `ℝ³` has dimension `2 + 1`. -/
theorem finrank_euclideanSpace_fin_three : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := by
  simp

/-- The plane `e₂ᗮ = {x₂ = 0}` of `ℝ³`. Its projected-norm sublevel `{‖P x‖² ≤ 1}` is the solid
cylinder `{x₀² + x₁² ≤ 1}` (`TauCeti.cylinderPlane_starProjection_apply`). -/
abbrev cylinderPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ

/-- The projection onto `e₂ᗮ` forgets the last coordinate: `P x = x - x₂ e₂`. -/
theorem cylinderPlane_starProjection_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderPlane.starProjection x = x - x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  simp

/-- The solid cylinder `{x₀² + x₁² ≤ 1} ⊆ ℝ³`, as the sublevel `{‖P x‖² ≤ 1}` for the projection
`P` onto `e₂ᗮ`. -/
abbrev solidCylinder : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ‖cylinderPlane.starProjection x‖ ^ (2 : ℕ) ≤ 1}

/-- The half-space atlas of the solid cylinder, `TauCeti.starProjectionSublevelChartedSpace`. -/
abbrev solidCylinderChartedSpace : ChartedSpace (EuclideanHalfSpace (2 + 1)) solidCylinder :=
  starProjectionSublevelChartedSpace cylinderPlane one_pos finrank_euclideanSpace_fin_three

/-- The solid cylinder is a smooth manifold with boundary. -/
theorem isManifold_solidCylinder :
    letI := solidCylinderChartedSpace
    IsManifold (𝓡∂ (2 + 1)) ∞ solidCylinder :=
  isManifold_scalarRegularSublevel (isRegularValue_norm_sq_starProjection cylinderPlane one_ne_zero)
    finrank_euclideanSpace_fin_three ENat.LEInfty.out
    (contMDiff_norm_sq_starProjection cylinderPlane)

/-- The flat metric of `ℝ³` restricted to the solid cylinder,
`TauCeti.starProjectionSublevelRiemannianBundle`. -/
abbrev solidCylinderRiemannianBundle :
    letI := solidCylinderChartedSpace
    RiemannianBundle (fun x : solidCylinder ↦ TangentSpace (𝓡∂ (2 + 1)) x) :=
  starProjectionSublevelRiemannianBundle cylinderPlane one_pos finrank_euclideanSpace_fin_three

/-- A boundary point `x` of the solid cylinder lies on the unit cylinder: `x₀² + x₁² = 1`. -/
theorem sq_add_sq_of_mem_boundary_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    (q.val.val : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q.val.val : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 := by
  have hc := norm_starProjection_eq_sqrt_of_mem_boundary cylinderPlane one_pos
    finrank_euclideanSpace_fin_three q
  rw [Real.sqrt_one, cylinderPlane_starProjection_apply] at hc
  have h2 := congrArg (· ^ 2) hc
  simp only [one_pow] at h2
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Fin.sum_univ_three] using h2

/-- The circle direction `(-x₁, x₀, 0)` and the axis `e₂` are linearly independent at a point of
the unit cylinder. -/
private theorem linearIndependent_circle_axis (p : EuclideanSpace ℝ (Fin 3))
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    LinearIndependent ℝ ![!₂[-p 1, p 0, 0], EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hst
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hst
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hst
  simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    smul_eq_mul, mul_neg, ne_eq, Fin.reduceEq, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
    add_zero, PiLp.zero_apply, neg_eq_zero, mul_eq_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.single_eq_same, mul_one, zero_add] at h0 h1 h2
  refine ⟨?_, h2⟩
  rcases h0 with hs | h0
  · exact hs
  rcases h1 with hs | h1
  · exact hs
  simp [h0, h1] at hp

/-- **The principal curvatures of the solid cylinder** `{x₀² + x₁² ≤ 1} ⊆ ℝ³` are `1` and `0` at
every boundary point, with principal directions the circle direction `(-x₁, x₀, 0)` and the axis
`e₂`. -/
theorem boundaryPrincipalCurvatures_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
      finrank_euclideanSpace_fin_three
    boundaryPrincipalCurvatures q = ![1, 0] := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin_three
  set p : EuclideanSpace ℝ (Fin 3) := q.val.val
  -- The two principal directions, read in `ℝ³`, lie in the tangent space of the boundary.
  obtain ⟨uθ, huθ⟩ := (exists_mfderiv_boundary_starProjectionSublevel_eq_iff cylinderPlane one_pos
    finrank_euclideanSpace_fin_three q !₂[-p 1, p 0, 0]).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp [Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      ring)
  obtain ⟨uz, huz⟩ := (exists_mfderiv_boundary_starProjectionSublevel_eq_iff cylinderPlane one_pos
    finrank_euclideanSpace_fin_three q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp)
  -- `L = dj dι` is injective and carries `S_q` to the projection `P` (here `c = 1`).
  let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
      (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q).toLinearMap
  have hL : Function.Injective L := injective_mfderiv_boundary_starProjectionSublevel cylinderPlane
    one_pos finrank_euclideanSpace_fin_three q
  have hW (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
      L (boundaryWeingarten q u) = cylinderPlane.starProjection (L u) := by
    have h := mfderiv_boundaryWeingarten_starProjectionSublevel cylinderPlane one_pos
      finrank_euclideanSpace_fin_three q u
    rw [Real.sqrt_one, inv_one, one_smul] at h
    exact h
  have hSθ : boundaryWeingarten q uθ = (1 : ℝ) • uθ := by
    apply hL
    rw [hW, one_smul]
    have : L uθ = !₂[-p 1, p 0, 0] := huθ
    rw [this, cylinderPlane_starProjection_apply]
    simp
  have hSz : boundaryWeingarten q uz = (0 : ℝ) • uz := by
    apply hL
    rw [hW, zero_smul, map_zero]
    have : L uz = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := huz
    rw [this, cylinderPlane_starProjection_apply]
    simp
  have hli : LinearIndependent ℝ ![uθ, uz] := by
    refine LinearIndependent.of_comp L ?_
    have hcomp : L ∘ ![uθ, uz] =
        ![!₂[-p 1, p 0, 0], EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
      ext1 i
      fin_cases i
      · exact huθ
      · exact huz
    rw [hcomp]
    exact linearIndependent_circle_axis p (sq_add_sq_of_mem_boundary_solidCylinder q)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  refine boundaryPrincipalCurvatures_eq_of_eigenbasis q b ?_ fun i ↦ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · simpa [b] using hSθ
    · simpa [b] using hSz

/-- **The mean curvature of the solid cylinder** is `1/2` at every boundary point, the average of
its principal curvatures `1` and `0`. -/
theorem boundaryMeanCurvature_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
      finrank_euclideanSpace_fin_three
    boundaryMeanCurvature q = 1 / 2 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin_three
  rw [boundaryMeanCurvature_eq_sum_div, boundaryPrincipalCurvatures_solidCylinder q]
  norm_num [Fin.sum_univ_two]

/-- **The solid cylinder is convex**: its principal curvatures `1` and `0` are nonnegative. -/
theorem isConvexAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
      finrank_euclideanSpace_fin_three
    IsConvexAt q := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin_three
  rw [isConvexAt_iff_forall_boundaryPrincipalCurvatures_nonneg,
    boundaryPrincipalCurvatures_solidCylinder q]
  intro i
  fin_cases i <;> simp

/-- **The solid cylinder is nowhere strictly convex**: its principal curvature along the axis is
`0`. -/
theorem not_isStrictlyConvexAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
      finrank_euclideanSpace_fin_three
    ¬ IsStrictlyConvexAt q := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin_three
  rw [isStrictlyConvexAt_iff_forall_boundaryPrincipalCurvatures_pos,
    boundaryPrincipalCurvatures_solidCylinder q]
  intro h
  simpa using h 1

end SolidCylinder

end TauCeti
