/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.InwardUnitNormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Quadric sublevels and the ellipse

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, `A` a symmetric
continuous linear endomorphism of `E` and `c ≠ 0`. The quadratic form `x ↦ ⟪A x, x⟫` has
derivative `v ↦ 2 ⟪A x, v⟫` (`TauCeti.hasFDerivAt_inner_apply_self`), gradient `2 A x` and
Hessian `2 ⟪A v, w⟫` (`TauCeti.Manifold.hessian_inner_apply_self_model_space`); since
`⟪A x, x⟫ = c ≠ 0` forces `A x ≠ 0`, `c` is a regular value
(`TauCeti.isRegularValue_inner_apply_self`). With the metric pulled back along the inclusion
`j : D → E` of the quadric sublevel `D = {⟪A x, x⟫ ≤ c}`, at a boundary point `x` and writing
`U = dj dι u`, `W = dj dι w` for the inclusion `ι : ∂D → D`:

* `dj(ν_in) = -A x / |A x|` (`TauCeti.mfderiv_inwardUnitNormal_quadricSublevel`), and `U ⊥ A x`
  (`TauCeti.inner_mfderiv_boundary_quadricSublevel_eq_zero`);
* `II_q(u, w) = ⟪A U, W⟫ / |A x|` (`TauCeti.boundarySecondFundamentalForm_quadricSublevel_apply`).

**The ellipse** (RiemannianManifoldsWithConvexBoundary §6.1, Checks): for `a, b > 0` the ellipse
`{x₀²/a² + x₁²/b² ≤ 1} ⊆ ℝ²` is the quadric sublevel of `A = diag(a⁻², b⁻²)`
(`TauCeti.inner_ellipseOperator_apply_self`). At its vertex `(a, 0)` the tangent line is the
`x₁`-axis, `|A x| = 1/a` and `II = (a / b²) h`
(`TauCeti.boundarySecondFundamentalForm_ellipse_vertex`): the curvature of the ellipse at its
vertex is `a/b²`.

The sets are written `{x : E | ⟪A x, x⟫ ≤ c}`.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Calculus of `x ↦ ⟪A x, x⟫` -/

section Calculus

variable {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
include hA

/-- For a symmetric `A`, the quadratic form `x ↦ ⟪A x, x⟫` has derivative `v ↦ 2 ⟪A x, v⟫`. -/
theorem hasFDerivAt_inner_apply_self (x : E) :
    HasFDerivAt (fun y : E ↦ ⟪A y, y⟫) ((2 : ℝ) • innerSL ℝ (A x)) x := by
  have hs (v : E) : ⟪A v, x⟫ = ⟪A x, v⟫ := (hA v x).trans (real_inner_comm (A x) v)
  refine (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp [fderivInnerCLM_apply, hs]
  ring

/-- For a symmetric `A`, the quadratic form `x ↦ ⟪A x, x⟫` has gradient `2 A x`. -/
theorem hasGradientAt_inner_apply_self [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E ↦ ⟪A y, y⟫) ((2 : ℝ) • A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_inner_apply_self hA x using 1
  ext v
  simp

omit hA in
/-- The quadratic form `x ↦ ⟪A x, x⟫` is smooth. -/
theorem contMDiff_inner_apply_self (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ⟪A x, x⟫) :=
  (A.contDiff.inner ℝ contDiff_id).contMDiff

/-- For a symmetric `A`, every nonzero value `c` of `x ↦ ⟪A x, x⟫` is a regular value: on the
level, `2 ⟪A x, x⟫ = 2 c ≠ 0`, so the derivative `v ↦ 2 ⟪A x, v⟫` is onto. -/
theorem isRegularValue_inner_apply_self {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪A x, x⟫) c := by
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_inner_apply_self hA x).fderiv]
  intro t
  refine ⟨(t / (2 * c)) • x, ?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right, hx,
    smul_eq_mul]
  field_simp

namespace Manifold

variable [FiniteDimensional ℝ E]

/-- In the standard flat metric, the gradient of `x ↦ ⟪A x, x⟫` for a symmetric `A`, read in `E`,
is `2 A x`. -/
theorem fromTangentSpace_mgradient_inner_apply_self_model_space (x : E) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, E) (fun y : E ↦ ⟪A y, y⟫) x) =
      (2 : ℝ) • A x := by
  rw [mgradient_eq_gradient_of_eq rfl, (hasGradientAt_inner_apply_self hA x).gradient]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- In the standard flat metric, the gradient of `x ↦ ⟪A x, x⟫` for a symmetric `A` has length
`2 ‖A x‖`. -/
theorem norm_mgradient_inner_apply_self_model_space (x : E) :
    ‖mgradient 𝓘(ℝ, E) (fun y : E ↦ ⟪A y, y⟫) x‖ = 2 * ‖A x‖ := by
  rw [norm_tangentSpace_vectorSpace, fromTangentSpace_mgradient_inner_apply_self_model_space hA,
    norm_smul, Real.norm_two]

/-- In the standard flat metric, the Hessian of `x ↦ ⟪A x, x⟫` for a symmetric `A` is
`2 ⟪A v, w⟫`. -/
theorem hessian_inner_apply_self_model_space (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    hessian 𝓘(ℝ, E) (fun y : E ↦ ⟪A y, y⟫) x v w =
      2 * ⟪A (NormedSpace.fromTangentSpace x v), NormedSpace.fromTangentSpace x w⟫ := by
  have hgrad : gradient (fun y : E ↦ ⟪A y, y⟫) = ⇑((2 : ℝ) • A) :=
    funext fun y ↦ (hasGradientAt_inner_apply_self hA y).gradient
  have hd : fderiv ℝ (fun y : E ↦ ⟪A y, y⟫) = ⇑((2 : ℝ) • (innerSL ℝ).comp A) := by
    funext y
    rw [(hasFDerivAt_inner_apply_self hA y).fderiv]
    ext v
    simp
  rw [hessian_eq_iteratedFDeriv_model_space
      (by rw [hgrad]; exact ContinuousLinearMap.differentiableAt _),
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hd,
    ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, Matrix.cons_val_zero, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  exact congrArg (2 * ·) (innerSL_apply_apply ℝ _ _)

end Manifold

end Calculus

/-! ### The quadric sublevel `{⟪A x, x⟫ ≤ c}` -/

section Sublevel

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ}
  {c : ℝ} (hc : c ≠ 0) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the quadric sublevel `{⟪A x, x⟫ ≤ c}`:
`TauCeti.scalarRegularSublevelChartedSpace` for `x ↦ ⟪A x, x⟫` at its regular value `c`. -/
abbrev quadricSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ⟪A x, x⟫ ≤ c} :=
  scalarRegularSublevelChartedSpace ((contMDiff_inner_apply_self A).of_le ENat.LEInfty.out)
    (isRegularValue_inner_apply_self hA hc) hn

/-- The quadric sublevel `{⟪A x, x⟫ ≤ c}` is a smooth manifold with boundary. -/
theorem isManifold_quadricSublevel :
    letI := quadricSublevelChartedSpace hA hc hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | ⟪A x, x⟫ ≤ c} :=
  isManifold_scalarRegularSublevel (isRegularValue_inner_apply_self hA hc) hn ENat.LEInfty.out
    (contMDiff_inner_apply_self A)

/-- The flat metric of `E` pulled back to the quadric sublevel `{⟪A x, x⟫ ≤ c}` along its
inclusion: `TauCeti.scalarRegularSublevelMetric` for `x ↦ ⟪A x, x⟫` at `c`. -/
abbrev quadricSublevelMetric :
    letI := quadricSublevelChartedSpace hA hc hn
    haveI := isManifold_quadricSublevel hA hc hn
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric (contMDiff_inner_apply_self A)
    (isRegularValue_inner_apply_self hA hc) hn

/-- The Riemannian structure of the quadric sublevel given by
`TauCeti.quadricSublevelMetric`. -/
abbrev quadricSublevelRiemannianBundle :
    letI := quadricSublevelChartedSpace hA hc hn
    RiemannianBundle (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := quadricSublevelChartedSpace hA hc hn
  haveI := isManifold_quadricSublevel hA hc hn
  ⟨(quadricSublevelMetric hA hc hn).toRiemannianMetric⟩

/-- The metric `TauCeti.quadricSublevelMetric` of the quadric sublevel is smooth. -/
theorem isContMDiffRiemannianBundle_quadricSublevel :
    letI := quadricSublevelChartedSpace hA hc hn
    haveI := isManifold_quadricSublevel hA hc hn
    letI := quadricSublevelRiemannianBundle hA hc hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := quadricSublevelChartedSpace hA hc hn
  haveI := isManifold_quadricSublevel hA hc hn
  letI := quadricSublevelRiemannianBundle hA hc hn
  ⟨(quadricSublevelMetric hA hc hn).inner, (quadricSublevelMetric hA hc hn).contMDiff,
    fun _ _ _ ↦ rfl⟩

/-- A boundary point `x` of the quadric sublevel lies on the quadric: `⟪A x, x⟫ = c`. -/
theorem inner_apply_self_eq_of_mem_boundary_quadricSublevel
    (q : letI := quadricSublevelChartedSpace hA hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) :
    ⟪A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E), ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = c :=
  (Set.ext_iff.1 (boundary_scalarRegularSublevel (isRegularValue_inner_apply_self hA hc) hn
    le_rfl ((contMDiff_inner_apply_self A).of_le ENat.LEInfty.out)) q).1 q.property

/-- **The inward unit normal of the quadric sublevel.** The differential of the inclusion `j` maps
the inward unit normal at a boundary point `x` to `-A x / ‖A x‖`. -/
theorem mfderiv_inwardUnitNormal_quadricSublevel
    (q : letI := quadricSublevelChartedSpace hA hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace hA hc hn
    haveI := isManifold_quadricSublevel hA hc hn
    letI := quadricSublevelRiemannianBundle hA hc hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
        (inwardUnitNormal q) =
      -(‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖⁻¹ • A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)) := by
  rw [mfderiv_inwardUnitNormal_scalarRegularSublevel (contMDiff_inner_apply_self A)
    (isRegularValue_inner_apply_self hA hc) hn q,
    Manifold.norm_mgradient_inner_apply_self_model_space hA]
  congr 1
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
  rw [map_smul, Manifold.fromTangentSpace_mgradient_inner_apply_self_model_space hA, smul_smul]
  refine Eq.trans ?_ (NormedSpace.fromTangentSpace_apply _ _).symm
  have hAx : A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E) ≠ 0 := by
    intro h
    have h' := inner_apply_self_eq_of_mem_boundary_quadricSublevel hA hc hn q
    rw [h, inner_zero_left] at h'
    exact hc h'.symm
  have : ‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖ ≠ 0 := norm_ne_zero_iff.2 hAx
  congr 1
  field_simp

/-- **Tangent vectors of the boundary of the quadric sublevel** are orthogonal to `A x`: read in
`E` through the inclusions `ι : ∂D → D` and `j : D → E`, `⟪dj dι u, A x⟫ = 0`. -/
theorem inner_mfderiv_boundary_quadricSublevel_eq_zero
    (q : letI := quadricSublevelChartedSpace hA hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace hA hc hn
    haveI := isManifold_quadricSublevel hA hc hn
    letI := quadricSublevelRiemannianBundle hA hc hn
    ⟪(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
              {x : E | ⟪A x, x⟫ ≤ c}) q u) : E),
        A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = 0 := by
  let := quadricSublevelChartedSpace hA hc hn
  have := isManifold_quadricSublevel hA hc hn
  let := quadricSublevelRiemannianBundle hA hc hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
    (contMDiff_inner_apply_self A) (isRegularValue_inner_apply_self hA hc) hn
  have hmem := mem_boundaryTangentSpace_iff_inner_inwardUnitNormal_eq_zero.1
    (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)
  rw [← hj.inner_mfderiv, mfderiv_inwardUnitNormal_quadricSublevel hA hc hn q] at hmem
  -- Stated over `E`, so that it applies to the vectors `dj V : TangentSpace 𝓘(ℝ, E) x`.
  have aux (X y : E) (r : ℝ) (h : ⟪X, -(r • y)⟫ = 0) (hr : r ≠ 0) : ⟪X, y⟫ = 0 := by
    rw [inner_neg_right, inner_smul_right, neg_eq_zero, mul_eq_zero, or_iff_right hr] at h
    exact h
  refine aux _ _ _ hmem (inv_ne_zero (norm_ne_zero_iff.2 fun h ↦ hc ?_))
  have h' := inner_apply_self_eq_of_mem_boundary_quadricSublevel hA hc hn q
  rw [h, inner_zero_left] at h'
  exact h'.symm

/-- **The second fundamental form of the quadric.** At a boundary point `x` of the quadric
sublevel, `II_q(u, w) = ⟪A U, W⟫ / ‖A x‖`, where `U = dj dι u`, `W = dj dι w` for the inclusions
`j : D → E` and `ι : ∂D → D`. -/
theorem boundarySecondFundamentalForm_quadricSublevel_apply
    (q : letI := quadricSublevelChartedSpace hA hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace hA hc hn
    haveI := isManifold_quadricSublevel hA hc hn
    letI := quadricSublevelRiemannianBundle hA hc hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel hA hc hn
    boundarySecondFundamentalForm q u w =
      ⟪A (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q w) : E)⟫ /
        ‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖ := by
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_inner_apply_self A)
    (isRegularValue_inner_apply_self hA hc) hn q u w,
    Manifold.hessian_inner_apply_self_model_space hA,
    Manifold.norm_mgradient_inner_apply_self_model_space hA, mul_div_mul_left _ _ two_ne_zero,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]

end Sublevel

/-! ### The ellipse -/

section Ellipse

/-- The symmetric operator `diag(a⁻², b⁻²)` on `ℝ²`, `x ↦ (x₀ / a², x₁ / b²)`, whose quadric
`⟪A x, x⟫ = x₀²/a² + x₁²/b²` (`TauCeti.inner_ellipseOperator_apply_self`) defines the ellipse with
semi-axes `a` and `b`. -/
def ellipseOperator (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a⁻¹ ^ 2) • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (b⁻¹ ^ 2) • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- The coordinates of `diag(a⁻², b⁻²) x`. -/
theorem ellipseOperator_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseOperator a b x = !₂[a⁻¹ ^ 2 * x 0, b⁻¹ ^ 2 * x 1] := by
  ext i
  fin_cases i <;> simp [ellipseOperator]

/-- `⟪diag(a⁻², b⁻²) v, w⟫ = v₀ w₀ / a² + v₁ w₁ / b²`. -/
theorem inner_ellipseOperator_apply (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipseOperator a b v, w⟫ = a⁻¹ ^ 2 * v 0 * w 0 + b⁻¹ ^ 2 * v 1 * w 1 := by
  rw [ellipseOperator_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- The quadric of `diag(a⁻², b⁻²)` is `x₀²/a² + x₁²/b²`. -/
theorem inner_ellipseOperator_apply_self (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipseOperator a b x, x⟫ = x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 := by
  rw [inner_ellipseOperator_apply]
  field_simp

/-- `diag(a⁻², b⁻²)` is symmetric. -/
theorem isSymmetric_ellipseOperator (a b : ℝ) :
    ((ellipseOperator a b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_ellipseOperator_apply, real_inner_comm, inner_ellipseOperator_apply]
  ring

variable {a b : ℝ}

variable (a b) in
/-- The half-space atlas of the ellipse `{x₀²/a² + x₁²/b² ≤ 1}`, the quadric sublevel of
`diag(a⁻², b⁻²)` at `1`: `TauCeti.quadricSublevelChartedSpace`. -/
abbrev ellipseChartedSpace :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) {x | ⟪ellipseOperator a b x, x⟫ ≤ 1} :=
  quadricSublevelChartedSpace (isSymmetric_ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The ellipse is a smooth manifold with boundary. -/
theorem isManifold_ellipse :
    letI := ellipseChartedSpace a b
    IsManifold (𝓡∂ (1 + 1)) ∞ {x | ⟪ellipseOperator a b x, x⟫ ≤ 1} :=
  isManifold_quadricSublevel (isSymmetric_ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The flat metric of `ℝ²` restricted to the ellipse, `TauCeti.quadricSublevelRiemannianBundle`. -/
abbrev ellipseRiemannianBundle :
    letI := ellipseChartedSpace a b
    RiemannianBundle (fun x : {x | ⟪ellipseOperator a b x, x⟫ ≤ 1} ↦ TangentSpace (𝓡∂ (1 + 1)) x) :=
  quadricSublevelRiemannianBundle (isSymmetric_ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The metric `TauCeti.ellipseRiemannianBundle` of the ellipse is smooth. -/
theorem isContMDiffRiemannianBundle_ellipse :
    letI := ellipseChartedSpace a b
    haveI := isManifold_ellipse a b
    letI := ellipseRiemannianBundle a b
    IsContMDiffRiemannianBundle (𝓡∂ (1 + 1)) ∞ (EuclideanSpace ℝ (Fin (1 + 1)))
      (fun x : {x | ⟪ellipseOperator a b x, x⟫ ≤ 1} ↦ TangentSpace (𝓡∂ (1 + 1)) x) :=
  isContMDiffRiemannianBundle_quadricSublevel (isSymmetric_ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

/-- At a point `x` with `diag(a⁻², b⁻²) x = (a⁻¹, 0)`, for vectors `U`, `W` orthogonal to it (on
the `x₁`-axis), `⟪diag(a⁻², b⁻²) U, W⟫ / a⁻¹ = (a / b²) ⟪U, W⟫`. -/
private theorem inner_ellipseOperator_div_of_vertex (ha : 0 < a) {x U W : EuclideanSpace ℝ (Fin 2)}
    (hx : ellipseOperator a b x = !₂[a⁻¹, 0]) (hU : ⟪U, ellipseOperator a b x⟫ = 0)
    (hW : ⟪W, ellipseOperator a b x⟫ = 0) :
    ⟪ellipseOperator a b U, W⟫ / a⁻¹ = a / b ^ 2 * ⟪U, W⟫ := by
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct] at hU hW
  have hU0 : U 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two, ha.ne'] using hU
  have hW0 : W 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two, ha.ne'] using hW
  rw [inner_ellipseOperator_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, hU0, hW0, star_trivial]
  field_simp
  ring

/-- **Check: the curvature of the ellipse at its vertex.** For `a > 0`, at the vertex `(a, 0)` of
the ellipse `{x₀²/a² + x₁²/b² ≤ 1} ⊆ ℝ²`, the quadric sublevel of `diag(a⁻², b⁻²)`, the second
fundamental form of the boundary is `II = (a / b²) h`. For `a < 0` the vertex formula fails:
`‖A x‖ = 1/|a|` and `II = (|a| / b²) h`. -/
theorem boundarySecondFundamentalForm_ellipse_vertex (ha : 0 < a)
    (q : letI := ellipseChartedSpace a b
      (𝓡∂ (1 + 1)).boundary {x | ⟪ellipseOperator a b x, x⟫ ≤ 1})
    (hq : ((q : {x | ⟪ellipseOperator a b x, x⟫ ≤ 1}) : EuclideanSpace ℝ (Fin 2)) = !₂[a, 0]) :
    letI := ellipseChartedSpace a b
    haveI := isManifold_ellipse a b
    letI := ellipseRiemannianBundle a b
    haveI := isContMDiffRiemannianBundle_ellipse a b
    boundarySecondFundamentalForm q = (a / b ^ 2) • boundaryInducedForm q := by
  have hA := isSymmetric_ellipseOperator a b
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  let := quadricSublevelChartedSpace hA one_ne_zero hn
  have := isManifold_quadricSublevel hA one_ne_zero hn
  let := quadricSublevelRiemannianBundle hA one_ne_zero hn
  have := isContMDiffRiemannianBundle_quadricSublevel hA one_ne_zero hn
  have hAq : ellipseOperator a b ((q : {x | ⟪ellipseOperator a b x, x⟫ ≤ 1}) :
      EuclideanSpace ℝ (Fin 2)) = !₂[a⁻¹, 0] := by
    rw [hq, ellipseOperator_apply]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    field_simp
  have hnorm : ‖ellipseOperator a b ((q : {x | ⟪ellipseOperator a b x, x⟫ ≤ 1}) :
      EuclideanSpace ℝ (Fin 2))‖ = a⁻¹ := by
    rw [hAq, EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two] using Real.sqrt_sq ha.le
  ext u w
  rw [boundarySecondFundamentalForm_quadricSublevel_apply hA one_ne_zero hn q u w, hnorm,
    LinearMap.smul_apply, LinearMap.smul_apply, boundaryInducedForm_apply,
    ← (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel (contMDiff_inner_apply_self _)
      (isRegularValue_inner_apply_self hA one_ne_zero) hn).inner_mfderiv,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply, smul_eq_mul]
  exact inner_ellipseOperator_div_of_vertex ha hAq
    (inner_mfderiv_boundary_quadricSublevel_eq_zero hA one_ne_zero hn q u)
    (inner_mfderiv_boundary_quadricSublevel_eq_zero hA one_ne_zero hn q w)

end Ellipse

end TauCeti
