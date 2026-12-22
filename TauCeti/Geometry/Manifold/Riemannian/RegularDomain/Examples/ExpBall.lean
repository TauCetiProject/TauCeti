/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Examples.RegularDomain
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Outward

/-!
# The closed unit ball through the defining function `e^{⟪e, x⟫} (1 - ‖x‖²)`

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, and `e : E`. The
function `ρ(x) = e^{⟪e, x⟫} (1 - ‖x‖²)` has `0` as a regular value and `{ρ ≥ 0}` is the closed unit
ball (`TauCeti.isRegularValue_exp_inner_mul_one_sub_norm_sq`,
`TauCeti.setOf_nonneg_exp_inner_mul_one_sub_norm_sq`). This file builds the regular domain
`{ρ ≥ 0} = {-ρ ≤ 0}` from this defining function (`TauCeti.expInnerBallFun` for `-ρ`, with the
atlas `TauCeti.expInnerBallChartedSpace` and the pulled-back metric
`TauCeti.expInnerBallRiemannianBundle`), whose boundary is the unit sphere
(`TauCeti.mem_boundary_expInnerBall_iff`) with tangent vectors orthogonal to the point
(`TauCeti.inner_mfderiv_subtypeVal_expInnerBall_boundary`), and computes its boundary geometry with
the formulas of `TauCeti.boundarySecondFundamentalForm_scalarRegularSublevel_apply`.

On the unit sphere and for vectors `U`, `W` orthogonal to the point `x`, the multiplier `e^{⟪e, x⟫}`
multiplies both the tangential Hessian and the length of the gradient of `-ρ`:
`Hess(-ρ)(U, W) = 2 e^{⟪e, x⟫} ⟪U, W⟫` (`TauCeti.hessian_expInnerBallFun`) and
`|grad(-ρ)| = 2 e^{⟪e, x⟫}` (`TauCeti.norm_mgradient_expInnerBallFun`). So the second fundamental
form of the boundary sphere is its induced metric, `II = h`
(`TauCeti.boundarySecondFundamentalForm_expInnerBall`), as for the defining function `1 - ‖x‖²`
(`TauCeti.boundarySecondFundamentalForm_normSqSublevel_one_eq_boundaryInducedForm`).

The agreement is no accident: the identity of points is a Riemannian isometry from the closed unit
ball built from `1 - ‖x‖²` onto the one built from `ρ`
(`TauCeti.normSqSublevelRiemannianIsometryExpInnerBall`), an instance of the independence of a
regular domain from its defining function (`TauCeti.scalarRegularSublevelRiemannianIsometryOfEq`).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace Gradient

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `-ρ(x) = -e^{⟪e, x⟫} (1 - ‖x‖²)`, whose sublevel `{-ρ ≤ 0}` is the closed unit
ball. -/
abbrev expInnerBallFun (e : E) : E → ℝ :=
  fun x ↦ -(Real.exp ⟪e, x⟫ * (1 - ‖x‖ ^ 2))

/-- The derivative of `-ρ` at `y`: `e^{⟪e, y⟫} (2 ⟪y, ·⟫ - (1 - ‖y‖²) ⟪e, ·⟫)`. -/
private def expInnerBallDeriv (e y : E) : E →L[ℝ] ℝ :=
  Real.exp ⟪e, y⟫ • ((2 : ℝ) • innerSL ℝ y - (1 - ‖y‖ ^ 2) • innerSL ℝ e)

private theorem hasFDerivAt_expInnerBallFun (e x : E) :
    HasFDerivAt (expInnerBallFun e) (expInnerBallDeriv e x) x := by
  have hA : HasFDerivAt (fun y : E ↦ Real.exp ⟪e, y⟫) (Real.exp ⟪e, x⟫ • innerSL ℝ e) x :=
    ((innerSL ℝ e).hasFDerivAt (x := x)).exp
  convert (hA.mul (hasFDerivAt_one_sub_norm_sq x)).neg using 1
  ext v
  simp only [expInnerBallDeriv, smul_apply, sub_apply, add_apply, neg_apply, coe_innerSL_apply,
    smul_eq_mul]
  ring

/-- The function `-ρ(x) = -e^{⟪e, x⟫} (1 - ‖x‖²)` is smooth. -/
theorem contDiff_expInnerBallFun (e : E) : ContDiff ℝ ∞ (expInnerBallFun e) := by
  have hI : ContDiff ℝ ∞ fun x : E ↦ ⟪e, x⟫ := (innerSL ℝ e).contDiff
  exact (hI.exp.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).neg

/-- The function `-ρ(x) = -e^{⟪e, x⟫} (1 - ‖x‖²)` is smooth, as a map of manifolds. -/
theorem contMDiff_expInnerBallFun (e : E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (expInnerBallFun e) :=
  (contDiff_expInnerBallFun e).contMDiff

/-- `0` is a regular value of `-ρ(x) = -e^{⟪e, x⟫} (1 - ‖x‖²)`. -/
theorem isRegularValue_expInnerBallFun (e : E) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (expInnerBallFun e) 0 :=
  (isRegularValue_neg_iff (g := fun x : E ↦ Real.exp ⟪e, x⟫ * (1 - ‖x‖ ^ 2)) (c := 0)).2
    (by rw [neg_zero]; exact isRegularValue_exp_inner_mul_one_sub_norm_sq e)

/-- The sublevel `{-ρ ≤ 0}` is the closed unit ball. -/
theorem setOf_expInnerBallFun_nonpos (e : E) :
    {x : E | expInnerBallFun e x ≤ 0} = Metric.closedBall 0 1 := by
  rw [← setOf_nonneg_exp_inner_mul_one_sub_norm_sq e]
  ext x
  simp

/-- The closed unit ball `{‖x‖² ≤ 1}` is the sublevel `{-ρ ≤ 0}` of
`-ρ(x) = -e^{⟪e, x⟫} (1 - ‖x‖²)`. -/
theorem setOf_norm_sq_le_one_eq_setOf_expInnerBallFun_nonpos (e : E) :
    {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} = {x : E | expInnerBallFun e x ≤ 0} := by
  ext x
  simp [mul_nonneg_iff_of_pos_left (Real.exp_pos _)]

/-- `-ρ` vanishes exactly on the unit sphere. -/
theorem expInnerBallFun_eq_zero_iff (e : E) {x : E} : expInnerBallFun e x = 0 ↔ ‖x‖ = 1 := by
  rw [neg_eq_zero, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

omit [InnerProductSpace ℝ E] in
/-- On the unit sphere, `1 - ‖x‖² = 0`. -/
private theorem one_sub_norm_sq_eq_zero_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    1 - ‖x‖ ^ 2 = 0 := by
  rw [hx]
  norm_num

/-- The second derivative of `-ρ` on vectors orthogonal to a point `x` of the unit sphere, by the
product rule `TauCeti.fderiv_fderiv_fun_mul_apply`: the factor `1 - ‖x‖²` and its derivative in
the directions `U`, `W` vanish, leaving `-e^{⟪e, x⟫} D²(1 - ‖·‖²)(U, W)`. -/
private theorem fderiv_fderiv_expInnerBallFun (e : E) {x : E}
    (hx : ‖x‖ = 1) {U W : E} (hU : ⟪x, U⟫ = 0) (hW : ⟪x, W⟫ = 0) :
    fderiv ℝ (fderiv ℝ (expInnerBallFun e)) x U W = 2 * Real.exp ⟪e, x⟫ * ⟪U, W⟫ := by
  have hf : ContDiff ℝ 2 fun y : E ↦ Real.exp ⟪e, y⟫ := (innerSL ℝ e).contDiff.exp
  have hg : ContDiff ℝ 2 fun y : E ↦ 1 - ‖y‖ ^ 2 := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hneg : fderiv ℝ (expInnerBallFun e) =
      -fderiv ℝ fun y : E ↦ Real.exp ⟪e, y⟫ * (1 - ‖y‖ ^ 2) :=
    funext fun _ ↦ fderiv_neg
  rw [hneg, fderiv_neg, neg_apply, neg_apply,
    fderiv_fderiv_fun_mul_apply hf.contDiffAt hg.contDiffAt, fderiv_fderiv_one_sub_norm_sq_apply,
    (hasFDerivAt_one_sub_norm_sq x).fderiv, one_sub_norm_sq_eq_zero_of_norm_eq_one hx]
  simp only [neg_apply, smul_apply, coe_innerSL_apply, hU, hW]
  ring

/-- **The tangential Hessian of `-ρ` on the unit sphere**: at `x` with `‖x‖ = 1`, for `U` and
`W` orthogonal to `x`, `Hess(-ρ)(U, W) = 2 e^{⟪e, x⟫} ⟪U, W⟫`. -/
theorem hessian_expInnerBallFun [FiniteDimensional ℝ E] (e : E) {x : E} (hx : ‖x‖ = 1)
    {U W : TangentSpace 𝓘(ℝ, E) x} (hU : ⟪x, NormedSpace.fromTangentSpace x U⟫ = 0)
    (hW : ⟪x, NormedSpace.fromTangentSpace x W⟫ = 0) :
    Manifold.hessian 𝓘(ℝ, E) (expInnerBallFun e) x U W =
      2 * Real.exp ⟪e, x⟫ *
        ⟪NormedSpace.fromTangentSpace x U, NormedSpace.fromTangentSpace x W⟫ := by
  have hgrad : DifferentiableAt ℝ (∇ (expInnerBallFun e)) x :=
    (((contDiff_expInnerBallFun e).contDiffAt.gradient_right (m := 1) (by simp)).differentiableAt
      one_ne_zero)
  rw [Manifold.hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val, NormedSpace.fromTangentSpace_apply] at hU hW ⊢
  exact fderiv_fderiv_expInnerBallFun e hx hU hW

/-- On the unit sphere the derivative of `-ρ` is `2 e^{⟪e, x⟫} ⟪x, ·⟫`. -/
private theorem expInnerBallDeriv_of_norm_eq_one (e : E) {x : E} (hx : ‖x‖ = 1) :
    expInnerBallDeriv e x = (2 * Real.exp ⟪e, x⟫) • innerSL ℝ x := by
  ext v
  simp only [expInnerBallDeriv, one_sub_norm_sq_eq_zero_of_norm_eq_one hx, zero_smul, sub_zero,
    smul_apply, smul_eq_mul]
  ring

/-- On the unit sphere, the derivative of `-ρ` vanishes exactly on the vectors orthogonal to the
point. -/
private theorem expInnerBallDeriv_apply_eq_zero_iff (e : E) {x : E} (hx : ‖x‖ = 1) (v : E) :
    expInnerBallDeriv e x v = 0 ↔ ⟪x, v⟫ = 0 := by
  rw [expInnerBallDeriv_of_norm_eq_one e hx, smul_apply, innerSL_apply_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (by positivity)]

/-- The length of the gradient of `-ρ` at a point `x` of the unit sphere is `2 e^{⟪e, x⟫}`. -/
theorem norm_mgradient_expInnerBallFun [FiniteDimensional ℝ E] (e : E) {x : E} (hx : ‖x‖ = 1) :
    ‖Manifold.mgradient 𝓘(ℝ, E) (expInnerBallFun e) x‖ = 2 * Real.exp ⟪e, x⟫ := by
  rw [Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, gradient,
    (hasFDerivAt_expInnerBallFun e x).fderiv, expInnerBallDeriv_of_norm_eq_one e hx]
  simp [norm_smul, hx]

variable [FiniteDimensional ℝ E] (e : E) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the closed unit ball `{-ρ ≤ 0}` defined through
`ρ(x) = e^{⟪e, x⟫} (1 - ‖x‖²)`: `TauCeti.scalarRegularSublevelChartedSpace` for `-ρ` at its regular
value `0`. -/
abbrev expInnerBallChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | expInnerBallFun e x ≤ 0} :=
  scalarRegularSublevelChartedSpace ((contMDiff_expInnerBallFun e).of_le ENat.LEInfty.out)
    (isRegularValue_expInnerBallFun e) hn

/-- A point of the closed unit ball `{-ρ ≤ 0}` is a boundary point exactly when it lies on the
unit sphere. -/
theorem mem_boundary_expInnerBall_iff (x : {x : E | expInnerBallFun e x ≤ 0}) :
    letI := expInnerBallChartedSpace e hn
    x ∈ (𝓡∂ (n + 1)).boundary {x : E | expInnerBallFun e x ≤ 0} ↔ ‖(x : E)‖ = 1 := by
  rw [boundary_scalarRegularSublevel (isRegularValue_expInnerBallFun e) hn ENat.LEInfty.out
    (contMDiff_expInnerBallFun e), mem_ofPred_eq, expInnerBallFun_eq_zero_iff]

/-- A boundary point of the closed unit ball `{-ρ ≤ 0}` lies on the unit sphere. -/
theorem norm_eq_one_of_mem_boundary_expInnerBall
    (q : letI := expInnerBallChartedSpace e hn
      (𝓡∂ (n + 1)).boundary {x : E | expInnerBallFun e x ≤ 0}) :
    ‖((q : {x : E | expInnerBallFun e x ≤ 0}) : E)‖ = 1 :=
  (mem_boundary_expInnerBall_iff e hn q).1 q.property

/-- The closed unit ball `{-ρ ≤ 0}` is a smooth manifold with boundary. -/
theorem isManifold_expInnerBall :
    letI := expInnerBallChartedSpace e hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | expInnerBallFun e x ≤ 0} :=
  isManifold_scalarRegularSublevel (isRegularValue_expInnerBallFun e) hn ENat.LEInfty.out
    (contMDiff_expInnerBallFun e)

/-- At a point `q` of the boundary sphere of the closed unit ball `{-ρ ≤ 0}`, the tangent vectors
of the boundary, read in `E`, are orthogonal to `q`. -/
theorem inner_mfderiv_subtypeVal_expInnerBall_boundary
    (q : letI := expInnerBallChartedSpace e hn
      (𝓡∂ (n + 1)).boundary {x : E | expInnerBallFun e x ≤ 0})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := expInnerBallChartedSpace e hn
    ⟪((q : {x : E | expInnerBallFun e x ≤ 0}) : E),
      NormedSpace.fromTangentSpace ((q : {x : E | expInnerBallFun e x ≤ 0}) : E)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | expInnerBallFun e x ≤ 0} → E) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | expInnerBallFun e x ≤ 0} →
              {x : E | expInnerBallFun e x ≤ 0}) q u))⟫ = 0 := by
  let := expInnerBallChartedSpace e hn
  have := isManifold_expInnerBall e hn
  have h0 := (mvfderiv_mfderiv_subtypeVal_scalarRegularSublevel_eq_zero_iff
    ((contMDiff_expInnerBallFun e).of_le ENat.LEInfty.out) hn
    (isRegularValue_expInnerBallFun e) _).2
    (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)
  rw [mvfderiv_eq_fderiv_apply, (hasFDerivAt_expInnerBallFun e _).fderiv] at h0
  rw [NormedSpace.fromTangentSpace_apply]
  exact (expInnerBallDeriv_apply_eq_zero_iff e
    (norm_eq_one_of_mem_boundary_expInnerBall e hn q) _).1 h0

/-- The flat metric pulled back to the closed unit ball `{-ρ ≤ 0}` along its inclusion, as a
Riemannian bundle structure. -/
abbrev expInnerBallRiemannianBundle :
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    RiemannianBundle (fun x : {x : E | expInnerBallFun e x ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := expInnerBallChartedSpace e hn
  haveI := isManifold_expInnerBall e hn
  ⟨(scalarRegularSublevelMetric (contMDiff_expInnerBallFun e)
      (isRegularValue_expInnerBallFun e) hn).toRiemannianMetric⟩

/-- The pulled-back metric of the closed unit ball `{-ρ ≤ 0}` is smooth. -/
theorem isContMDiffRiemannianBundle_expInnerBall :
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    letI := expInnerBallRiemannianBundle e hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | expInnerBallFun e x ≤ 0} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel (contMDiff_expInnerBallFun e)
    (isRegularValue_expInnerBallFun e) hn

/-- **`II = h` through the defining function `e^{⟪e, x⟫} (1 - ‖x‖²)`.** For the closed unit ball
`{ρ ≥ 0}` built from `ρ(x) = e^{⟪e, x⟫} (1 - ‖x‖²)`, the second fundamental form of the boundary
sphere is its induced metric. -/
theorem boundarySecondFundamentalForm_expInnerBall
    (q : letI := expInnerBallChartedSpace e hn
      (𝓡∂ (n + 1)).boundary {x : E | expInnerBallFun e x ≤ 0}) :
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    letI := expInnerBallRiemannianBundle e hn
    haveI := isContMDiffRiemannianBundle_expInnerBall e hn
    boundarySecondFundamentalForm q = boundaryInducedForm q := by
  let := expInnerBallChartedSpace e hn
  have := isManifold_expInnerBall e hn
  let := expInnerBallRiemannianBundle e hn
  have := isContMDiffRiemannianBundle_expInnerBall e hn
  have hq1 := norm_eq_one_of_mem_boundary_expInnerBall e hn q
  ext u w
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply (contMDiff_expInnerBallFun e)
      (isRegularValue_expInnerBallFun e) hn q u w,
    boundaryInducedForm_scalarRegularSublevel_apply (contMDiff_expInnerBallFun e)
      (isRegularValue_expInnerBallFun e) hn q u w,
    hessian_expInnerBallFun e hq1 (inner_mfderiv_subtypeVal_expInnerBall_boundary e hn q u)
      (inner_mfderiv_subtypeVal_expInnerBall_boundary e hn q w),
    norm_mgradient_expInnerBallFun e hq1,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  have hexp := (Real.exp_pos ⟪e, (q : E)⟫).ne'
  field_simp

/-- **The two presentations of the closed unit ball agree.** The identity of points is a
Riemannian isometry from the closed unit ball `{‖x‖² ≤ 1}`, the regular domain of the defining
function `1 - ‖x‖²`, onto the closed unit ball `{-ρ ≤ 0}` built from
`ρ(x) = e^{⟪e, x⟫} (1 - ‖x‖²)`, each with its atlas and its pulled-back flat metric. -/
def normSqSublevelRiemannianIsometryExpInnerBall :
    letI := normSqSublevelChartedSpace one_pos hn
    haveI := isManifold_normSqSublevel one_pos hn ENat.LEInfty.out
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    letI := normSqSublevelRiemannianBundle one_pos hn
    letI := expInnerBallRiemannianBundle e hn
    RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}
      {x : E | expInnerBallFun e x ≤ 0} :=
  scalarRegularSublevelRiemannianIsometryOfEq (contDiff_norm_sq ℝ).contMDiff
    (isRegularValue_norm_sq one_ne_zero) hn (contMDiff_expInnerBallFun e)
    (isRegularValue_expInnerBallFun e) (setOf_norm_sq_le_one_eq_setOf_expInnerBallFun_nonpos e)

/-- The Riemannian isometry `TauCeti.normSqSublevelRiemannianIsometryExpInnerBall` is the identity
on points. -/
@[simp]
theorem coe_normSqSublevelRiemannianIsometryExpInnerBall_apply (x : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}) :
    letI := normSqSublevelChartedSpace one_pos hn
    haveI := isManifold_normSqSublevel one_pos hn ENat.LEInfty.out
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    letI := normSqSublevelRiemannianBundle one_pos hn
    letI := expInnerBallRiemannianBundle e hn
    (normSqSublevelRiemannianIsometryExpInnerBall e hn x : E) = x :=
  coe_scalarRegularSublevelRiemannianIsometryOfEq_apply _ _ hn _ _ _ x

/-- The inverse of the Riemannian isometry `TauCeti.normSqSublevelRiemannianIsometryExpInnerBall`
is the identity on points. -/
@[simp]
theorem coe_normSqSublevelRiemannianIsometryExpInnerBall_symm_apply
    (x : {x : E | expInnerBallFun e x ≤ 0}) :
    letI := normSqSublevelChartedSpace one_pos hn
    haveI := isManifold_normSqSublevel one_pos hn ENat.LEInfty.out
    letI := expInnerBallChartedSpace e hn
    haveI := isManifold_expInnerBall e hn
    letI := normSqSublevelRiemannianBundle one_pos hn
    letI := expInnerBallRiemannianBundle e hn
    ((normSqSublevelRiemannianIsometryExpInnerBall e hn).symm x : E) = x :=
  coe_scalarRegularSublevelRiemannianIsometryOfEq_symm_apply _ _ hn _ _ _ x

end TauCeti
