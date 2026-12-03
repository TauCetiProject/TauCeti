/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.CoshDistance
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary

/-!
# Hyperbolic balls

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let
`TauCeti.UpperHalfSpace E` be the upper half-space model `{(x, t) | 0 < t}` of `E × ℝ` with the
hyperbolic metric `(‖dx‖² + dt²) / t²`. The function `u(x, t) = (‖x‖² + t² + 1) / (2 t)`
(`TauCeti.UpperHalfSpace.coshDistBase`) is the hyperbolic cosine of the distance to the base point
`(0, 1)`, with `Hess u = u g` and `|du|² = u² - 1`. For `R > 0`:

* `cosh R` is a regular value of `u`
  (`TauCeti.UpperHalfSpace.isRegularValue_coshDistBase_cosh`), although `du` vanishes at the base
  point, which lies in `{u ≤ cosh R}`; so the closed ball `{u ≤ cosh R}` of radius `R` is a smooth
  manifold with boundary for the atlas `TauCeti.scalarRegularSublevelChartedSpace`, with the
  pulled-back hyperbolic metric, and its boundary is the sphere `{u = cosh R}`
  (`TauCeti.UpperHalfSpace.coshDistBase_eq_of_mem_boundary_hyperbolicBall`);
* `|du| = sinh R` on the sphere, so `II = Hess u / |du| = cosh R / sinh R · h = coth R · h`
  (`TauCeti.UpperHalfSpace.boundarySecondFundamentalForm_hyperbolicBall`, pointwise
  `TauCeti.UpperHalfSpace.boundarySecondFundamentalForm_hyperbolicBall_apply`), `S = coth R · id`
  (`TauCeti.UpperHalfSpace.boundaryWeingarten_hyperbolicBall`), every principal curvature is
  `coth R` (`TauCeti.UpperHalfSpace.boundaryPrincipalCurvatures_hyperbolicBall`) and so, for
  `n ≥ 1`, is the mean curvature (`TauCeti.UpperHalfSpace.boundaryMeanCurvature_hyperbolicBall`);
* for `n ≥ 1` the boundary sphere is strictly convex at every point
  (`TauCeti.UpperHalfSpace.isStrictlyConvexAt_hyperbolicBall`).

At radius `1` the ball has `II = coth 1 · h` with `1 < coth 1`
(`TauCeti.UpperHalfSpace.boundarySecondFundamentalForm_hyperbolicBall_one`,
`TauCeti.UpperHalfSpace.one_lt_cosh_one_div_sinh_one`): a larger boundary second fundamental form
than the Euclidean unit ball's `II = h`
(`TauCeti.boundarySecondFundamentalForm_closedBall_eq_boundaryInducedForm`) and the spherical
cap's `II = cot 1 · h` with `cot 1 < 1` (`TauCeti.boundarySecondFundamentalForm_sphericalCap_one`).

Mathlib has no hyperbolic cotangent, so `coth R` is written `cosh R / sinh R`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

variable (E) in
/-- The model space `E × ℝ` of the upper half-space has dimension `dim E + 1`. -/
theorem finrank_model : finrank ℝ P = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- For `R ≠ 0`, `cosh R` is a regular value of `u`: its gradient vanishes only at the base point,
where `u = 1`. -/
theorem isRegularValue_coshDistBase_cosh {R : ℝ} (hR : R ≠ 0) :
    IsRegularValue J 𝓘(ℝ) (coshDistBase : UpperHalfSpace E → ℝ) (Real.cosh R) := by
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_mvfderiv_ne_zero, Ne, ← Manifold.mgradient_eq_zero_iff]
  exact mgradient_coshDistBase_ne_zero_of_eq_cosh hR hx

variable {R : ℝ} (hR : 0 < R)

/-- The half-space atlas of the hyperbolic ball `{u ≤ cosh R}`:
`TauCeti.scalarRegularSublevelChartedSpace` for `u` at `cosh R`. -/
abbrev hyperbolicBallChartedSpace :
    ChartedSpace (EuclideanHalfSpace (finrank ℝ E + 1))
      {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R} :=
  scalarRegularSublevelChartedSpace ((contMDiff_coshDistBase (E := E)).of_le le_top)
    (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E)

/-- The hyperbolic ball is a smooth manifold with boundary. -/
theorem isManifold_hyperbolicBall :
    letI := hyperbolicBallChartedSpace (E := E) hR
    IsManifold (𝓡∂ (finrank ℝ E + 1)) ∞ {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R} :=
  isManifold_scalarRegularSublevel (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E)
    ENat.LEInfty.out (contMDiff_coshDistBase.of_le le_top)

/-- The hyperbolic metric pulled back to the ball along its inclusion
(`TauCeti.scalarRegularSublevelMetric` for `u` at `cosh R`), as a Riemannian bundle structure. -/
abbrev hyperbolicBallRiemannianBundle :
    letI := hyperbolicBallChartedSpace (E := E) hR
    RiemannianBundle (fun x : {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R} ↦
      TangentSpace (𝓡∂ (finrank ℝ E + 1)) x) :=
  letI := hyperbolicBallChartedSpace (E := E) hR
  haveI := isManifold_hyperbolicBall (E := E) hR
  ⟨(scalarRegularSublevelMetric (contMDiff_coshDistBase.of_le le_top)
    (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E)).toRiemannianMetric⟩

/-- The pulled-back hyperbolic metric of the ball is smooth. -/
theorem isContMDiffRiemannianBundle_hyperbolicBall :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    IsContMDiffRiemannianBundle (𝓡∂ (finrank ℝ E + 1)) ∞
      (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))
      (fun x : {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R} ↦
        TangentSpace (𝓡∂ (finrank ℝ E + 1)) x) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel (contMDiff_coshDistBase.of_le le_top)
    (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E)

/-- A boundary point of the hyperbolic ball lies on the sphere `u = cosh R`. -/
theorem coshDistBase_eq_of_mem_boundary_hyperbolicBall
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    coshDistBase ((q : {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
      UpperHalfSpace E) = Real.cosh R :=
  (Set.ext_iff.1 (boundary_scalarRegularSublevel (isRegularValue_coshDistBase_cosh hR.ne')
    (finrank_model E) le_rfl (contMDiff_coshDistBase.of_le le_top)) q).1 q.property

/-- **The second fundamental form of a hyperbolic ball, pointwise.** For `R > 0`, the boundary
sphere of the ball `{u ≤ cosh R}` of the upper half-space has
`II(v, w) = coth R · h(v, w) = (cosh R / sinh R) h(v, w)`. -/
theorem boundarySecondFundamentalForm_hyperbolicBall_apply
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R})
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) q) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundarySecondFundamentalForm q v w =
      Real.cosh R / Real.sinh R * boundaryInducedForm q v w := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  have hx := coshDistBase_eq_of_mem_boundary_hyperbolicBall hR q
  have hf : ContMDiff J 𝓘(ℝ) ∞ (coshDistBase : UpperHalfSpace E → ℝ) :=
    contMDiff_coshDistBase.of_le le_top
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply hf
      (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E) q v w,
    boundaryInducedForm_scalarRegularSublevel_apply hf
      (isRegularValue_coshDistBase_cosh hR.ne') (finrank_model E) q v w,
    hessian_coshDistBase, hx, norm_mgradient_coshDistBase_of_eq_cosh hx, abs_of_pos hR]
  ring

/-- **The second fundamental form of a hyperbolic ball.** For `R > 0`, the boundary sphere of the
ball `{u ≤ cosh R}` of the upper half-space has `II = coth R · h`. -/
theorem boundarySecondFundamentalForm_hyperbolicBall
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundarySecondFundamentalForm q = (Real.cosh R / Real.sinh R) • boundaryInducedForm q := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  ext v w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact boundarySecondFundamentalForm_hyperbolicBall_apply hR q v w

/-- **The Weingarten map of a hyperbolic ball** is `S = coth R · id`. -/
theorem boundaryWeingarten_hyperbolicBall
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundaryWeingarten q = (Real.cosh R / Real.sinh R) • LinearMap.id := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  exact (boundaryWeingarten_eq_smul_id_iff q _).2
    (boundarySecondFundamentalForm_hyperbolicBall hR q)

/-- **The principal curvatures of a hyperbolic ball** are all `coth R`. -/
theorem boundaryPrincipalCurvatures_hyperbolicBall
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R})
    (i : Fin (finrank ℝ E)) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundaryPrincipalCurvatures q i = Real.cosh R / Real.sinh R := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  exact boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_hyperbolicBall hR q) i

/-- **The mean curvature of a hyperbolic ball** is `coth R`, for `dim E ≥ 1`. -/
theorem boundaryMeanCurvature_hyperbolicBall [NeZero (finrank ℝ E)]
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundaryMeanCurvature q = Real.cosh R / Real.sinh R := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  exact boundaryMeanCurvature_eq_of_boundaryWeingarten_eq_smul
    (boundaryWeingarten_hyperbolicBall hR q)

/-- **Hyperbolic balls are strictly convex.** For `dim E ≥ 1` and `R > 0`, the boundary sphere of
the ball `{u ≤ cosh R}` is strictly convex at every point, since `coth R > 0`. -/
theorem isStrictlyConvexAt_hyperbolicBall [NeZero (finrank ℝ E)]
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    IsStrictlyConvexAt q := by
  let := hyperbolicBallChartedSpace (E := E) hR
  have := isManifold_hyperbolicBall (E := E) hR
  let := hyperbolicBallRiemannianBundle (E := E) hR
  have := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
  rw [isStrictlyConvexAt_iff_of_eq_mul (fun v hv ↦ boundaryInducedForm_self_pos q hv)
    (fun v ↦ boundarySecondFundamentalForm_hyperbolicBall_apply hR q v v)]
  exact div_pos (Real.cosh_pos R) (Real.sinh_pos_iff.2 hR)

/-- `coth 1 > 1`, since `sinh 1 < cosh 1`. -/
theorem one_lt_cosh_one_div_sinh_one : 1 < Real.cosh 1 / Real.sinh 1 :=
  (one_lt_div (Real.sinh_pos_iff.2 one_pos)).2 (Real.sinh_lt_cosh 1)

/-- **Check: radius one.** The hyperbolic ball of radius `1` has `II = coth 1 · h`, where
`coth 1 > 1` (`TauCeti.UpperHalfSpace.one_lt_cosh_one_div_sinh_one`): a larger boundary second
fundamental form than the Euclidean unit ball's `II = h`
(`TauCeti.boundarySecondFundamentalForm_closedBall_eq_boundaryInducedForm`). -/
theorem boundarySecondFundamentalForm_hyperbolicBall_one (hR1 : R = 1)
    (q : letI := hyperbolicBallChartedSpace (E := E) hR
      (𝓡∂ (finrank ℝ E + 1)).boundary
        {x : UpperHalfSpace E | coshDistBase x ≤ Real.cosh R}) :
    letI := hyperbolicBallChartedSpace (E := E) hR
    haveI := isManifold_hyperbolicBall (E := E) hR
    letI := hyperbolicBallRiemannianBundle (E := E) hR
    haveI := isContMDiffRiemannianBundle_hyperbolicBall (E := E) hR
    boundarySecondFundamentalForm q = (Real.cosh 1 / Real.sinh 1) • boundaryInducedForm q := by
  subst hR1
  exact boundarySecondFundamentalForm_hyperbolicBall hR q

end TauCeti.UpperHalfSpace
