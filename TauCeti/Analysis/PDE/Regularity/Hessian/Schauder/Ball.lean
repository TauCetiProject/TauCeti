/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Frontier
public import TauCeti.Analysis.Holder.OpenSet.Laplacian
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
import TauCeti.Analysis.Holder.C2HolderBoundary.Ball
import TauCeti.Analysis.Holder.ChangeOfVariables
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.FlatBoundary.Basic
import TauCeti.Analysis.PDE.Perron.Poisson
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kellogg's theorem on a ball

Let `0 < α < 1` and let `B = ball x₀ R` be a ball in `ℝ^{n+1}`. This file proves Kellogg's theorem
on `B`: for every `α`-Hölder `f` on `B`, the Dirichlet problem `Δu = f` in `B`, `u = 0` on the
sphere, has a solution in `C^{2,α}(B)`. In the language of the method of continuity, the Laplacian
maps the elements of `C^{2,α}(B)` vanishing on `∂B` onto `C^{0,α}(B)`
(`TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL_of_eq_ball`). This is the hypothesis
under which the method of continuity solves the Dirichlet problem in `C^{2,α}` for a general
uniformly elliptic operator with Hölder coefficients and `c ≤ 0`
(`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL`). Together they give
the Schauder theory of the Dirichlet problem on balls (Gilbarg–Trudinger, Theorem 6.14, for balls):
for `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` with coefficients in `C^{0,α}(B)`, `a` uniformly
elliptic and `c ≤ 0`, the operator `L` is an isomorphism of Banach spaces from the elements of
`C^{2,α}(B)` vanishing on `∂B` onto `C^{0,α}(B)`
(`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball`), and for
all `f ∈ C^{0,α}(B)` and `φ ∈ C^{2,α}(B)` the problem `L u = f` in `B`, `u = φ` on `∂B` has exactly
one solution `u ∈ C^{2,α}(B)` (in the `TauCeti.CkHolderSpaceOn` namespace,
`existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq_of_eq_ball`).

Perron's method produces a solution that is only `C²` in `B` and continuous on its closure
(`TauCeti.PDE.exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier`). The content is
the regularity of such solutions up to the sphere
(`PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_laplacian_of_continuousOn`, in
the `TauCeti` namespace): if `u` is `C²` in `B`, continuous on its closure, zero on the sphere, and
`Δu` is `α`-Hölder in `B` near each point of the closed ball, then so is `D²u`.

## The argument

At a point `ξ = x₀ + R ν` of the sphere, invert in the antipode `p = x₀ - R ν`. Up to a rigid
motion and a dilation, the inversion in the unit sphere about the origin carries the half-space
`1 < z 0` onto the ball of radius `1 / 2` about `e₀ / 2`, its boundary hyperplane onto the sphere
minus the origin, and fixes `e₀`. Composing with the translation by `e₀` gives the Kelvin chart
`Φ`, which maps the half-space `0 < y 0` onto `B`, the hyperplane `y 0 = 0` onto the sphere minus
`p`, and the origin to `ξ`.

* **The Kelvin transform.** The Kelvin pullback `W y = ‖y + e₀‖^(2 - N) u (Φ y)`, `N = n + 1`, is
  `C²` above the hyperplane, continuous up to it and zero on it, and by the transformation law of
  the Laplacian under the Kelvin transform (`TauCeti.laplacian_kelvinTransform`)
  `ΔW y = ‖y + e₀‖^(-N-2) (2R)² Δu (Φ y)`, which is `α`-Hölder above the hyperplane near each point
  of the closed half-space.
* **The flat case.** Regularity up to a flat boundary
  (`TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_laplacian_of_continuousOn`)
  makes `D²W` `α`-Hölder above the hyperplane near the origin.
* **Back to the ball.** The Kelvin transform is an involution, so `u = c · (W ∘ Φ⁻¹)` near `ξ`,
  with `Φ⁻¹` and `c` smooth away from `p`. The second derivative of such a composite is `α`-Hölder
  on the part of a small ball about `ξ` inside `B`
  (`TauCeti.exists_holderOnWith_iteratedFDeriv_two_smul_comp`).

Away from the sphere this is the interior regularity. The local Hölder bounds near the points of
the compact closed ball patch to a Hölder bound on `B`
(`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), and with the bounds on `u` and `Du` this
places the Perron solution in `C^{2,α}(B)`.

## Main declarations

* `PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_laplacian_of_continuousOn`:
  `C^{2,α}` regularity up to the sphere for solutions continuous up to it.
* `TauCeti.PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_ball`: for
  `α`-Hölder `g` on `B`, the solution of `Δv = g` in `B` vanishing on the sphere has `α`-Hölder
  second derivative on `B`.
* `TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL_of_eq_ball`: Kellogg's theorem on a
  ball, in `C^{2,α}(B)`.
* `TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball` and
  `existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq_of_eq_ball`:
  the Dirichlet problem for a uniformly elliptic `L` with `c ≤ 0` on a ball is well posed in
  `C^{2,α}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 6.13 and 6.14 and Lemma 6.18 (regularity up to the boundary and the Dirichlet problem
  in `C^{2,α}`).
* O. D. Kellogg, *Harmonic functions and Green's integral*, Trans. Amer. Math. Soc. 13 (1912),
  109–132.
* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Chapter 4 (the Kelvin transform).
-/

public section

noncomputable section

open EuclideanGeometry InnerProductSpace Laplacian Metric Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The first coordinate vector `e₀`, the inner normal of the half-space `0 < x 0`. -/
local notation "e₀" => (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : E)

private theorem norm_e₀ : ‖e₀‖ = 1 := by simp

private theorem inner_e₀ (y : E) : ⟪y, e₀⟫ = y 0 :=
  EuclideanSpace.real_inner_single_one_right y 0

private theorem add_e₀_apply_zero (y : E) : (y + e₀) 0 = y 0 + 1 := by simp

/-! ### The Kelvin chart at a point of a sphere -/

/-- The reflection exchanging `e₀` and a unit vector `ν`. -/
private def sphereRot (ν : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₀ - ν))ᗮ.reflection

private theorem sphereRot_e₀ {ν : E} (hν : ‖ν‖ = 1) : sphereRot ν e₀ = ν :=
  Submodule.reflection_sub (by rw [norm_e₀, hν])

private theorem sphereRot_sphereRot (ν v : E) : sphereRot ν (sphereRot ν v) = v :=
  Submodule.reflection_reflection _ v

private theorem sphereRot_self {ν : E} (hν : ‖ν‖ = 1) : sphereRot ν ν = e₀ := by
  have h := sphereRot_sphereRot ν e₀
  rwa [sphereRot_e₀ hν] at h

/-- The inversion in the unit sphere carries the open half-space `1 < z 0` into the ball of radius
`1 / 2` about `e₀ / 2`; more precisely `‖z* - e₀ / 2‖² = 1 / 4 + (1 - z 0) / ‖z‖²`. -/
private theorem norm_inversion_sub_half_sq {z : E} (hz : z ≠ 0) :
    ‖inversion 0 1 z - (1 / 2 : ℝ) • e₀‖ ^ 2 = 1 / 4 + (1 - z 0) / ‖z‖ ^ 2 := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hι : inversion 0 1 z = (‖z‖ ^ 2)⁻¹ • z := by simp [inversion_def]
  rw [hι, @norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, inner_e₀, norm_e₀]
  simp only [Real.norm_eq_abs, conj_trivial]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (‖z‖ ^ 2)⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  field_simp
  ring

/-- The Kelvin chart at the point `x₀ + R ν` of the sphere of radius `R` about `x₀`: the inversion
in the unit sphere, after the translation by `e₀`, followed by the rigid motion and dilation taking
the ball of radius `1 / 2` about `e₀ / 2` to the ball of radius `R` about `x₀`. -/
private def kelvinChart (x₀ ν : E) (R : ℝ) (y : E) : E :=
  (x₀ - R • ν) + (2 * R) • sphereRot ν (inversion 0 1 (y + e₀))

/-- The inverse of the Kelvin chart. -/
private def kelvinChartInv (x₀ ν : E) (R : ℝ) (x : E) : E :=
  inversion 0 1 (sphereRot ν ((2 * R)⁻¹ • (x - (x₀ - R • ν)))) - e₀

private theorem kelvinChart_sub {x₀ ν : E} (hν : ‖ν‖ = 1) (R : ℝ) (y : E) :
    kelvinChart x₀ ν R y - x₀ =
      (2 * R) • sphereRot ν (inversion 0 1 (y + e₀) - (1 / 2 : ℝ) • e₀) := by
  rw [kelvinChart, map_sub, map_smul, sphereRot_e₀ hν, smul_sub, smul_smul]
  module

/-- **The Kelvin chart and the sphere.** The squared distance from the centre is
`R² - 4 R² y₀ / ‖y + e₀‖²`. -/
private theorem dist_kelvinChart_sq {x₀ ν : E} (hν : ‖ν‖ = 1) (R : ℝ) {y : E} (hy : y + e₀ ≠ 0) :
    dist (kelvinChart x₀ ν R y) x₀ ^ 2 = R ^ 2 - 4 * R ^ 2 * y 0 / ‖y + e₀‖ ^ 2 := by
  rw [dist_eq_norm, kelvinChart_sub hν, norm_smul, LinearIsometryEquiv.norm_map, mul_pow,
    norm_inversion_sub_half_sq hy, Real.norm_eq_abs, sq_abs, add_e₀_apply_zero]
  have : ‖y + e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  field_simp
  ring

private theorem add_e₀_ne_zero {y : E} (hy : 0 ≤ y 0) : y + e₀ ≠ 0 := fun h ↦ by
  have := congrArg (fun z : E ↦ z 0) h
  simp only [add_e₀_apply_zero, PiLp.zero_apply] at this
  linarith

/-- The Kelvin chart maps the half-space `0 < y 0` into the ball. -/
private theorem kelvinChart_mem_ball {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y + e₀ ≠ 0) : kelvinChart x₀ ν R y ∈ ball x₀ R ↔ 0 < y 0 := by
  have h := dist_kelvinChart_sq (x₀ := x₀) hν R hy
  have hn : 0 < ‖y + e₀‖ ^ 2 := by positivity
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hR.le, h]
  constructor
  · intro h'
    by_contra hy0
    have : 4 * R ^ 2 * y 0 / ‖y + e₀‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (not_lt.1 hy0)) hn.le
    linarith
  · intro hy0
    have : 0 < 4 * R ^ 2 * y 0 / ‖y + e₀‖ ^ 2 := by positivity
    linarith

/-- The Kelvin chart maps the closed half-space `0 ≤ y 0` into the closed ball. -/
private theorem kelvinChart_mem_closedBall {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {y : E} (hy : 0 ≤ y 0) : kelvinChart x₀ ν R y ∈ closedBall x₀ R := by
  have h := dist_kelvinChart_sq (x₀ := x₀) hν R (add_e₀_ne_zero hy)
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hR.le, h]
  have : 0 ≤ 4 * R ^ 2 * y 0 / ‖y + e₀‖ ^ 2 := by positivity
  linarith

/-- The Kelvin chart maps the hyperplane `y 0 = 0` into the sphere. -/
private theorem kelvinChart_mem_sphere {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y 0 = 0) : kelvinChart x₀ ν R y ∈ sphere x₀ R := by
  have h := dist_kelvinChart_sq (x₀ := x₀) hν R (add_e₀_ne_zero hy.ge)
  rw [hy, mul_zero, zero_div, sub_zero] at h
  rw [mem_sphere]
  nlinarith [dist_nonneg (x := kelvinChart x₀ ν R y) (y := x₀)]

private theorem kelvinChartInv_kelvinChart (x₀ ν : E) {R : ℝ} (hR : R ≠ 0) (y : E) :
    kelvinChartInv x₀ ν R (kelvinChart x₀ ν R y) = y := by
  rw [kelvinChartInv, kelvinChart, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hR), one_smul, sphereRot_sphereRot,
    inversion_inversion _ one_ne_zero, add_sub_cancel_right]

private theorem kelvinChart_kelvinChartInv (x₀ ν : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    kelvinChart x₀ ν R (kelvinChartInv x₀ ν R x) = x := by
  rw [kelvinChart, kelvinChartInv, sub_add_cancel, inversion_inversion _ one_ne_zero,
    sphereRot_sphereRot, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hR), one_smul,
    add_sub_cancel]

/-- The point of the inverse chart before the inversion; it vanishes only at the antipode. -/
private theorem sphereRot_smul_sub_ne_zero {x₀ ν x : E} {R : ℝ} (hR : R ≠ 0)
    (hx : x ≠ x₀ - R • ν) : sphereRot ν ((2 * R)⁻¹ • (x - (x₀ - R • ν))) ≠ 0 := by
  rw [Ne, LinearIsometryEquiv.map_eq_zero_iff, smul_eq_zero, sub_eq_zero]
  exact not_or.2 ⟨inv_ne_zero (mul_ne_zero two_ne_zero hR), hx⟩

/-- The inverse Kelvin chart maps the ball, away from the antipode, into the half-space
`0 < y 0`. -/
private theorem kelvinChartInv_apply_zero_pos {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∈ ball x₀ R) (hxp : x ≠ x₀ - R • ν) : 0 < kelvinChartInv x₀ ν R x 0 := by
  have hy : kelvinChartInv x₀ ν R x + e₀ ≠ 0 := by
    rw [kelvinChartInv, sub_add_cancel, Ne, inversion_eq_center one_ne_zero]
    exact sphereRot_smul_sub_ne_zero hR.ne' hxp
  rwa [← kelvinChart_mem_ball hν hR hy, kelvinChart_kelvinChartInv _ _ hR.ne']

private theorem kelvinChartInv_add {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : R ≠ 0) :
    kelvinChartInv x₀ ν R (x₀ + R • ν) = 0 := by
  have h : (2 * R)⁻¹ • (x₀ + R • ν - (x₀ - R • ν)) = ν := by
    rw [show x₀ + R • ν - (x₀ - R • ν) = (2 * R) • ν by module, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hR), one_smul]
  rw [kelvinChartInv, h, sphereRot_self hν, inversion_of_mem_sphere (by simp), sub_self]

private theorem contDiffAt_kelvinChart {k : WithTop ℕ∞} (x₀ ν : E) (R : ℝ) {y : E}
    (hy : y + e₀ ≠ 0) : ContDiffAt ℝ k (kelvinChart x₀ ν R) y := by
  have hι : ContDiffAt ℝ k (fun y : E ↦ inversion 0 1 (y + e₀)) y :=
    ContDiffAt.comp (g := inversion (0 : E) 1) (f := fun y : E ↦ y + e₀) y
      (contDiffAt_inversion hy) (contDiffAt_id.add contDiffAt_const)
  have hQ : ContDiffAt ℝ k (sphereRot ν) (inversion 0 1 (y + e₀)) :=
    (sphereRot ν).toContinuousLinearEquiv.contDiff.contDiffAt
  unfold kelvinChart
  exact contDiffAt_const.add ((hQ.comp y hι).const_smul (2 * R))

private theorem contDiffAt_kelvinChartInv {k : WithTop ℕ∞} {x₀ ν : E} {R : ℝ} (hR : R ≠ 0)
    {x : E} (hx : x ≠ x₀ - R • ν) : ContDiffAt ℝ k (kelvinChartInv x₀ ν R) x := by
  have hA : ContDiffAt ℝ k (fun x : E ↦ (2 * R)⁻¹ • (x - (x₀ - R • ν))) x :=
    (contDiffAt_id.sub contDiffAt_const).const_smul _
  have hQ : ContDiffAt ℝ k (sphereRot ν) ((2 * R)⁻¹ • (x - (x₀ - R • ν))) :=
    (sphereRot ν).toContinuousLinearEquiv.contDiff.contDiffAt
  unfold kelvinChartInv
  exact (ContDiffAt.comp (g := inversion (0 : E) 1) x
    (contDiffAt_inversion (sphereRot_smul_sub_ne_zero hR hx)) (hQ.comp x hA)).sub contDiffAt_const

/-! ### The Kelvin transform at a point of a sphere -/

/-- The factor `y ↦ ‖y + e₀‖ ^ r` of the Kelvin pullback is smooth wherever `y + e₀ ≠ 0`. -/
private theorem contDiffAt_norm_add_e₀_rpow {k : WithTop ℕ∞} (r : ℝ) {y : E} (hy : y + e₀ ≠ 0) :
    ContDiffAt ℝ k (fun y : E ↦ ‖y + e₀‖ ^ r) y :=
  ContDiffAt.comp (g := fun z : E ↦ ‖z‖ ^ r) y (contDiffAt_norm_rpow_of_ne _ hy)
    (contDiffAt_id.add contDiffAt_const)

/-- The Kelvin transform of `u` in the Kelvin chart: `W y = ‖y + e₀‖^(2 - N) u (Φ y)`, where `Φ` is
the Kelvin chart and `N` the dimension. -/
private def kelvinPullback (u : E → ℝ) (x₀ ν : E) (R : ℝ) (y : E) : ℝ :=
  kelvinTransform (fun w ↦ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w)) (y + e₀)

private theorem kelvinPullback_eq (u : E → ℝ) (x₀ ν : E) (R : ℝ) :
    kelvinPullback u x₀ ν R =
      fun y ↦ ‖y + e₀‖ ^ (2 - Module.finrank ℝ E : ℝ) * u (kelvinChart x₀ ν R y) :=
  funext fun y ↦ by simp only [kelvinPullback, kelvinTransform_apply, smul_eq_mul, kelvinChart]

/-- **The Laplacian of the Kelvin pullback.** Above the hyperplane,
`ΔW y = ‖y + e₀‖^(-N-2) (2R)² Δu (Φ y)`. -/
private theorem laplacian_kelvinPullback {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ}
    (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (ball x₀ R)) {y : E} (hy : 0 < y 0) :
    Δ (kelvinPullback u x₀ ν R) y = ‖y + e₀‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) *
      ((2 * R) ^ 2 * Δ u (kelvinChart x₀ ν R y)) := by
  have hz : y + e₀ ≠ 0 := add_e₀_ne_zero hy.le
  have hmem : kelvinChart x₀ ν R y ∈ ball x₀ R := (kelvinChart_mem_ball hν hR hz).2 hy
  -- The function transformed is `u` after a rigid motion and a dilation, `C²` at `(y + e₀)*`.
  have hf : ContDiffAt ℝ 2 (fun w ↦ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w))
      (inversion 0 1 (y + e₀)) := by
    have hA : ContDiffAt ℝ 2 (fun w ↦ (x₀ - R • ν) + (2 * R) • sphereRot ν w)
        (inversion 0 1 (y + e₀)) :=
      contDiffAt_const.add
        (((sphereRot ν).toContinuousLinearEquiv.contDiff.contDiffAt).const_smul _)
    exact ContDiffAt.comp (g := u) _ (hu.contDiffAt (isOpen_ball.mem_nhds hmem)) hA
  -- The Laplacian commutes with the rigid motion and multiplies by the square of the dilation.
  have hA : Δ (fun w ↦ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w)) =
      fun w ↦ (2 * R) ^ 2 * Δ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w) := by
    have hc : (fun w ↦ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w)) =
        (fun v ↦ u ((2 * R) • v + (x₀ - R • ν))) ∘ sphereRot ν := by
      funext w
      simp [add_comm]
    rw [hc, laplacian_comp_linearIsometryEquiv_right,
      laplacian_comp_smul_right (2 * R) (fun v ↦ u (v + (x₀ - R • ν))),
      laplacian_comp_add_right u]
    funext w
    simp [add_comm, smul_eq_mul]
  unfold kelvinPullback
  rw [laplacian_comp_add_right]
  simp only
  rw [laplacian_kelvinTransform hz hf, hA, smul_eq_mul, kelvinChart]

private theorem contDiffOn_kelvinPullback {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ}
    (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (ball x₀ R)) :
    ContDiffOn ℝ 2 (kelvinPullback u x₀ ν R) {y | 0 < y 0} := fun y hy ↦ by
  have hz : y + e₀ ≠ 0 := add_e₀_ne_zero (le_of_lt hy)
  have hmem : kelvinChart x₀ ν R y ∈ ball x₀ R := (kelvinChart_mem_ball hν hR hz).2 hy
  rw [kelvinPullback_eq]
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.mul ?_ ?_)
  · exact contDiffAt_norm_add_e₀_rpow _ hz
  · exact ContDiffAt.comp (g := u) y (hu.contDiffAt (isOpen_ball.mem_nhds hmem))
      (contDiffAt_kelvinChart x₀ ν R hz)

private theorem continuousOn_kelvinPullback {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ}
    (hR : 0 < R) (huc : ContinuousOn u (closedBall x₀ R)) :
    ContinuousOn (kelvinPullback u x₀ ν R) {y | 0 ≤ y 0} := by
  rw [kelvinPullback_eq]
  refine ContinuousOn.mul (fun y hy ↦ ?_) (huc.comp (fun y hy ↦ ?_) fun y hy ↦
    kelvinChart_mem_closedBall hν hR hy)
  · exact (contDiffAt_norm_add_e₀_rpow (k := 0) _ (add_e₀_ne_zero hy)).continuousAt
      |>.continuousWithinAt
  · exact (contDiffAt_kelvinChart (k := 0) x₀ ν R
      (add_e₀_ne_zero hy)).continuousAt.continuousWithinAt

private theorem kelvinPullback_eq_zero {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ y ∈ sphere x₀ R, u y = 0) {y : E} (hy : y 0 = 0) : kelvinPullback u x₀ ν R y = 0 := by
  rw [kelvinPullback_eq]
  simp only
  rw [h0 _ (kelvinChart_mem_sphere hν hR hy), mul_zero]

/-- **The Kelvin transform is an involution.** Away from the antipode, `u` is recovered from its
Kelvin pullback `W` through the inverse chart: `u x = ‖w‖^(2 - N) W (Φ⁻¹ x)`, where `w` is the point
before the inversion. -/
private theorem eq_mul_kelvinPullback_kelvinChartInv (u : E → ℝ) (x₀ ν : E) {R : ℝ} (hR : R ≠ 0)
    {x : E} (hx : x ≠ x₀ - R • ν) :
    u x = ‖sphereRot ν ((2 * R)⁻¹ • (x - (x₀ - R • ν)))‖ ^ (2 - Module.finrank ℝ E : ℝ) *
      kelvinPullback u x₀ ν R (kelvinChartInv x₀ ν R x) := by
  set w := sphereRot ν ((2 * R)⁻¹ • (x - (x₀ - R • ν)))
  have h := kelvinTransform_kelvinTransform
    (fun w ↦ u ((x₀ - R • ν) + (2 * R) • sphereRot ν w)) (sphereRot_smul_sub_ne_zero hR hx)
  rw [kelvinTransform_apply, smul_eq_mul] at h
  have hw : (x₀ - R • ν) + (2 * R) • sphereRot ν w = x := by
    rw [sphereRot_sphereRot, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hR), one_smul,
      add_sub_cancel]
  rw [hw] at h
  rw [← h, kelvinPullback, kelvinChartInv, sub_add_cancel]

/-- **The Laplacian of the Kelvin pullback is Hölder up to the hyperplane.** If `Δu` is
`α`-Hölder in the ball near each point of the closed ball, then `ΔW` is `α`-Hölder above the
hyperplane near each point of the closed half-space. -/
private theorem exists_mem_nhds_holderOnWith_laplacian_kelvinPullback {α : ℝ≥0} (hα1 : α ≤ 1)
    {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (hΔ : ∀ y ∈ closedBall x₀ R, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (Δ u) (T ∩ ball x₀ R))
    {y₁ : E} (hy₁ : 0 ≤ y₁ 0) :
    ∃ T ∈ 𝓝 y₁, ∃ K : ℝ≥0, HolderOnWith K α (Δ (kelvinPullback u x₀ ν R)) (T ∩ {z | 0 < z 0}) := by
  set Φ := kelvinChart x₀ ν R
  have hz₁ := add_e₀_ne_zero hy₁
  obtain ⟨T', hT', K', hK'⟩ := hΔ (Φ y₁) (kelvinChart_mem_closedBall hν hR hy₁)
  -- The factor `φ y = ‖y + e₀‖^(-N-2) (2R)²` of the Laplacian of the Kelvin pullback.
  set φ : E → ℝ := fun y ↦ ‖y + e₀‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) * (2 * R) ^ 2
  have hφ : ContDiffAt ℝ 1 φ y₁ := (contDiffAt_norm_add_e₀_rpow _ hz₁).mul contDiffAt_const
  obtain ⟨Lφ, t₁, ht₁, hLφ⟩ := hφ.exists_lipschitzOnWith
  obtain ⟨LΦ, t₂, ht₂, hLΦ⟩ := (contDiffAt_kelvinChart (k := 1) x₀ ν R hz₁).exists_lipschitzOnWith
  have ht₃ : {y | ‖φ y‖ < ‖φ y₁‖ + 1} ∈ 𝓝 y₁ :=
    hφ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have ht₄ : Φ ⁻¹' (T' ∩ ball (Φ y₁) 1) ∈ 𝓝 y₁ :=
    (contDiffAt_kelvinChart (k := 0) x₀ ν R hz₁).continuousAt.preimage_mem_nhds
      (inter_mem hT' (ball_mem_nhds _ one_pos))
  set T := t₁ ∩ t₂ ∩ {y | ‖φ y‖ < ‖φ y₁‖ + 1} ∩ Φ ⁻¹' (T' ∩ ball (Φ y₁) 1)
  have hT : T ∈ 𝓝 y₁ := inter_mem (inter_mem (inter_mem ht₁ ht₂) ht₃) ht₄
  -- Above the hyperplane, `Φ` maps `T` into the part of `T'` in the ball, near `Φ y₁`.
  set S := T ∩ {z : E | 0 < z 0}
  have hmaps : MapsTo Φ S (T' ∩ ball (Φ y₁) 1 ∩ ball x₀ R) := fun y hy ↦
    ⟨hy.1.2, (kelvinChart_mem_ball hν hR (add_e₀_ne_zero hy.2.le)).2 hy.2⟩
  have hK'' : HolderOnWith K' α (Δ u) (T' ∩ ball (Φ y₁) 1 ∩ ball x₀ R) :=
    hK'.mono fun x hx ↦ ⟨hx.1.1, hx.2⟩
  obtain ⟨M, hM⟩ := (hK''.isBounded_image
    (isBounded_ball.subset (inter_subset_left.trans inter_subset_right))).exists_norm_le
  have hSt₂ : S ⊆ t₂ := fun y hy ↦ hy.1.1.1.2
  have h1 : HolderOnWith (K' * LΦ ^ (α : ℝ)) α (fun y ↦ Δ u (Φ y)) S := by
    simpa only [mul_one, Function.comp_def] using
      hK''.comp (hLΦ.mono hSt₂).holderOnWith hmaps
  have hφb (y : E) (hy : y ∈ S) : ‖φ y‖ ≤ (‖φ y₁‖ + 1).toNNReal :=
    hy.1.1.2.le.trans (Real.le_coe_toNNReal _)
  have hSt₁ : S ⊆ t₁ := fun y hy ↦ hy.1.1.1.1
  have h2 := (hLφ.mono hSt₁).holderOnWith_of_norm_le hφb hα1
  have h3 := h2.smul_of_norm_le h1 hφb (Mf := M.toNNReal) fun y hy ↦
    (hM _ (mem_image_of_mem _ (hmaps hy))).trans (Real.le_coe_toNNReal _)
  refine ⟨T, hT, _, h3.congr fun y hy ↦ ?_⟩
  rw [laplacian_kelvinPullback hν hR hu hy.2]
  simp only [φ, Φ, smul_eq_mul]
  ring

/-! ### Regularity up to the sphere -/

/-- **Back through the Kelvin chart.** If the second derivative of the Kelvin pullback `W` is
`α`-Hölder above the hyperplane near the origin, then the second derivative of `u` is `α`-Hölder
in the ball near the point `x₀ + R ν` of the sphere. -/
private theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_kelvinPullback
    {α : ℝ≥0} (hα1 : α ≤ 1) {u : E → ℝ} {x₀ ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ 2 u (ball x₀ R)) {ρ : ℝ} (hρ : 0 < ρ) {K₀ : ℝ≥0}
    (hK₀ : HolderOnWith K₀ α (iteratedFDeriv ℝ 2 (kelvinPullback u x₀ ν R))
      (ball 0 ρ ∩ {y | 0 < y 0})) :
    ∃ T ∈ 𝓝 (x₀ + R • ν), ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ 2 u) (T ∩ ball x₀ R) := by
  have ht : IsOpen (ball (0 : E) ρ ∩ {y : E | 0 < y 0}) :=
    isOpen_ball.inter (EuclideanSpace.isOpen_setOf_pos_apply 0)
  have htc : Convex ℝ (ball (0 : E) ρ ∩ {y : E | 0 < y 0}) := (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin (n + 1)) : E →L[ℝ] ℝ).isLinear 0)
  -- Near `x₀ + R ν`, the inverse chart maps the ball into `t`, away from the antipode `p`.
  set p := x₀ - R • ν
  have hdist (y : E) (hy : dist y (x₀ + R • ν) ≤ R) : y ≠ p := by
    rintro rfl
    have : dist (x₀ - R • ν) (x₀ + R • ν) = 2 * R := by
      rw [dist_eq_norm, show x₀ - R • ν - (x₀ + R • ν) = -((2 * R) • ν) by module, norm_neg,
        norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hxp : x₀ + R • ν ≠ p := hdist _ (by rw [dist_self]; exact hR.le)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
    ((contDiffAt_kelvinChartInv (k := 0) hR.ne' hxp).continuousAt
      |>.preimage_mem_nhds (by
        rw [kelvinChartInv_add hν hR.ne']
        exact ball_mem_nhds _ hρ))
  set s := ball (x₀ + R • ν) (min δ R) ∩ ball x₀ R
  have hsO : closure s ⊆ {p}ᶜ := fun y hy ↦
    hdist y ((mem_closedBall.1 (closure_ball_subset_closedBall
      (closure_mono inter_subset_left hy))).trans (min_le_right _ _))
  have hc : ContDiffOn ℝ 3
      (fun y ↦ ‖sphereRot ν ((2 * R)⁻¹ • (y - p))‖ ^ (2 - Module.finrank ℝ E : ℝ)) {p}ᶜ :=
    fun y hy ↦ (ContDiffAt.comp (g := fun z : E ↦ ‖z‖ ^ (2 - Module.finrank ℝ E : ℝ)) y
      (contDiffAt_norm_rpow_of_ne _ (sphereRot_smul_sub_ne_zero hR.ne' hy))
      ((sphereRot ν).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
        ((contDiffAt_id.sub contDiffAt_const).const_smul _))).contDiffWithinAt
  have hst : MapsTo (kelvinChartInv x₀ ν R) s (ball 0 ρ ∩ {y | 0 < y 0}) := fun y hy ↦
    ⟨hδsub (ball_subset_ball (min_le_left _ _) hy.1),
      kelvinChartInv_apply_zero_pos hν hR hy.2
        (hdist y ((mem_ball.1 hy.1).le.trans (min_le_right _ _)))⟩
  obtain ⟨L, hL⟩ := exists_holderOnWith_iteratedFDeriv_two_smul_comp hα1
    (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
    (isBounded_ball.subset inter_subset_right) isOpen_compl_singleton hsO
    (fun y hy ↦ (contDiffAt_kelvinChartInv hR.ne' hy).contDiffWithinAt) hc ht htc
    (isBounded_ball.subset inter_subset_left)
    ((contDiffOn_kelvinPullback hν hR hu).mono inter_subset_right) hK₀ hst
  -- On `s`, `u` agrees with the Kelvin transform of `W` read back through the chart.
  refine ⟨ball (x₀ + R • ν) (min δ R), ball_mem_nhds _ (lt_min hδ hR), L, hL.congr fun y hy ↦ ?_⟩
  refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ 2).eq_of_nhds
  filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hy] with z hz
  exact (eq_mul_kelvinPullback_kelvinChartInv u x₀ ν hR.ne'
    (hdist z ((mem_ball.1 hz.1).le.trans (min_le_right _ _)))).symm

/-- **`C^{2,α}` regularity up to the boundary of a ball for solutions continuous up to it.** Let
`0 < α < 1` and let `u` be `C²` in the ball `B = ball x₀ R`, continuous on its closure and zero on
the sphere, and suppose that `Δu` is `α`-Hölder in `B` near each point of the closed ball. Then so
is `D²u`: every point `x` of the closed ball has a neighbourhood `T` such that `D²u` is `α`-Hölder
on `T ∩ B`, so that `D²u` extends continuously to the sphere. Nothing is assumed of the derivatives
of `u` at the sphere. -/
theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_laplacian_of_continuousOn
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball x₀ R)) (huc : ContinuousOn u (closedBall x₀ R))
    (h0 : ∀ y ∈ sphere x₀ R, u y = 0)
    (hΔ : ∀ y ∈ closedBall x₀ R, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (Δ u) (T ∩ ball x₀ R))
    {x : E} (hx : x ∈ closedBall x₀ R) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (T ∩ ball x₀ R) := by
  rcases (mem_closedBall.1 hx).lt_or_eq with hxl | hxe
  · -- Inside the ball this is the interior regularity.
    obtain ⟨T, hT, K, hK⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1
      isOpen_ball hu (fun y hy ↦ by
        obtain ⟨T, hT, K, hK⟩ := hΔ y (ball_subset_closedBall hy)
        exact ⟨T ∩ ball x₀ R, inter_mem hT (isOpen_ball.mem_nhds hy), K, hK⟩) (mem_ball.2 hxl)
    exact ⟨T, hT, K, hK.mono inter_subset_left⟩
  rcases (dist_nonneg.trans_eq hxe).lt_or_eq with hR | hR
  swap
  · -- A ball of radius zero is empty.
    exact ⟨univ, univ_mem, 0, by simp [← hR]⟩
  -- On the sphere, write `x = x₀ + R ν` and pass to the Kelvin pullback `W` in the Kelvin chart.
  set ν : E := R⁻¹ • (x - x₀)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hxe, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
  have hxν : x = x₀ + R • ν := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  -- The flat regularity at the origin, where the hyperplane meets the image of `x`.
  obtain ⟨T₀, hT₀, K₀, hK₀⟩ :=
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_laplacian_of_continuousOn hα hα1
      isOpen_univ ((contDiffOn_kelvinPullback hν hR hu).mono inter_subset_right)
      ((continuousOn_kelvinPullback hν hR huc).mono inter_subset_right)
      (fun y _ hy ↦ kelvinPullback_eq_zero hν hR h0 hy)
      (fun y _ hy ↦ exists_mem_nhds_holderOnWith_laplacian_kelvinPullback hα1.le hν hR hu hΔ hy)
      (mem_univ (0 : E)) le_rfl
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT₀
  rw [hxν]
  exact exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_kelvinPullback hα1.le hν hR
    hu hρ (hK₀.mono (inter_subset_inter_left _ hρT))

/-! ### Kellogg's theorem on a ball -/

/-- **Kellogg's theorem on a ball, for functions.** Let `0 < α < 1` and let `g` be `α`-Hölder on
the ball `B = ball x₀ R`. Then the Dirichlet problem `Δv = g` in `B`, `v = 0` on the sphere, has a
solution `v` which is `C²` in `B` and continuous on its closure, and whose second derivative is
`α`-Hölder on all of `B`. -/
theorem exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_ball {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {x₀ : E} {R : ℝ} {g : E → ℝ} {K : ℝ≥0}
    (hg : HolderOnWith K α g (ball x₀ R)) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v (ball x₀ R) ∧ ContinuousOn v (closedBall x₀ R) ∧
      (∀ y ∈ sphere x₀ R, v y = 0) ∧ (∀ y ∈ ball x₀ R, Δ v y = g y) ∧
      ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 v) (ball x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` the ball is empty and the sphere has at most the centre.
    refine ⟨0, contDiffOn_const, continuousOn_const, fun _ _ ↦ rfl, fun y hy ↦ ?_, 0, ?_⟩ <;>
      simp_all [ball_eq_empty.2 hR]
  -- A solution of `Δw = g` continuous up to the sphere, and the harmonic correction `h`.
  obtain ⟨w, hw, hwc, hΔw⟩ := exists_contDiffOn_continuousOn_closure_laplacian_eq hα hα1
    isOpen_ball isBounded_ball (hg.isBounded_image isBounded_ball) fun y hy ↦
      ⟨ball x₀ R, isOpen_ball.mem_nhds hy, K, hg⟩
  rw [closure_ball x₀ hR.ne'] at hwc
  obtain ⟨h, hh, hhc, hhw⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hwc.mono sphere_subset_closedBall)
  have hΔ (y : E) (hy : y ∈ ball x₀ R) : Δ (w - h) y = g y := by
    rw [(hw.contDiffAt (isOpen_ball.mem_nhds hy)).laplacian_sub (hh y hy).1, hΔw y hy,
      (hh y hy).2.self_of_nhds, Pi.zero_apply, sub_zero]
  have hv : ContDiffOn ℝ 2 (w - h) (ball x₀ R) := hw.sub hh.contDiffOn
  refine ⟨w - h, hv, hwc.sub hhc, fun y hy ↦ by simp [hhw hy], hΔ, ?_⟩
  -- `D²(w - h)` is Hölder up to the sphere near each point of the closed ball, hence on the ball.
  refine (isCompact_closedBall x₀ R).exists_holderOnWith_of_forall_mem_nhds_inter
    ball_subset_closedBall fun x hx ↦
      exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_ball_of_laplacian_of_continuousOn hα hα1
        hv (hwc.sub hhc) (fun y hy ↦ by simp [hhw hy]) (fun y _ ↦ ⟨univ, univ_mem, K, ?_⟩) hx
  rw [univ_inter]
  exact hg.congr fun z hz ↦ (hΔ z hz).symm

end PDE

namespace CkHolderSpaceOn

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Kellogg's theorem on a ball.** Let `0 < α < 1` and let `Ω` be a ball. Then the Laplacian maps
the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto `C^{0,α}(Ω)`: the Dirichlet problem `Δu = f` in
`Ω`, `u = 0` on `∂Ω`, has a solution `u ∈ C^{2,α}(Ω)` for every `f ∈ C^{0,α}(Ω)`. -/
theorem surjective_laplacianL_comp_subtypeL_of_eq_ball {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : TopologicalSpace.Opens E} {x₀ : E} {R : ℝ} (hΩ : (Ω : Set E) = ball x₀ R) :
    Function.Surjective
      (laplacianL α Ω ℝ ∘L (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL) := by
  intro f
  obtain ⟨g, hgf, hgH, -⟩ := f.exists_holderOnWith_closure_and_norm_le hα
  obtain ⟨v, hv, hvc, hv0, hΔv, L, hL⟩ :=
    PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_ball hα hα1
      (hgH.mono (by rw [hΩ]; exact subset_closure))
  rw [← hΩ] at hv hΔv hL
  -- Bounds for `v` and its first two derivatives on `Ω`.
  obtain ⟨M, hM⟩ := hv.exists_norm_iteratedFDeriv_le_of_holderOnWith Ω.isOpen
    (hΩ ▸ convex_ball _ _) (hΩ ▸ isBounded_ball) hL
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x : Ω, ‖_root_.iteratedFDeriv ℝ i v x‖ ≤ C :=
    ⟨M, fun x ↦ hM i hi x x.property⟩
  set u := ofContDiffOn v hv hbdd ⟨L, HolderWith.restrict_iff.2 hL⟩
  have hu (y : E) (hy : y ∈ (Ω : Set E)) : u.extend y = v y := by
    rw [u.extend_apply_of_mem hy]
    exact ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  -- `u` vanishes on `∂Ω`, since `v` is continuous up to the sphere and zero there.
  have huX : u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ := by
    refine (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx ↦ ?_
    rw [hΩ, frontier_ball x₀ (ne_of_gt ?_)] at hx
    · have hxc := hvc x (sphere_subset_closedBall hx)
      rw [ContinuousWithinAt, hv0 x hx] at hxc
      refine (hxc.mono_left (nhdsWithin_mono x (hΩ ▸ ball_subset_closedBall))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm
    · by_contra hR
      simp [ball_eq_empty.2 (not_lt.1 hR)] at hx
  refine ⟨⟨u, huX⟩, HolderSpace.ext fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [laplacianL_apply u x (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) hu),
    hΔv x x.property, hgf]

section MethodOfContinuity

variable {α : ℝ≥0} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E')
  (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hα₁ : α < 1)

include hΩ hb in
/-- **The Dirichlet problem on a ball is well posed in `C^{2,α}`.** Let `0 < α < 1`, let
`Ω ⊆ ℝ^{n+1}` be a ball, and let `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` have coefficients in
`C^{0,α}(Ω)` with `a` uniformly elliptic and `c ≤ 0`. Then `L` is an isomorphism of Banach spaces
from the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto `C^{0,α}(Ω)`. -/
theorem isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball (hα₀ : 0 < α) {x₀ : E}
    {R : ℝ} (hball : (Ω : Set E) = ball x₀ R)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) :
    (nonDivergenceOperatorL hΩ hb hα₁.le a b c ∘L
      (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL).IsInvertible :=
  isInvertible_nonDivergenceOperatorL_comp_subtypeL hΩ hb hα₁ hα₀
    (hball ▸ hasC2HolderBoundary_ball x₀ R hα₁.le) hlam ha hc
    (surjective_laplacianL_comp_subtypeL_of_eq_ball hα₀ hα₁ hball)

include hΩ hb in
/-- **The Dirichlet problem on a ball with boundary values in `C^{2,α}`** (Gilbarg–Trudinger,
Theorem 6.14, for balls). Under the hypotheses of
`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball`, for every
`f ∈ C^{0,α}(Ω)` and every `φ ∈ C^{2,α}(Ω)` there is exactly one `u ∈ C^{2,α}(Ω)` with
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u = f` in `Ω` and `u = φ` on `∂Ω`, in the sense that `u - φ`
vanishes on `∂Ω`. -/
theorem existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq_of_eq_ball
    (hα₀ : 0 < α) {x₀ : E} {R : ℝ} (hball : (Ω : Set E) = ball x₀ R)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) (f : HolderSpace α Ω ℝ) (φ : CkHolderSpaceOn 2 α Ω ℝ) :
    ∃! u : CkHolderSpaceOn 2 α Ω ℝ, u - φ ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      nonDivergenceOperatorL hΩ hb hα₁.le a b c u = f :=
  existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq hΩ hb hα₁ hα₀
    (hball ▸ hasC2HolderBoundary_ball x₀ R hα₁.le) hlam ha hc
    (surjective_laplacianL_comp_subtypeL_of_eq_ball hα₀ hα₁ hball) f φ

end MethodOfContinuity

end CkHolderSpaceOn

end TauCeti
