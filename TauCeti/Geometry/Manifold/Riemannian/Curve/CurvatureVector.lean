/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# Curvature vectors of regular curves

The curvature vector is the component of the covariant acceleration orthogonal to the
velocity, divided by the squared speed. The projection formula applies before making
an arclength reparametrization.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.2.
* J. Morgan and G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincare Conjecture*,
  [arXiv:1512.00699](https://arxiv.org/abs/1512.00699).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {u : ℝ}

variable (I γ u) in
/-- The normal acceleration divided by squared speed. At zero velocity the curvature
vector is zero by convention. -/
def curveCurvatureVector : TangentSpace I (γ u) :=
  let v := curveVelocity I γ u
  let a := acceleration (leviCivitaConnection I M) γ u
  (‖v‖ ^ 2)⁻¹ • (ℝ ∙ v)ᗮ.starProjection a

/-- The curvature vector is the normal projection of acceleration divided by squared speed. -/
theorem curveCurvatureVector_def :
    curveCurvatureVector I γ u =
      (‖curveVelocity I γ u‖ ^ 2)⁻¹ •
        (acceleration (leviCivitaConnection I M) γ u -
          (inner ℝ (acceleration (leviCivitaConnection I M) γ u) (curveVelocity I γ u) /
            ‖curveVelocity I γ u‖ ^ 2) • curveVelocity I γ u) := by
  simp only [curveCurvatureVector, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_comm (curveVelocity I γ u)]

/-- The curvature vector vanishes at a parameter with zero curve velocity. -/
@[simp]
theorem curveCurvatureVector_eq_zero_of_curveVelocity_eq_zero (h : curveVelocity I γ u = 0) :
    curveCurvatureVector I γ u = 0 := by
  simp [curveCurvatureVector_def, h]

/-- The curvature vector has no component tangent to the curve. -/
@[simp]
theorem inner_curveCurvatureVector_curveVelocity :
    inner ℝ (curveCurvatureVector I γ u) (curveVelocity I γ u) = 0 := by
  rw [curveCurvatureVector, real_inner_smul_left]
  exact mul_eq_zero_of_right _ (Submodule.inner_left_of_mem_orthogonal
    (Submodule.mem_span_singleton_self _) (Submodule.starProjection_apply_mem _ _))

/-- At a regular parameter, acceleration is the sum of the squared speed times the
curvature vector and the tangential projection of acceleration. -/
theorem acceleration_eq_norm_curveVelocity_sq_smul_curveCurvatureVector_add
    (hvel : curveVelocity I γ u ≠ 0) :
    acceleration (leviCivitaConnection I M) γ u =
      ‖curveVelocity I γ u‖ ^ 2 • curveCurvatureVector I γ u +
        (inner ℝ (acceleration (leviCivitaConnection I M) γ u) (curveVelocity I γ u) /
          ‖curveVelocity I γ u‖ ^ 2) • curveVelocity I γ u := by
  have hq : ‖curveVelocity I γ u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hvel)
  rw [curveCurvatureVector_def, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_add_cancel]

/-- At a regular parameter, the acceleration pairs with the curvature vector as its
squared norm times the squared speed. -/
theorem inner_acceleration_curveCurvatureVector (hvel : curveVelocity I γ u ≠ 0) :
    inner ℝ (acceleration (leviCivitaConnection I M) γ u) (curveCurvatureVector I γ u) =
      ‖curveVelocity I γ u‖ ^ 2 * ‖curveCurvatureVector I γ u‖ ^ 2 := by
  let v := curveVelocity I γ u
  let a := acceleration (leviCivitaConnection I M) γ u
  let q := ‖v‖ ^ 2
  let K := curveCurvatureVector I γ u
  have horth : inner ℝ v K = 0 :=
    (real_inner_comm _ _).trans inner_curveCurvatureVector_curveVelocity
  calc
    inner ℝ a K = inner ℝ (q • K + (inner ℝ a v / q) • v) K :=
      congrArg (fun y ↦ inner ℝ y K)
        (acceleration_eq_norm_curveVelocity_sq_smul_curveCurvatureVector_add hvel)
    _ = q * ‖K‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth,
        mul_zero, add_zero, real_inner_self_eq_norm_sq]

/-- At a regular parameter, the curvature vector is the covariant derivative of the unit
tangent with respect to arclength. -/
theorem curveCurvatureVector_eq_inv_norm_curveVelocity_smul_alongCurve
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ u) (hvel : curveVelocity I γ u ≠ 0) :
    curveCurvatureVector I γ u = ‖curveVelocity I γ u‖⁻¹ •
      alongCurve (leviCivitaConnection I M) γ
        (fun r ↦ ‖curveVelocity I γ r‖⁻¹ • curveVelocity I γ r) u := by
  let v := curveVelocity I γ
  let D := leviCivitaConnection I M
  let a := acceleration D γ u
  let w := ‖v u‖
  have hw : w ≠ 0 := norm_ne_zero_iff.2 hvel
  have hspeed : HasDerivAt (fun r ↦ ‖v r‖) (inner ℝ a (v u) / w) u := by
    have h := hγ.hasDerivAt_norm_sq_curveVelocity.sqrt (pow_ne_zero 2 hw)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    exact h.congr_deriv (by dsimp only [a, D, v, w]; field_simp)
  have hinv := hspeed.inv hw
  -- Fold the speed in the denominator into the local abbreviation `w`.
  have hinv' : HasDerivAt (fun r ↦ ‖v r‖⁻¹) (-(inner ℝ a (v u) / w) / w ^ 2) u := hinv
  obtain ⟨U, hU, hγU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hγ
  have hcoord := differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
    (hγU.mono interior_subset) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  rw [alongCurve_smul D γ v (fun r ↦ ‖v r‖⁻¹) hinv'.differentiableAt hcoord,
    hinv'.deriv, ← acceleration_def, curveCurvatureVector_def]
  -- Refold the rewritten goal using the local definitions of `v`, `D`, `a`, and `w`.
  -- This lets `module` compare the coefficients of acceleration and velocity separately.
  change (w ^ 2)⁻¹ • (a - (inner ℝ a (v u) / w ^ 2) • v u) =
    w⁻¹ • ((-(inner ℝ a (v u) / w) / w ^ 2) • v u + w⁻¹ • a)
  module

/-- The covariant derivative of the curvature vector has tangential pairing given by
minus its squared norm times the squared speed, at a regular parameter. -/
theorem inner_alongCurve_curveCurvatureVector_curveVelocity
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ u)
    (hvel : curveVelocity I γ u ≠ 0)
    (hK : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (curveCurvatureVector I γ) (γ u)) u) :
    inner ℝ (alongCurve (leviCivitaConnection I M) γ (curveCurvatureVector I γ) u)
        (curveVelocity I γ u) =
      -(‖curveVelocity I γ u‖ ^ 2 * ‖curveCurvatureVector I γ u‖ ^ 2) := by
  have h := inner_alongCurve_curveVelocity_eq_neg_geodesicCurvature_mul hγ hK
    (Eventually.of_forall fun _ ↦ inner_curveCurvatureVector_curveVelocity)
  rw [geodesicCurvature_mul_norm_curveVelocity_sq _ hvel,
    inner_acceleration_curveCurvatureVector hvel] at h
  exact h

end TauCeti.Manifold
