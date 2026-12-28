/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Ball.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Complex.Ball.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Velocity

/-!
# Geodesics of the complex unit ball

Let `B` be the open unit ball of `EuclideanSpace ℂ q` with the complex hyperbolic metric. This file
determines its geodesics. Those through the origin are the radial lines, so the exponential map at
the origin is `w ↦ (tanh ‖w‖ / ‖w‖) • w`, for the Euclidean norm `‖w‖`. Since the sectional
curvature is negative, the Cartan–Hadamard theorem says that every geodesic is minimizing and that
the exponential map is a bijection at every point, so any two points are joined by a unique
geodesic.

## Main results

* `TauCeti.ComplexUnitBall.isGeodesicCurve_radialLine`: the radial lines
  `s ↦ tanh (s / √2) • v` are geodesics.
* `TauCeti.ComplexUnitBall.coe_riemannianExp_zero`: the exponential map at the origin.
* `TauCeti.ComplexUnitBall.exists_eq_radialLine`: every unit speed geodesic through the origin is a
  radial line.
* `TauCeti.ComplexUnitBall.bijective_riemannianExp`: the exponential map at every point is a
  bijection.
* `TauCeti.ComplexUnitBall.existsUnique_isGeodesicCurve`: two points are joined by a unique
  geodesic.
* `TauCeti.ComplexUnitBall.dist_riemannianExp`,
  `TauCeti.ComplexUnitBall.dist_eq_of_isGeodesicCurve`: every geodesic is minimizing.
* `TauCeti.ComplexUnitBall.exists_eq_smul_radialLine`: every unit speed geodesic is the translate
  of a radial line by an element of `U(1, q)`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {q : Type*} [Fintype q]

local notation "𝔼" => EuclideanSpace ℂ q
local notation "𝔹" => ComplexUnitBall (EuclideanSpace ℂ q)

/-! ### Geodesics through the origin -/

/-- **The radial lines are geodesics** of the complex hyperbolic metric. -/
theorem isGeodesicCurve_radialLine (v : Metric.sphere (0 : 𝔼) 1) :
    IsGeodesicCurve 𝓘(ℝ, 𝔼) (radialLine v) :=
  (isometry_radialLine v).isGeodesicCurve

/-- The complex hyperbolic metric is geodesically complete. -/
theorem isGeodesicallyCompleteAt (x : 𝔹) : IsGeodesicallyCompleteAt 𝓘(ℝ, 𝔼) 𝔹 x :=
  isGeodesicallyCompleteAt_of_completeSpace x

/-- The radial line of `v` is the geodesic from the origin with initial velocity `(1 / √2) • v`. -/
private theorem isGeodesicCurveOnFrom_radialLine (v : Metric.sphere (0 : 𝔼) 1) :
    IsGeodesicCurveOnFrom 𝓘(ℝ, 𝔼) (radialLine v) univ (0 : 𝔹) ((√2)⁻¹ • (v : 𝔼) : 𝔼) where
  isGeodesicCurveOn := isGeodesicCurveOn_univ.2 (isGeodesicCurve_radialLine v)
  zero_mem := mem_univ 0
  initial_eq := by
    have h : tangentSpaceCastModel 𝓘(ℝ, 𝔼) (radialLine v 0)
        (curveVelocity 𝓘(ℝ, 𝔼) (radialLine v) 0) = (√2)⁻¹ • (v : 𝔼) := by
      rw [curveVelocity_radialLine]
      simp
    rw [curveVelocityWithin_univ]
    -- all tangent spaces of the ball are the model space by definition
    exact TotalSpace.ext (radialLine_zero v) (heq_of_eq h)

/-- The exponential map at the origin along the direction of a unit vector `v`. -/
theorem riemannianExp_zero_smul (v : Metric.sphere (0 : 𝔼) 1) (t : ℝ) :
    riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 (t • (v : 𝔼) : 𝔼) = radialLine v (√2 * t) := by
  have h := riemannianExp_smul (I := 𝓘(ℝ, 𝔼)) (0 : 𝔹) ((√2)⁻¹ • (v : 𝔼) : 𝔼) (√2 * t)
  rw [(isGeodesicCurveOnFrom_radialLine v).eq_maximalGeodesic_of_univ] at h
  have ht : t • (v : 𝔼) = (√2 * t) • (√2)⁻¹ • (v : 𝔼) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [ht]
  -- the tangent space at the origin is `𝔼` by definition
  exact h

/-- **The exponential map of the complex hyperbolic metric at the origin** is
`w ↦ (tanh ‖w‖ / ‖w‖) • w`, where `‖w‖` is the Euclidean norm of `w`, which is the norm of the
metric divided by `√2`. -/
theorem coe_riemannianExp_zero (w : 𝔼) :
    (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 w : 𝔼) = (Real.tanh ‖w‖ / ‖w‖) • w := by
  rcases eq_or_ne w 0 with rfl | hw
  · -- the zero of `𝔼` is the zero tangent vector at the origin by definition
    exact (congrArg coe (riemannianExp_zero (I := 𝓘(ℝ, 𝔼)) (0 : 𝔹))).trans (by simp)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw]
  have h := riemannianExp_zero_smul ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 hv⟩ ‖w‖
  rw [smul_inv_smul₀ hn] at h
  rw [h, coe_radialLine, mul_div_cancel_left₀ _ (by positivity), smul_smul, div_eq_mul_inv]

/-- **Every unit speed geodesic through the origin is a radial line** `s ↦ tanh (s / √2) • v`. This
is the converse of `TauCeti.ComplexUnitBall.isGeodesicCurve_radialLine`. -/
theorem exists_eq_radialLine {γ : ℝ → 𝔹} (hγ : IsGeodesicCurve 𝓘(ℝ, 𝔼) γ) (h0 : γ 0 = 0)
    (h1 : ‖curveVelocity 𝓘(ℝ, 𝔼) γ 0‖ = 1) :
    ∃ v : Metric.sphere (0 : 𝔼) 1, ∀ s, γ s = radialLine v s := by
  have key (x : 𝔹) (hx : x = 0) (u : TangentSpace 𝓘(ℝ, 𝔼) x) (hu : ‖u‖ = 1) :
      ∃ v : Metric.sphere (0 : 𝔼) 1, ∀ s : ℝ,
        riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x (s • u) = radialLine v s := by
    subst hx
    rw [norm_tangentSpace_zero] at hu
    set w : 𝔼 := tangentSpaceCastModel 𝓘(ℝ, 𝔼) (0 : 𝔹) u
    have hv : ‖√2 • w‖ = 1 := by
      rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    refine ⟨⟨√2 • w, mem_sphere_zero_iff_norm.2 hv⟩, fun s ↦ ?_⟩
    have h := riemannianExp_zero_smul ⟨√2 • w, mem_sphere_zero_iff_norm.2 hv⟩ (s / √2)
    rw [mul_div_cancel₀ _ (by positivity), smul_smul, div_mul_cancel₀ _ (by positivity)] at h
    -- the tangent space at the origin is `𝔼` by definition
    exact h
  obtain ⟨v, h⟩ := key (γ 0) h0 _ h1
  exact ⟨v, fun s ↦ by rw [← h, hγ.eq_riemannianExp_sub_smul 0 s, sub_zero]⟩

/-! ### Geodesics through an arbitrary point -/

/-- **The exponential map of the complex hyperbolic metric at every point is a bijection** from the
tangent space to the ball. -/
theorem bijective_riemannianExp (x : 𝔹) : Function.Bijective (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x) :=
  cartanHadamard_bijective
    (fun x _ _ h ↦ (sectionalCurvature_le_neg_half x h).trans (by norm_num)) x

/-- **Radial geodesics are minimizing**: the point `exp_x w` has distance `‖w‖` from `x`. -/
@[simp]
theorem dist_riemannianExp (x : 𝔹) (w : TangentSpace 𝓘(ℝ, 𝔼) x) :
    dist x (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x w) = ‖w‖ := by
  have hJ := (isGeodesicallyCompleteAt x).geodesicInterval_eq_univ w
  have hγ := (isGeodesicCurveOnFrom_riemannianExp_smul x w).isGeodesicCurveOn
  have h := cartanHadamard_pathELength_eq_edist_of_le
    (fun x _ _ h ↦ (sectionalCurvature_le_neg_half x h).trans (by norm_num)) hγ
    (hJ ▸ subset_univ _) zero_le_one
  rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval (hJ ▸ mem_univ _) (hJ ▸ mem_univ _),
    zero_smul, one_smul, riemannianExp_zero] at h
  rw [dist_edist, ← h]
  simp

/-- **Every geodesic of the ball is minimizing**: the distance of two of its points is the speed
times the difference of the parameters. -/
theorem dist_eq_of_isGeodesicCurve {γ : ℝ → 𝔹} (hγ : IsGeodesicCurve 𝓘(ℝ, 𝔼) γ) (s t : ℝ) :
    dist (γ s) (γ t) = |s - t| * ‖curveVelocity 𝓘(ℝ, 𝔼) γ 0‖ := by
  rw [hγ.eq_riemannianExp_sub_smul s t, dist_riemannianExp, norm_smul, Real.norm_eq_abs,
    abs_sub_comm, hγ.norm_curveVelocity_eq s 0]

/-- **Any two points of the ball are joined by a unique geodesic**, parametrized to pass through
them at the parameters `0` and `1`. -/
theorem existsUnique_isGeodesicCurve (x y : 𝔹) :
    ∃! γ : ℝ → 𝔹, IsGeodesicCurve 𝓘(ℝ, 𝔼) γ ∧ γ 0 = x ∧ γ 1 = y :=
  (isGeodesicallyCompleteAt x).existsUnique_isGeodesicCurve
    ((bijective_riemannianExp x).existsUnique y)

/-- **Every unit speed geodesic of the ball** is the translate of a radial line
`s ↦ tanh (s / √2) • v` by an element of `U(1, q)`. -/
theorem exists_eq_smul_radialLine [DecidableEq q] {γ : ℝ → 𝔹}
    (hγ : IsGeodesicCurve 𝓘(ℝ, 𝔼) γ) (h1 : ‖curveVelocity 𝓘(ℝ, 𝔼) γ 0‖ = 1) :
    ∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, ∃ v : Metric.sphere (0 : 𝔼) 1,
      ∀ s, γ s = g • radialLine v s := by
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq (Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ) (0 : 𝔹) (γ 0)
  -- Move `γ` to a geodesic through the origin by `g⁻¹`.
  obtain ⟨v, hv⟩ := exists_eq_radialLine (γ := unitaryToIsom g⁻¹ ∘ γ)
    ((unitaryToIsom g⁻¹).isGeodesicCurve_comp_iff.2 hγ)
    (by rw [Function.comp_apply, unitaryToIsom_apply, ← hg, inv_smul_smul])
    (by rw [(unitaryToIsom g⁻¹).isLocalRiemannianIsometry.norm_curveVelocity_comp
      (hγ.contMDiff.mdifferentiable two_ne_zero 0), h1])
  exact ⟨g, v, fun s ↦ by rw [← hv, Function.comp_apply, unitaryToIsom_apply, smul_inv_smul]⟩

end TauCeti.ComplexUnitBall
