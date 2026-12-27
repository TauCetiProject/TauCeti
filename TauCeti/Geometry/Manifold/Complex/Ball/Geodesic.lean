/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Ball.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Basic

/-!
# Geodesics and holomorphic isometries of the complex unit ball

Let `B` be the open unit ball of `EuclideanSpace ℂ q` with the complex hyperbolic metric. This file
determines its geodesics. Those through the origin are the radial lines, so the exponential map at
the origin is `w ↦ (tanh ‖w‖ / ‖w‖) • w`, for the Euclidean norm `‖w‖`. By transitivity of `U(1, q)`
the exponential map is a bijection at every point and every geodesic is minimizing; any two points
are joined by a unique geodesic.

It also shows that the holomorphic isometries of `B` are the maps of the elements of `U(1, q)`: a
holomorphic isometry is a biholomorphism, and the biholomorphisms of the ball are known
(`TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`).

## Main results

* `TauCeti.ComplexUnitBall.isGeodesicCurve_radialLine`: the radial lines
  `s ↦ tanh (s / √2) • v` are geodesics.
* `TauCeti.ComplexUnitBall.coe_riemannianExp_zero`: the exponential map at the origin.
* `TauCeti.ComplexUnitBall.bijective_riemannianExp`: the exponential map at every point is a
  bijection.
* `TauCeti.ComplexUnitBall.existsUnique_isGeodesicCurve`: two points are joined by a unique
  geodesic.
* `TauCeti.ComplexUnitBall.dist_riemannianExp`,
  `TauCeti.ComplexUnitBall.dist_eq_of_isGeodesicCurve`: every geodesic is minimizing.
* `TauCeti.ComplexUnitBall.exists_eq_smul_radialLine`: the unit speed geodesics are the translates
  of radial lines by elements of `U(1, q)`.
* `TauCeti.ComplexUnitBall.exists_unitaryToIsom_eq_iff`: **the holomorphic isometries of the ball
  are the maps of the elements of `U(1, q)`**, and by
  `TauCeti.ComplexUnitBall.unitaryToIsom_eq_unitaryToIsom_iff` the element is determined up to a
  unit scalar. So `PU(1, q)` is the group of holomorphic isometries.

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
  · exact (congrArg coe (riemannianExp_zero (I := 𝓘(ℝ, 𝔼)) (0 : 𝔹))).trans (by simp)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw]
  have h := riemannianExp_zero_smul ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 hv⟩ ‖w‖
  rw [smul_inv_smul₀ hn] at h
  rw [h, coe_radialLine, mul_div_cancel_left₀ _ (by positivity), smul_smul, div_eq_mul_inv]

/-- The norm of a tangent vector at the origin is `√2` times its Euclidean norm. -/
theorem norm_tangentSpace_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (w : TangentSpace 𝓘(ℝ, E) (0 : ComplexUnitBall E)) :
    ‖w‖ = √2 * ‖tangentSpaceCastModel 𝓘(ℝ, E) (0 : ComplexUnitBall E) w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_def, mul_pow,
    Real.sq_sqrt zero_le_two]
  simp

private theorem bijective_riemannianExp_zero :
    Function.Bijective (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0) := by
  have hnorm (w : 𝔼) : ‖(riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 w : 𝔼)‖ = Real.tanh ‖w‖ := by
    rw [coe_riemannianExp_zero, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg
      (Real.tanh_nonneg_iff.2 (norm_nonneg w))]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)
  constructor
  · intro w w' h
    -- the tangent space at the origin is `𝔼` by definition
    change 𝔼 at w w'
    have hn : ‖w‖ = ‖w'‖ := Real.tanh_injective (by rw [← hnorm, ← hnorm, h])
    have he := congrArg coe h
    rw [coe_riemannianExp_zero, coe_riemannianExp_zero, hn] at he
    rcases eq_or_ne w' 0 with hw' | hw'
    · rw [hw', norm_zero, norm_eq_zero] at hn
      rw [hn, hw']
    · have hpos : 0 < ‖w'‖ := norm_pos_iff.2 hw'
      exact smul_right_injective 𝔼 (div_pos (by simpa using Real.tanh_strictMono hpos) hpos).ne' he
  · intro x
    rcases subsingleton_or_nontrivial 𝔼 with hE | hE
    · exact ⟨0, ext (Subsingleton.elim _ _)⟩
    · obtain ⟨v, hv⟩ := exists_radialLine_eq x
      exact ⟨_, (riemannianExp_zero_smul v _).trans hv⟩

/-! ### Geodesics through an arbitrary point -/

/-- The exponential map at `g • 0` is that at the origin, moved by `g`. -/
private theorem riemannianExp_smul_zero [DecidableEq q]
    (g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ) (w : TangentSpace 𝓘(ℝ, 𝔼) (0 : 𝔹)) :
    riemannianExp 𝓘(ℝ, 𝔼) 𝔹 (unitaryToIsom g 0)
      (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (unitaryToIsom g) 0 w) = g • riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 w := by
  rw [RiemannianIsometry.riemannianExp_mfderiv, unitaryToIsom_apply]

private theorem exists_unitaryToIsom_zero_eq [DecidableEq q] (x : 𝔹) :
    ∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, unitaryToIsom g 0 = x := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ) (0 : 𝔹) x
  exact ⟨g, by rw [unitaryToIsom_apply, hg]⟩

/-- **The exponential map of the complex hyperbolic metric at every point is a bijection** from the
tangent space to the ball. -/
theorem bijective_riemannianExp (x : 𝔹) : Function.Bijective (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x) := by
  classical
  obtain ⟨g, rfl⟩ := exists_unitaryToIsom_zero_eq x
  have hd : Function.Bijective (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (unitaryToIsom g) (0 : 𝔹)) :=
    ⟨(unitaryToIsom g).mfderiv_injective 0, (unitaryToIsom g).mfderiv_surjective 0⟩
  rw [← hd.of_comp_iff]
  have h : riemannianExp 𝓘(ℝ, 𝔼) 𝔹 (unitaryToIsom g 0) ∘
      mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (unitaryToIsom g) (0 : 𝔹) =
        (g • ·) ∘ riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 :=
    funext (riemannianExp_smul_zero g)
  rw [h]
  exact (MulAction.bijective g).comp bijective_riemannianExp_zero

/-- **Radial geodesics are minimizing**: the point `exp_x w` has distance `‖w‖` from `x`. -/
@[simp]
theorem dist_riemannianExp (x : 𝔹) (w : TangentSpace 𝓘(ℝ, 𝔼) x) :
    dist x (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x w) = ‖w‖ := by
  classical
  obtain ⟨g, rfl⟩ := exists_unitaryToIsom_zero_eq x
  obtain ⟨w, rfl⟩ := (unitaryToIsom g).mfderiv_surjective 0 w
  rw [(unitaryToIsom g).norm_mfderiv, riemannianExp_smul_zero, unitaryToIsom_apply, dist_smul,
    ComplexUnitBall.dist_zero_left, norm_tangentSpace_zero]
  have hw : (riemannianExp 𝓘(ℝ, 𝔼) 𝔹 0 w : 𝔼) = _ :=
    coe_riemannianExp_zero (tangentSpaceCastModel 𝓘(ℝ, 𝔼) (0 : 𝔹) w)
  rw [hw]
  set u : 𝔼 := tangentSpaceCastModel 𝓘(ℝ, 𝔼) (0 : 𝔹) w
  rcases eq_or_ne u 0 with hu | hu
  · simp [hu]
  · rw [norm_smul, norm_div, norm_norm,
      Real.norm_of_nonneg (Real.tanh_nonneg_iff.2 (norm_nonneg u)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu), Real.artanh_tanh]

/-- **Every geodesic of the ball is minimizing**: the distance of two of its points is the speed
times the difference of the parameters. -/
theorem dist_eq_of_isGeodesicCurve {γ : ℝ → 𝔹} (hγ : IsGeodesicCurve 𝓘(ℝ, 𝔼) γ) (s t : ℝ) :
    dist (γ s) (γ t) = |s - t| * ‖curveVelocity 𝓘(ℝ, 𝔼) γ 0‖ := by
  rw [hγ.eq_riemannianExp_sub_smul s t, dist_riemannianExp, norm_smul, Real.norm_eq_abs,
    abs_sub_comm, hγ.norm_curveVelocity_eq s 0]

/-- **Any two points of the ball are joined by a unique geodesic**, parametrized to pass through
them at the parameters `0` and `1`. -/
theorem existsUnique_isGeodesicCurve (x y : 𝔹) :
    ∃! γ : ℝ → 𝔹, IsGeodesicCurve 𝓘(ℝ, 𝔼) γ ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨w, hw⟩ := (bijective_riemannianExp x).2 y
  refine ⟨fun t ↦ riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x (t • w), ⟨?_, by simp, by simpa using hw⟩, ?_⟩
  · have h := (isGeodesicCurveOnFrom_riemannianExp_smul x w).isGeodesicCurveOn
    rwa [(isGeodesicallyCompleteAt x).geodesicInterval_eq_univ, isGeodesicCurveOn_univ] at h
  · rintro γ ⟨hγ, rfl, h1⟩
    have h := hγ.eq_riemannianExp_sub_smul 0
    simp only [sub_zero] at h
    have hv : curveVelocity 𝓘(ℝ, 𝔼) γ 0 = w := (bijective_riemannianExp (γ 0)).1 <| by
      rw [hw, ← h1, h 1, one_smul]
    funext t
    rw [h t, hv]

/-- **The unit speed geodesics of the ball** are the translates of the radial lines
`s ↦ tanh (s / √2) • v` by elements of `U(1, q)`. -/
theorem exists_eq_smul_radialLine [DecidableEq q] {γ : ℝ → 𝔹}
    (hγ : IsGeodesicCurve 𝓘(ℝ, 𝔼) γ) (h1 : ‖curveVelocity 𝓘(ℝ, 𝔼) γ 0‖ = 1) :
    ∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, ∃ v : Metric.sphere (0 : 𝔼) 1,
      ∀ s, γ s = g • radialLine v s := by
  have key (x : 𝔹) (u : TangentSpace 𝓘(ℝ, 𝔼) x) (hu : ‖u‖ = 1) :
      ∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, ∃ v : Metric.sphere (0 : 𝔼) 1,
        ∀ s : ℝ, riemannianExp 𝓘(ℝ, 𝔼) 𝔹 x (s • u) = g • radialLine v s := by
    obtain ⟨g, rfl⟩ := exists_unitaryToIsom_zero_eq x
    obtain ⟨w, rfl⟩ := (unitaryToIsom g).mfderiv_surjective 0 u
    rw [(unitaryToIsom g).norm_mfderiv, norm_tangentSpace_zero] at hu
    set w' : 𝔼 := tangentSpaceCastModel 𝓘(ℝ, 𝔼) (0 : 𝔹) w
    have hv : ‖√2 • w'‖ = 1 := by
      rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    refine ⟨g, ⟨√2 • w', mem_sphere_zero_iff_norm.2 hv⟩, fun s ↦ ?_⟩
    rw [← map_smul, riemannianExp_smul_zero]
    congr 1
    have h := riemannianExp_zero_smul ⟨√2 • w', mem_sphere_zero_iff_norm.2 hv⟩ (s / √2)
    rw [mul_div_cancel₀ _ (by positivity), smul_smul, div_mul_cancel₀ _ (by positivity)] at h
    -- the tangent space at the origin is `𝔼` by definition
    exact h
  obtain ⟨g, v, h⟩ := key (γ 0) _ h1
  exact ⟨g, v, fun s ↦ by rw [← h, hγ.eq_riemannianExp_sub_smul 0 s, sub_zero]⟩

/-! ### Holomorphic isometries -/

section Holomorphic

variable [DecidableEq q]

/-- Two elements of `U(1, q)` give the same isometry of the ball iff they differ by a unit scalar,
that is, iff they have the same class in `PU(1, q)`. -/
theorem unitaryToIsom_eq_unitaryToIsom_iff {g h : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ} :
    unitaryToIsom g = unitaryToIsom h ↔
      (g : Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = h := by
  rw [← Matrix.indefiniteUnitaryGroup.eqOn_ballMap_ball_iff]
  refine ⟨fun H w hw ↦ ?_, fun H ↦ RiemannianIsometry.ext fun x ↦ ext ?_⟩
  · have h := congrArg coe (DFunLike.congr_fun H (mk w (mem_ball_zero_iff.1 hw)))
    simpa using h
  · simpa using H (mem_ball_zero_iff.2 x.norm_coe_lt_one)

/-- A map of the ball to itself, read in `𝔼`; its value off the ball is not used. -/
private def extend (f : 𝔹 → 𝔹) (y : 𝔼) : 𝔼 :=
  f ((chartAt 𝔼 (0 : 𝔹)).symm y)

omit [DecidableEq q] in
private theorem extend_coe (f : 𝔹 → 𝔹) (x : 𝔹) : extend f (x : 𝔼) = f x := by
  rw [extend, chartAt_symm_coe]

omit [DecidableEq q] in
private theorem differentiableAt_extend {f : 𝔹 → 𝔹} {x : 𝔹}
    (hf : MDifferentiableAt 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) f x) : DifferentiableAt ℂ (extend f) x := by
  have hsymm : MDifferentiableAt 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) (chartAt 𝔼 (0 : 𝔹)).symm (x : 𝔼) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas 𝔼 (0 : 𝔹))
      (by rw [chartAt_target]; exact mem_ball_zero_iff.2 x.norm_coe_lt_one)
  rw [← chartAt_symm_coe 0 x] at hf
  exact (((contMDiff_coe (𝕜 := ℂ) (n := 1) _).mdifferentiableAt one_ne_zero).comp _
    (hf.comp _ hsymm)).differentiableAt

omit [DecidableEq q] in
/-- The inverse of a holomorphic isometry is holomorphic, since its real differentials are inverse
to complex linear maps. -/
private theorem differentiableAt_extend_symm {Φ : Isom 𝓘(ℝ, 𝔼) 𝔹}
    (hΦ : MDifferentiable 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) Φ) (y : 𝔹) :
    DifferentiableAt ℂ (extend Φ.symm) y := by
  obtain ⟨x, rfl⟩ := Φ.toDiffeomorph.surjective y
  have hx : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
  have hL := (differentiableAt_extend (hΦ x)).hasFDerivAt
  set L := fderiv ℂ (extend Φ) (x : 𝔼)
  -- `L` is the differential of the isometry `Φ`, so it is injective.
  have hinj : Function.Injective L := fun v w hvw ↦ Φ.mfderiv_injective x <| by
    have h (u : 𝔼) : mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) Φ x u = L u :=
      mfderiv_apply (hL.restrictScalars ℝ) (fun y ↦ (extend_coe Φ y).symm) u
    exact (h v).trans (hvw.trans (h w).symm)
  let e : 𝔼 ≃L[ℂ] 𝔼 :=
    (LinearEquiv.ofInjectiveEndo (L : 𝔼 →ₗ[ℂ] 𝔼) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt (extend Φ) (e : 𝔼 →L[ℂ] 𝔼) (extend Φ.symm (Φ x : 𝔼)) := by
    rw [extend_coe, hx]
    exact hL.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hball : Metric.ball (0 : 𝔼) 1 ∈ 𝓝 (Φ x : 𝔼) :=
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (Φ x).norm_coe_lt_one)
  refine (HasFDerivAt.of_local_left_inverse ?_ he ?_).differentiableAt
  · -- The inverse is smooth over `ℝ`, hence continuous.
    have hsymm : ContinuousAt (chartAt 𝔼 (0 : 𝔹)).symm (Φ x : 𝔼) :=
      (chartAt 𝔼 (0 : 𝔹)).continuousAt_symm
        (by rw [chartAt_target]; exact mem_ball_zero_iff.2 (Φ x).norm_coe_lt_one)
    exact (continuous_coe.comp Φ.symm.toDiffeomorph.continuous).continuousAt.comp hsymm
  · filter_upwards [hball] with y hy
    obtain ⟨z, rfl⟩ : ∃ z : 𝔹, (z : 𝔼) = y := ⟨mk y (mem_ball_zero_iff.1 hy), coe_mk _ _⟩
    rw [extend_coe, extend_coe, Φ.apply_symm_apply]

/-- **The holomorphic isometries of the ball are the maps of the elements of `U(1, q)`.** Together
with `TauCeti.ComplexUnitBall.unitaryToIsom_eq_unitaryToIsom_iff` this identifies the group of
holomorphic isometries of the complex hyperbolic metric with `PU(1, q)`. -/
theorem exists_unitaryToIsom_eq_iff (Φ : Isom 𝓘(ℝ, 𝔼) 𝔹) :
    (∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, unitaryToIsom g = Φ) ↔
      MDifferentiable 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) Φ := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [show ⇑(unitaryToIsom g) = (g • · : 𝔹 → 𝔹) from funext (unitaryToIsom_apply g)]
    exact (contMDiff_const_smul (n := 1) g).mdifferentiable one_ne_zero
  · intro hΦ
    have hlift {y : 𝔼} (hy : y ∈ Metric.ball (0 : 𝔼) 1) : ∃ z : 𝔹, (z : 𝔼) = y :=
      ⟨mk y (mem_ball_zero_iff.1 hy), coe_mk _ _⟩
    have hmaps (f : 𝔹 → 𝔹) : MapsTo (extend f) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun y _ ↦ mem_ball_zero_iff.2 (norm_coe_lt_one _)
    obtain ⟨g, hg⟩ := Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn
      (f := extend Φ) (f' := extend Φ.symm)
      (fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        exact (differentiableAt_extend (hΦ z)).differentiableWithinAt)
      (fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        exact (differentiableAt_extend_symm hΦ z).differentiableWithinAt)
      (hmaps _) (hmaps _)
      ⟨fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        rw [extend_coe, extend_coe, Φ.symm_apply_apply], fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        rw [extend_coe, extend_coe, Φ.apply_symm_apply]⟩
    refine ⟨g, RiemannianIsometry.ext fun x ↦ ext ?_⟩
    rw [unitaryToIsom_apply, coe_smul, ← extend_coe Φ x]
    exact (hg (mem_ball_zero_iff.2 x.norm_coe_lt_one)).symm

end Holomorphic

end TauCeti.ComplexUnitBall
