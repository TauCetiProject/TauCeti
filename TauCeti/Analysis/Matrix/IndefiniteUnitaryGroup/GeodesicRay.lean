/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Geodesic rays of the unit ball

For a unit vector `v` of `EuclideanSpace 𝕜 q`, with `𝕜` equal to `ℝ` or `ℂ`, the curve
`s ↦ tanh (s / √2) • v` is a geodesic line of the open ball with its invariant metric
`TauCeti.HyperbolicBall 𝕜 q`. It passes through the centre at `s = 0` and tends to `v` at `+∞`. Up
to the action of `PU(1, q)` there are no other geodesic rays: a geodesic ray which starts at the
centre and tends to `v` in the closed ball is the half `s ≥ 0` of this line.

## Main definitions

* `TauCeti.HyperbolicBall.radialLine`: the geodesic line `s ↦ tanh (s / √2) • v`.

## Main results

* `TauCeti.HyperbolicBall.isometry_radialLine` and
  `TauCeti.HyperbolicBall.tendsto_toBall_radialLine`: it is a geodesic line ending at `v`.
* `TauCeti.HyperbolicBall.eq_radialLine_of_tendsto`: the uniqueness of the geodesic ray from the
  centre to a boundary point.
* `TauCeti.HyperbolicBall.exists_smul_radialLine_eq`: every geodesic ray ending at a boundary point
  is the image under `PU(1, q)` of half a radial line.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Filter Metric Real Topology TauCeti.Matrix TauCeti.Matrix.indefiniteUnitaryGroup
open scoped InnerProductSpace NNReal

namespace TauCeti

/-- The action of `PU(1, q)` on the ball extends continuously to the boundary: if points of the
ball tend to a boundary point `b`, their images under `γ` tend to `γ • b`. -/
theorem Matrix.ProjectiveIndefiniteUnitaryGroup.tendsto_coe_smul_ball {𝕜 : Type*} [RCLike 𝕜]
    {q : Type*} [Fintype q] [DecidableEq q] {α : Type*} {l : Filter α}
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {f : α → ball (0 : EuclideanSpace 𝕜 q) 1}
    (hf : Tendsto (fun a ↦ (f a : EuclideanSpace 𝕜 q)) l (𝓝 b)) :
    Tendsto (fun a ↦ ((γ • f a : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q)) l
      (𝓝 (γ • b : sphere (0 : EuclideanSpace 𝕜 q) 1)) := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  simp only [coe_mk_smul_ball, coe_mk_smul_sphere]
  exact (Matrix.GeneralLinearGroup.continuousAt_ballMap
    (Matrix.GeneralLinearGroup.ballMapDenom_ne_zero g.property (by simp))).tendsto.comp hf

namespace HyperbolicBall

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The geodesic line `s ↦ tanh (s / √2) • v` through the centre of the ball, for a unit vector
`v`. -/
noncomputable def radialLine (v : sphere (0 : EuclideanSpace 𝕜 q) 1) (s : ℝ) :
    HyperbolicBall 𝕜 q :=
  ⟨⟨(tanh (s / √2) : 𝕜) • (v : EuclideanSpace 𝕜 q), by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, RCLike.norm_ofReal]
    exact abs_tanh_lt_one _⟩⟩

@[simp]
theorem coe_toBall_radialLine (v : sphere (0 : EuclideanSpace 𝕜 q) 1) (s : ℝ) :
    ((radialLine v s).toBall : EuclideanSpace 𝕜 q) =
      (tanh (s / √2) : 𝕜) • (v : EuclideanSpace 𝕜 q) :=
  (rfl)

@[simp]
theorem radialLine_zero (v : sphere (0 : EuclideanSpace 𝕜 q) 1) : radialLine v 0 = ⟨origin⟩ :=
  HyperbolicBall.ext (Subtype.ext (by simp))

/-- The radial lines are geodesic lines. -/
theorem isometry_radialLine (v : sphere (0 : EuclideanSpace 𝕜 q) 1) : Isometry (radialLine v) :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [dist_def, coe_toBall_radialLine, coe_toBall_radialLine,
      ballDist_tanh_smul (norm_eq_of_mem_sphere v), Real.dist_eq]

/-- The radial line of `v` tends to `v` at `+∞`. -/
theorem tendsto_toBall_radialLine (v : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    Tendsto (fun s ↦ ((radialLine v s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 v) := by
  have h : Tendsto (fun s : ℝ ↦ (tanh (s / √2) : 𝕜)) atTop (𝓝 1) := by
    rw [← RCLike.ofReal_one (K := 𝕜)]
    exact (RCLike.continuous_ofReal.tendsto _).comp
      (Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
  simpa using h.smul_const (v : EuclideanSpace 𝕜 q)

/-- The form `‖1 - ⟪x, y⟫‖ ^ 2` of two points of the ball depends only on their norms and their
distance. -/
private theorem norm_one_sub_inner_sq_eq {x y x' y' : HyperbolicBall 𝕜 q}
    (hx : ‖(x.toBall : EuclideanSpace 𝕜 q)‖ = ‖(x'.toBall : EuclideanSpace 𝕜 q)‖)
    (hy : ‖(y.toBall : EuclideanSpace 𝕜 q)‖ = ‖(y'.toBall : EuclideanSpace 𝕜 q)‖)
    (h : dist x y = dist x' y') :
    ‖1 - ⟪(x.toBall : EuclideanSpace 𝕜 q), y.toBall⟫_𝕜‖ ^ 2 =
      ‖1 - ⟪(x'.toBall : EuclideanSpace 𝕜 q), y'.toBall⟫_𝕜‖ ^ 2 := by
  have h1 := cosh_ballDist_div_sq x.norm_toBall_lt_one y.norm_toBall_lt_one
  have h2 := cosh_ballDist_div_sq x'.norm_toBall_lt_one y'.norm_toBall_lt_one
  rw [← dist_def, h, dist_def, h2, hx, hy] at h1
  have hpos (z : HyperbolicBall 𝕜 q) : 1 - ‖(z.toBall : EuclideanSpace 𝕜 q)‖ ^ 2 ≠ 0 := by
    nlinarith [z.norm_toBall_lt_one, norm_nonneg (z.toBall : EuclideanSpace 𝕜 q)]
  exact ((div_left_inj₀ (mul_ne_zero (hpos x') (hpos y'))).1 h1).symm

/-- **The geodesic ray from the centre to a boundary point is unique**: a geodesic ray which starts
at the centre and tends to `v` is the radial one. -/
theorem eq_radialLine_of_tendsto {v : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {σ : ℝ≥0 → HyperbolicBall 𝕜 q} (hσ : Isometry σ) (h0 : σ 0 = ⟨origin⟩)
    (hlim : Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 v))
    (s : ℝ≥0) : σ s = radialLine v s := by
  have hv : ‖(v : EuclideanSpace 𝕜 q)‖ = 1 := norm_eq_of_mem_sphere v
  have htanh (t : ℝ≥0) : 0 ≤ tanh (t / √2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 (div_nonneg t.coe_nonneg (sqrt_nonneg 2))) (cosh_pos _).le
  have hrad (t : ℝ≥0) :
      ‖((radialLine v t).toBall : EuclideanSpace 𝕜 q)‖ = tanh (t / √2) := by
    rw [coe_toBall_radialLine, norm_smul, hv, mul_one, RCLike.norm_ofReal, abs_of_nonneg (htanh t)]
  -- The norm of a point is determined by its distance from the centre.
  have hnorm (t : ℝ≥0) :
      ‖((σ t).toBall : EuclideanSpace 𝕜 q)‖ = ‖((radialLine v t).toBall : EuclideanSpace 𝕜 q)‖ := by
    have h := hσ.dist_eq 0 t
    rw [h0, dist_def, coe_origin, ballDist_zero_left, NNReal.dist_eq,
      NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg] at h
    rw [hrad, ← h, mul_div_cancel_left₀ _ (by positivity), tanh_artanh
      ⟨by linarith [norm_nonneg ((σ t).toBall : EuclideanSpace 𝕜 q)], (σ t).norm_toBall_lt_one⟩]
  -- Compare the two forms at `s` and `t`, and let `t` tend to infinity.
  have hform : ‖1 - ⟪((σ s).toBall : EuclideanSpace 𝕜 q), v⟫_𝕜‖ ^ 2 =
      ‖1 - ⟪((radialLine v s).toBall : EuclideanSpace 𝕜 q), v⟫_𝕜‖ ^ 2 := by
    refine tendsto_nhds_unique (((tendsto_const_nhds.inner hlim).const_sub 1).norm.pow 2) ?_
    refine Tendsto.congr (fun t ↦ (norm_one_sub_inner_sq_eq (hnorm s) (hnorm t) ?_).symm)
      (((tendsto_const_nhds.inner
        ((tendsto_toBall_radialLine v).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))).const_sub
          1).norm.pow 2)
    rw [hσ.dist_eq, (isometry_radialLine v).dist_eq, NNReal.dist_eq, Real.dist_eq]
  set τ := tanh ((s : ℝ) / √2) with hτ
  have hτ1 : τ < 1 := tanh_lt_one _
  have hrv : 1 - ⟪((radialLine v s).toBall : EuclideanSpace 𝕜 q), v⟫_𝕜 = ((1 - τ : ℝ) : 𝕜) := by
    rw [coe_toBall_radialLine, inner_smul_left, inner_self_eq_norm_sq_to_K, hv]
    simp [hτ]
  rw [hrv, RCLike.norm_ofReal, abs_of_pos (sub_pos.2 hτ1),
    pow_left_inj₀ (norm_nonneg _) (sub_pos.2 hτ1).le two_ne_zero] at hform
  -- Equality holds in the Cauchy-Schwarz inequality for `σ s` and `v`.
  have hre : τ ≤ RCLike.re ⟪((σ s).toBall : EuclideanSpace 𝕜 q), v⟫_𝕜 := by
    have h := (RCLike.re_le_norm _).trans_eq hform
    rw [map_sub, RCLike.one_re] at h
    linarith
  refine HyperbolicBall.ext (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_)))
  have hsq := norm_sub_sq (𝕜 := 𝕜) ((σ s).toBall : EuclideanSpace 𝕜 q)
    ((radialLine v s).toBall : EuclideanSpace 𝕜 q)
  rw [hnorm, hrad, coe_toBall_radialLine, inner_smul_right, RCLike.re_ofReal_mul, ← hτ] at hsq
  rw [coe_toBall_radialLine, ← hτ]
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hre (htanh s)]) (sq_nonneg _))

variable [DecidableEq q]

/-- **Every geodesic ray ending at a boundary point is radial up to `PU(1, q)`**: if the geodesic
ray `σ` tends to `b`, then `σ s = γ • radialLine v s` for an element `γ` with `γ • v = b`. -/
theorem exists_smul_radialLine_eq {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {σ : ℝ≥0 → HyperbolicBall 𝕜 q} (hσ : Isometry σ)
    (hlim : Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b)) :
    ∃ (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (v : sphere (0 : EuclideanSpace 𝕜 q) 1),
      γ • v = b ∧ ∀ s, σ s = γ • radialLine v s := by
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (⟨origin⟩ : HyperbolicBall 𝕜 q) (σ 0)
  refine ⟨γ, γ⁻¹ • b, smul_inv_smul γ b, fun s ↦ inv_smul_eq_iff.1 ?_⟩
  refine eq_radialLine_of_tendsto (σ := fun s ↦ γ⁻¹ • σ s) ((isometry_smul _ γ⁻¹).comp hσ) ?_ ?_ s
  · rw [← hγ, inv_smul_smul]
  · simpa only [toBall_smul] using
      ProjectiveIndefiniteUnitaryGroup.tendsto_coe_smul_ball γ⁻¹ hlim

end HyperbolicBall

end TauCeti
