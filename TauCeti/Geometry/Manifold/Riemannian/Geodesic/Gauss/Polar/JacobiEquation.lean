/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Jacobian
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential

/-!
# The scalar Jacobi equation for the polar Jacobian

Let `p` be a point of a two-dimensional Riemannian manifold, `v` a unit tangent vector at `p` and
`w` a tangent vector at `p` orthogonal to `v`. The angular differential
`r ↦ d(exp_p)_(r v)(r w)` is a Jacobi field along the radial geodesic `r ↦ exp_p (r v)`, normal to
it. Its norm is the polar Jacobian `j(r) = polarJacobian p v w r`, so wherever `j(r) ≠ 0` it
satisfies the scalar Jacobi equation

`j''(r) + K(exp_p (r v)) j(r) = 0`,

where `K` is the Gaussian curvature. No curvature hypothesis is made. In geodesic polar
coordinates `F(r, θ) = exp_p (r e(θ))`, with `e(θ)` the unit circle in angular arclength and
`w = e′(θ)`, this is the equation `j_rr + (K ∘ F) j = 0` for the coefficient `j` of
`F*g = dr² + j² dθ²`. Inside a normal domain, `j(r) ≠ 0` for `r ≠ 0` and `w ≠ 0`
(`TauCeti.Manifold.IsNormalDomain.polarJacobian_pos`). Integrating the scalar equation starts
from the right limit `j_r(0+) = ‖w‖` and gives the radial curvature term used in differentiating
geodesic circle length.

## Main results

* `TauCeti.Manifold.deriv_deriv_polarJacobian_add_sectionalCurvature_mul`: `j'' + K j = 0`, with
  `K` the sectional curvature of the plane spanned by the angular and radial velocities.
* `TauCeti.Manifold.deriv_deriv_polarJacobian_add_scalarCurvature_div_two_mul`: the same equation
  with `K` written as half the scalar curvature, a function of the point alone.
* `TauCeti.Manifold.IsNormalDomain.deriv_polarJacobian_eq_norm_sub_integral_scalarCurvature`: the
  derivative at a positive radius equals the initial angular speed minus the radial curvature
  integral.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10 (Jacobi fields and the differential of the exponential map).
* M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, Prentice-Hall, 1976, §4-6
  (the equation `(√G)_ρρ + K √G = 0` in geodesic polar coordinates).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {v w : TangentSpace I p} {r : ℝ}

/-- The velocity of the radial geodesic `t ↦ exp_p (t v)` at `r` is `d(exp_p)_(r v) v`, it has
unit length when `v` does, and the angular Jacobi field `d(exp_p)_(t v)(t w)` and its covariant
derivative are orthogonal to it at `r` when `w` is orthogonal to `v`. -/
private theorem polarJacobian_jacobi_data (hmem : r • v ∈ expDomain I M p) (hv : ‖v‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0) :
    curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
        (geodesicInterval I M p v) r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v ∧
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v‖ = 1 ∧
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v⟫_ℝ = 0 ∧
    ⟪alongCurveWithin (leviCivitaConnection I M) (fun t : ℝ ↦ riemannianExp I M p (t • v))
        (fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
        (geodesicInterval I M p v) r,
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v⟫_ℝ = 0 := by
  have ht := mem_geodesicInterval_iff_smul_mem_expDomain.mpr hmem
  have hvel : curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht),
      curveVelocity_riemannianExp_smul hmem]
  refine ⟨hvel, ?_, ?_, ?_⟩
  · have hg := inner_mfderiv_riemannianExp_unit_radial hmem hv
    rw [real_inner_self_eq_norm_sq] at hg
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v)]
  · rw [real_inner_comm]
    exact inner_mfderiv_riemannianExp_radial_angular hmem hvw
  · have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
    rw [← hvel, ← hJ.inner_alongCurveWithin_curveVelocityWithin_eq
      isPreconnected_geodesicInterval zero_mem_geodesicInterval ht,
      alongCurveWithin_mfderiv_riemannianExp_zero,
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval),
      curveVelocity_riemannianExp_smul_zero, zero_smul, riemannianExp_zero]
    exact (real_inner_comm v w).trans hvw

/-- **The scalar Jacobi equation for the polar Jacobian.** Let `v` be a unit tangent vector at
`p` and `w` a tangent vector orthogonal to it, in dimension two. If `r • v` lies in the domain of
`exp_p` and the polar Jacobian `j = polarJacobian p v w` does not vanish at `r`, then
`j''(r) + K j(r) = 0`, where `K` is the sectional curvature at `exp_p (r v)` of the plane spanned
by `d(exp_p)_(r v)(r w)` and `d(exp_p)_(r v) v`. -/
theorem deriv_deriv_polarJacobian_add_sectionalCurvature_mul (hmem : r • v ∈ expDomain I M p)
    (hj : polarJacobian (I := I) p v w r ≠ 0) (hv : ‖v‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    (hdim : Module.finrank ℝ (TangentSpace I (riemannianExp I M p (r • v))) = 2) :
    deriv (deriv (polarJacobian (I := I) p v w)) r +
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v) *
          polarJacobian (I := I) p v w r = 0 := by
  obtain ⟨hvel, hunit, hn, hdn⟩ := polarJacobian_jacobi_data hmem hv hvw
  rw [polarJacobian_eq_norm, Ne, norm_eq_zero] at hj
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
  have hODE := hJ.deriv_deriv_norm_add_sectionalCurvature_mul isOpen_geodesicInterval
    (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hmem) hj hdim
    (hvel ▸ hunit) (hvel ▸ hn) (hvel ▸ hdn)
  simpa only [hvel, ← polarJacobian_eq_norm] using hODE

/-- **The scalar Jacobi equation for the polar Jacobian**, with the Gaussian curvature written as
half the scalar curvature at `exp_p (r v)`. Under the hypotheses of
`TauCeti.Manifold.deriv_deriv_polarJacobian_add_sectionalCurvature_mul`,
`j''(r) + (Scal(exp_p (r v)) / 2) j(r) = 0`. -/
theorem deriv_deriv_polarJacobian_add_scalarCurvature_div_two_mul
    (hmem : r • v ∈ expDomain I M p) (hj : polarJacobian (I := I) p v w r ≠ 0) (hv : ‖v‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0)
    (hdim : Module.finrank ℝ (TangentSpace I (riemannianExp I M p (r • v))) = 2) :
    deriv (deriv (polarJacobian (I := I) p v w)) r +
      ((leviCivitaConnection I M).scalarCurvature (riemannianExp I M p (r • v)) / 2) *
        polarJacobian (I := I) p v w r = 0 := by
  obtain ⟨hvel, hunit, hn, hdn⟩ := polarJacobian_jacobi_data hmem hv hvw
  rw [polarJacobian_eq_norm, Ne, norm_eq_zero] at hj
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
  have hODE := hJ.deriv_deriv_norm_add_scalarCurvature_div_two_mul isOpen_geodesicInterval
    (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hmem) hj hdim
    (hvel ▸ hunit) (hvel ▸ hn) (hvel ▸ hdn)
  simpa only [← polarJacobian_eq_norm] using hODE

local instance :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- In a normal domain on a surface, the radial derivative of the polar Jacobian at a positive
radius is its initial angular speed minus the radial integral of Gaussian curvature times the
Jacobian. -/
theorem IsNormalDomain.deriv_polarJacobian_eq_norm_sub_integral_scalarCurvature
    {V : Set (TangentSpace I p)} (h : IsNormalDomain I M p V)
    {r : ℝ} (hr : 0 < r) (hmem : r • v ∈ V) (hv : ‖v‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E = 2) :
    deriv (polarJacobian (I := I) p v w) r = ‖w‖ -
      ∫ t in 0..r, ((leviCivitaConnection I M).scalarCurvature
        (riemannianExp I M p (t • v)) / 2) * polarJacobian (I := I) p v w t := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hj : polarJacobian (I := I) p v 0 = 0 := by
      ext t
      rw [Pi.zero_apply, polarJacobian_eq_norm, smul_zero]
      exact (congrArg norm (map_zero _)).trans norm_zero
    simp [hj]
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : t • v ∈ V := by
    have hscaled := h.smul_mem hmem (div_nonneg ht.1 hr.le) ((div_le_one hr).2 ht.2)
    rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at hscaled
  let j := polarJacobian (I := I) p v w
  let K (t : ℝ) := (leviCivitaConnection I M).scalarCurvature
    (riemannianExp I M p (t • v)) / 2
  have hγ : ContinuousOn (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc (0 : ℝ) r) :=
    (contMDiffOn_riemannianExp p).continuousOn.comp
      (continuous_id.smul continuous_const).continuousOn
      (fun t ht ↦ h.subset_expDomain (hseg t ht))
  have hK : ContinuousOn K (Icc (0 : ℝ) r) :=
    ((leviCivitaConnection I M).continuous_scalarCurvature.div_const 2).comp_continuousOn hγ
  have hq : ContinuousOn (fun t : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖)
      (Icc (0 : ℝ) r) :=
    h.contDiffOn_norm_angular_riemannianExp.continuousOn.comp
      (continuous_id.smul continuous_const).continuousOn hseg
  have hj : ContinuousOn j (Icc (0 : ℝ) r) :=
    (continuous_abs.continuousOn.mul hq).congr
      (fun t _ ↦ polarJacobian_eq_abs_mul p v w t)
  have hΩ : IsOpen {t : ℝ | 0 < t ∧ t • v ∈ V} :=
    isOpen_Ioi.inter (h.isOpen.preimage (continuous_id.smul continuous_const))
  have hj' (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) r) : ContDiffAt ℝ 1 (deriv j) t :=
    (h.contDiffOn_polarJacobian.contDiffAt
      (hΩ.mem_nhds ⟨ht.1, hseg t ⟨ht.1.le, ht.2⟩⟩)).derivWithin (by simp)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) : HasDerivAt (deriv j) (-(K t * j t)) t := by
    apply ((hj' t ⟨ht.1, ht.2.le⟩).differentiableAt one_ne_zero).hasDerivAt.congr_deriv
    have heq := deriv_deriv_polarJacobian_add_scalarCurvature_div_two_mul
      (h.subset_expDomain (hseg t ⟨ht.1.le, ht.2.le⟩))
      (ne_of_gt (h.polarJacobian_pos ht.1.ne' hw (hseg t ⟨ht.1.le, ht.2.le⟩)))
      hv hvw (by exact hdim)
    change deriv (deriv j) t + K t * j t = 0 at heq
    linarith only [heq]
  have hKi : IntervalIntegrable (fun t ↦ K t * j t) volume 0 r :=
    (show ContinuousOn (fun t ↦ K t * j t) (uIcc (0 : ℝ) r) by
      simpa only [uIcc_of_le hr.le] using hK.fun_mul hj).intervalIntegrable
  have hlim₀ : Tendsto (deriv j) (𝓝[>] 0) (𝓝 ‖w‖) := tendsto_deriv_polarJacobian_zero p v w
  have hlimr : Tendsto (deriv j) (𝓝[<] r) (𝓝 (deriv j r)) :=
    (hj' r ⟨hr, le_rfl⟩).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hd hKi.neg hlim₀ hlimr
  rw [intervalIntegral.integral_neg] at hint
  change deriv j r = ‖w‖ - ∫ t in 0..r, K t * j t
  linarith only [hint]

end TauCeti.Manifold
