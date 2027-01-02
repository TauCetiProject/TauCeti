/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Energy
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic

/-!
# Exponential metric bounds from curvature

The energy of the radial Jacobi field bounds the exponential differential from above. Rauch
comparison bounds it from below before the first spherical zero. On a tangent ball these estimates
give common quadratic bounds for the exponential pullback metric.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

open Bundle CovariantDerivative Real Set
open scoped ContDiff ENNReal InnerProductSpace Manifold

public noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Exponential

variable {p : M} (v w : TangentSpace I p)

local notation "γ" => fun t : ℝ ↦ riemannianExp I M p (t • v)
local notation "S" => geodesicInterval I M p v
local notation "J" => fun t : ℝ ↦
  mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)

omit [I.Boundaryless] [T2Space M] in
private theorem radialExpJacobi_zero : J 0 = 0 := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
  -- Hold the base point fixed when rewriting the input of the dependent differential.
  change L ((0 : ℝ) • w) = 0
  exact (congrArg (fun u : TangentSpace I p ↦ L u) (zero_smul ℝ w)).trans L.map_zero

private theorem norm_radialExpJacobiDerivative_zero :
    ‖alongCurveWithin (leviCivitaConnection I M) γ J S 0‖ = ‖w‖ := by
  rw [alongCurveWithin_mfderiv_riemannianExp_zero]
  let n (q : M) := ‖(show TangentSpace I q from w)‖
  -- Keep the norm at its actual base point until the base-point equality is established.
  change n (riemannianExp I M p ((0 : ℝ) • v)) = n p
  exact congrArg n (by simp)

omit [I.Boundaryless] [T2Space M] in
private theorem norm_radialExpJacobi_one :
    ‖J 1‖ = ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  let f (x y : TangentSpace I p) := ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x y‖
  -- Rewrite in the real-valued norm of the differential to avoid dependent casts.
  change f ((1 : ℝ) • v) ((1 : ℝ) • w) = f v w
  rw [one_smul, one_smul]

end Exponential

/-- A curvature bound along an exponential ray on `[0, 1]` bounds the squared norm of the
exponential differential without assuming a normal coordinate domain. -/
theorem norm_sq_mfderiv_riemannianExp_le_of_riemannCurvatureNorm_le
    {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • v)) ≤ K) (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 ≤
      Real.exp (1 + K * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by
  let γ := fun t : ℝ ↦ riemannianExp I M p (t • v)
  let S := geodesicInterval I M p v
  let J := fun t : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)
  have hJ : IsJacobiFieldOn I γ J S := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have h₀ : (0 : ℝ) ∈ S := zero_mem_geodesicInterval
  have h₁ : (1 : ℝ) ∈ S := mem_expDomain_iff.mp hv
  have hsub : Icc (0 : ℝ) 1 ⊆ S := ordConnected_geodesicInterval.out h₀ h₁
  have h := hJ.norm_sq_add_norm_sq_le_of_riemannCurvatureNorm_le hsub
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (fun _ ht ↦ (norm_curveVelocityWithin_riemannianExp_smul (hsub ht)).le) hK
  have hfirst : ‖J 1‖ ^ 2 ≤ ‖w‖ ^ 2 * Real.exp (1 + K * ‖v‖ ^ 2) := by
    have hJ₀ : ‖J 0‖ = 0 := (congrArg norm (radialExpJacobi_zero v w)).trans norm_zero
    have hD₀ : ‖alongCurveWithin (leviCivitaConnection I M) γ J S 0‖ = ‖w‖ :=
      norm_radialExpJacobiDerivative_zero v w
    rw [hJ₀, hD₀, zero_pow two_ne_zero, zero_add, sub_zero, abs_one, mul_one] at h
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  rw [mul_comm, ← norm_radialExpJacobi_one v w]
  exact hfirst

/-- A curvature bound along an exponential ray controls the norm of the exponential differential
in every direction at each point on that ray. -/
theorem norm_mfderiv_riemannianExp_smul_le_of_riemannCurvatureNorm_le
    {p : M} {x : TangentSpace I p} (hx : x ∈ expDomain I M p) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (s • x)) ≤ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤
      Real.exp (max 1 (K * ‖x‖ ^ 2)) * ‖w‖ := by
  have hy := (starConvex_expDomain p).smul_mem hx ht.1 ht.2
  have hKy (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (s • (t • x))) ≤ K := by
    rw [smul_smul]
    exact hK _ (unitInterval.mul_mem hs ht)
  have hK₀ : 0 ≤ K := ((leviCivitaConnection I M).riemannCurvatureNorm_nonneg _).trans (hK t ht)
  have hynorm : ‖t • x‖ ≤ ‖x‖ := norm_smul_le_of_norm_le_one
    ((Real.norm_of_nonneg ht.1).trans_le ht.2) x
  have hscale : K * ‖t • x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := by gcongr
  have hsq := norm_sq_mfderiv_riemannianExp_le_of_riemannCurvatureNorm_le hy hKy w
  refine le_of_sq_le_sq (hsq.trans ?_) (by positivity)
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  linarith [le_max_left (1 : ℝ) (K * ‖x‖ ^ 2),
    hscale.trans (le_max_right 1 (K * ‖x‖ ^ 2))]

/-- For a curvature norm bound `K` on the ray and a coefficient `κ` with
`K * ‖v‖² ≤ κ < π²`, the model sine bounds the exponential differential from below.
The time-one parameter lies before the first positive zero when `κ > 0`. -/
theorem curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp_of_riemannCurvatureNorm_le
    {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) {K κ : ℝ}
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • v)) ≤ K) (hκ : K * ‖v‖ ^ 2 ≤ κ)
    (hbound : 0 < κ → 1 < Real.pi / Real.sqrt κ) (w : TangentSpace I p) :
    curvatureSine κ 1 * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  let γ := fun t : ℝ ↦ riemannianExp I M p (t • v)
  let S := geodesicInterval I M p v
  let J := fun t : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)
  let cov := leviCivitaConnection I M
  have hJ : IsJacobiFieldOn I γ J S := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have hsub : Icc (0 : ℝ) 1 ⊆ S := ordConnected_geodesicInterval.out
    zero_mem_geodesicInterval (mem_expDomain_iff.mp hv)
  have hR t (ht : t ∈ Ioo (0 : ℝ) 1) :
      ⟪cov.curvatureTensor (γ t) (J t) (curveVelocityWithin I γ S t)
        (curveVelocityWithin I γ S t), J t⟫_ℝ ≤ κ * ‖J t‖ ^ 2 := by
    let W := curveVelocityWithin I γ S t
    have h := (le_abs_self _).trans (cov.abs_riemannCurvatureTensor_le (γ t) (J t) W W (J t))
    rw [CovariantDerivative.riemannCurvatureTensor_apply,
      norm_curveVelocityWithin_riemannianExp_smul (hsub (Ioo_subset_Icc_self ht))] at h
    calc
      _ ≤ cov.riemannCurvatureNorm (γ t) * ‖J t‖ * ‖v‖ * ‖v‖ * ‖J t‖ := h
      _ = cov.riemannCurvatureNorm (γ t) * ‖v‖ ^ 2 * ‖J t‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (hK t ht) (sq_nonneg _)).trans hκ) (sq_nonneg _)
  have h := hJ.curvatureSine_mul_norm_alongCurveWithin_le_norm zero_le_one hsub
    (radialExpJacobi_zero v w) (by simpa only [sub_zero] using hbound) hR
  have hD₀ : ‖alongCurveWithin cov γ J S 0‖ = ‖w‖ := norm_radialExpJacobiDerivative_zero v w
  have hJ₁ : ‖J 1‖ = ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
    norm_radialExpJacobi_one v w
  rwa [sub_zero, hD₀, hJ₁] at h

omit [I.Boundaryless] in
private theorem curvatureCoeff_le_of_mem_ball {p : M} {R K : ℝ} {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • v)) ≤ K) :
    K * ‖v‖ ^ 2 ≤ K * R ^ 2 := by
  have hvR : ‖v‖ ≤ R := (mem_ball_zero_iff.mp hv).le
  have hK₀ := ((leviCivitaConnection I M).riemannCurvatureNorm_nonneg
    (riemannianExp I M p ((0 : ℝ) • v))).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hvR)).2 hvR) hK₀

/-- A curvature norm bound on the rays of a tangent ball in the exponential domain gives a
uniform upper bound for the exponential pullback quadratic form on that ball. -/
theorem riemannianExpPullbackMetric_le_on_ball_of_riemannCurvatureNorm_le
    {p : M} {R K : ℝ} (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hK : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • v)) ≤ K) :
    ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      riemannianExpPullbackMetric I M p v w w ≤ Real.exp (1 + K * R ^ 2) * ‖w‖ ^ 2 := by
  intro v hv w
  rw [riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq]
  exact (norm_sq_mfderiv_riemannianExp_le_of_riemannCurvatureNorm_le
    (hdom hv) (hK v hv) w).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (add_le_add_right (curvatureCoeff_le_of_mem_ball hv (hK v hv)) 1))
      (sq_nonneg _))

/-- A curvature norm bound `K` on the rays of a tangent ball of radius `R` in the exponential
domain gives two-sided bounds for the pullback quadratic form when `K * R² ≤ κ < π²`. -/
theorem riemannianExpPullbackMetric_bounds_on_ball_of_riemannCurvatureNorm_le
    {p : M} {R K κ : ℝ} (hκ : K * R ^ 2 ≤ κ)
    (hbound : 0 < κ → 1 < Real.pi / Real.sqrt κ)
    (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hK : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • v)) ≤ K) :
    ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      curvatureSine κ 1 ^ 2 * ‖w‖ ^ 2 ≤ riemannianExpPullbackMetric I M p v w w ∧
        riemannianExpPullbackMetric I M p v w w ≤ Real.exp (1 + κ) * ‖w‖ ^ 2 := by
  intro v hv w
  have hvκ := (curvatureCoeff_le_of_mem_ball hv (hK v hv)).trans hκ
  refine ⟨?_, (riemannianExpPullbackMetric_le_on_ball_of_riemannCurvatureNorm_le
    hdom hK v hv w).trans ?_⟩
  · rw [riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg (curvatureSine_pos zero_lt_one hbound).le (norm_nonneg _))
      (norm_nonneg _)).2
      (curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp_of_riemannCurvatureNorm_le
        (hdom hv) (fun t ht ↦ hK v hv t (Ioo_subset_Icc_self ht)) hvκ hbound w)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (add_le_add_right hκ 1)) (sq_nonneg _)

section Distance

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A curvature norm bound on an intrinsic ball holds along exponential rays from tangent
vectors in the ball of the same radius, for parameters in `[0, 1]`. -/
theorem riemannCurvatureNorm_le_along_ray_of_le_on_eball {p : M} {R K : ℝ}
    (hK : ∀ x ∈ Metric.eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K)
    {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • v)) ≤ K := by
  apply hK _ (Metric.mem_eball'.mpr ((edist_riemannianExp_le p (t • v)).trans_lt ?_))
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.mp hv)

/-- A curvature norm bound on the base ball gives an upper bound for the exponential pullback
quadratic form on the corresponding tangent ball in the exponential domain. -/
theorem riemannianExpPullbackMetric_le_on_ball_of_riemannCurvatureNorm_le_on_eball
    {p : M} {R K : ℝ} (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hK : ∀ x ∈ Metric.eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K) :
    ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      riemannianExpPullbackMetric I M p v w w ≤ Real.exp (1 + K * R ^ 2) * ‖w‖ ^ 2 :=
  riemannianExpPullbackMetric_le_on_ball_of_riemannCurvatureNorm_le hdom
    (fun _ hv _ ht ↦ riemannCurvatureNorm_le_along_ray_of_le_on_eball hK hv ht)

/-- A curvature norm bound `K` on the base ball gives two-sided quadratic bounds on the
tangent ball of radius `R` in the exponential domain when `K * R² ≤ κ < π²`. -/
theorem riemannianExpPullbackMetric_bounds_on_ball_of_riemannCurvatureNorm_le_on_eball
    {p : M} {R K κ : ℝ} (hκ : K * R ^ 2 ≤ κ) (hbound : 0 < κ → 1 < Real.pi / Real.sqrt κ)
    (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hK : ∀ x ∈ Metric.eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K) :
    ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      curvatureSine κ 1 ^ 2 * ‖w‖ ^ 2 ≤ riemannianExpPullbackMetric I M p v w w ∧
        riemannianExpPullbackMetric I M p v w w ≤ Real.exp (1 + κ) * ‖w‖ ^ 2 :=
  riemannianExpPullbackMetric_bounds_on_ball_of_riemannCurvatureNorm_le hκ hbound hdom
    (fun _ hv _ ht ↦ riemannCurvatureNorm_le_along_ray_of_le_on_eball hK hv ht)

/-- On a complete Riemannian manifold, curvature on the base ball controls the exponential
pullback metric on the tangent ball below the model conjugate radius. -/
theorem riemannianExpPullbackMetric_bounds_on_ball_of_completeSpace [CompleteSpace M]
    {p : M} {R K : ℝ} (hKR : K * R ^ 2 < Real.pi ^ 2)
    (hK : ∀ x ∈ Metric.eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K) :
    ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      curvatureSine (K * R ^ 2) 1 ^ 2 * ‖w‖ ^ 2 ≤ riemannianExpPullbackMetric I M p v w w ∧
        riemannianExpPullbackMetric I M p v w w ≤ Real.exp (1 + K * R ^ 2) * ‖w‖ ^ 2 := by
  refine riemannianExpPullbackMetric_bounds_on_ball_of_riemannCurvatureNorm_le_on_eball
    le_rfl (fun hκ ↦ ?_) ?_ hK
  · rw [lt_div_iff₀ (Real.sqrt_pos.2 hκ), one_mul]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) Real.pi_pos.le).1 (by rwa [Real.sq_sqrt hκ.le])
  · rw [expDomain_eq_univ_of_completeSpace p]
    exact subset_univ _

end Distance

end TauCeti.Manifold
