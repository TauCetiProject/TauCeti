/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MetricGradient.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Analysis.Calculus.Morse.GlobalChart
import TauCeti.Analysis.Calculus.Morse.Stable
import TauCeti.Analysis.Calculus.ProjectionGraph
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Dynamics.Flow.Chart

/-!
# Global stable and unstable manifolds of the gradient flow of a variable metric

On a finite-dimensional real inner product space `E`, let `G : E → (E →L[ℝ] E)` be a field of
operators with nonnegative quadratic forms, the metric `g_y(u, v) = ⟪G y u, v⟫` of a Riemannian
manifold read in a chart, and let `x` be a nondegenerate critical point of `f` at which `G x` is
coercive. When the negative metric gradient `-metricGradient G f = -G⁻¹ ∇ f` is globally
Lipschitz, it generates a flow (`TauCeti.flowOfLipschitz`). This file shows that the stable and
unstable sets of `x` under this flow are embedded submanifolds, of dimensions `dim E - ind_x f`
and `ind_x f`, with no assumption that the metric is Euclidean, or even constant, near `x`.

* **`f` decreases along the flow, at a rate proportional to the speed near `x`.** Along
  `-metricGradient G f` the derivative of `f` is `-g(w, w) ≤ 0`, with `w` the metric gradient
  (`TauCeti.fderiv_apply_metricGradient_nonneg`). On a thin annulus around `x`, where `G` stays
  coercive and bounded and `‖∇ f‖` is bounded below, `f` decreases at least `β` times as fast as
  the flow moves (`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_metricGradient_le`).
* **Near `x` the stable set is the local stable disk.** By the energy barrier
  (`Flow.dist_le_of_mem_stableSet_of_isIntegralCurve`), a point of the stable set close to `x`
  and with value close to `f x` never leaves a small ball, so it lies on the local stable graph
  of `TauCeti.IsNondegenerateCriticalPoint.exists_localStableGraph_neg_metricGradient`. The graph
  chart straightening this graph gives a chart at `x`, tangent to the identity, carrying the stable
  set onto the stable subspace of the linearization `-(G x)⁻¹ ∘ Hess f(x)`.
* **Transport along the flow.** When `G y` is invertible everywhere, `f` is `C^(n+1)` and `G` is
  `C^n`, the time maps of the flow are `C^n`
  (`TauCeti.contDiff_flowOfLipschitz_neg_metricGradient_apply`). A point of the stable set reaches
  the domain of the chart at `x` in finite time, and the chart composed with that time map
  straightens the stable set around the point (`TauCeti.exists_chart_of_isInvariant`).

The unstable set is treated in the same way, in backward time. The argument follows the one for
the Euclidean gradient flow of `TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart`.

## Main declarations

* `TauCeti.contDiff_flowOfLipschitz_neg_metricGradient_apply`: the time maps of the flow of
  `-metricGradient G f` are `C^n` when `f` is `C^(n+1)` and `G` is a `C^n` field of invertible
  operators.
* `TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_metricGradient_le`: the rate of decrease of
  `f` along the metric gradient on thin annuli around a nondegenerate critical point.
* `IsNondegenerateCriticalPoint.eventually_forall_dist_le_of_mem_stableSet_neg_metricGradient`
  and its unstable counterpart: near `x`, stable and unstable trajectories stay in a given ball.
* `TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`
  and its unstable counterpart: the charts at the critical point, tangent to the identity.
* `TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient` and
  `TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_chart_neg_metricGradient`: every point
  of the global stable, respectively unstable, set has a `C^n` ambient chart, with `C^n` inverse,
  carrying the set onto the stable, respectively unstable, subspace of the linearization.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2 (stable and unstable manifolds of a pseudo-gradient field).
* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006,
  §4.3 (the stable-manifold theorem).
-/

public section

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E} {f : E → ℝ} {x : E} {K : ℝ≥0} {c : ℝ}

/-- **The time maps of a metric gradient flow are `C^n`.** If `f` is `C^(n+1)` with `n ≥ 1` and `G`
is a `C^n` field of invertible operators such that `-metricGradient G f` is globally Lipschitz,
then every time map of the flow of `-metricGradient G f` is `C^n`. -/
theorem contDiff_flowOfLipschitz_neg_metricGradient_apply
    (hV : LipschitzWith K (-metricGradient G f)) {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiff ℝ (n + 1) f) (hG : ContDiff ℝ n G) (hGi : ∀ y, (G y).IsInvertible) (t : ℝ) :
    ContDiff ℝ n (flowOfLipschitz (-metricGradient G f) hV t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfield : ContDiff ℝ (m + 1) (-metricGradient G f) := contDiff_iff_contDiffAt.2 fun y ↦
    (ContDiffAt.metricGradient (n := m + 1) (by exact_mod_cast hf.contDiffAt)
      (by exact_mod_cast hG.contDiffAt) (hGi y)).neg
  exact_mod_cast contDiff_flowOfLipschitz_apply m _ hV hfield t

namespace IsNondegenerateCriticalPoint

/-- **`f` decreases along the metric gradient at a rate proportional to its length near a
nondegenerate critical point.** If `G` is continuous at a nondegenerate critical point `x` of `f`
and the quadratic form of `G x` is coercive, then inside any given radius there is an annulus
`ρ / 2 < dist w x < ρ` and a `β > 0` with `β ‖w'‖ ≤ df_w(w')` on it, for `w'` the metric gradient
of `f` at `w`. -/
theorem exists_mul_norm_metricGradient_le (h : IsNondegenerateCriticalPoint f x)
    (hG : ContinuousAt G x) (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ β > 0, ∀ w, ρ / 2 < dist w x → dist w x < ρ →
      β * ‖metricGradient G f w‖ ≤ fderiv ℝ f w (metricGradient G f w) := by
  -- Near `x`, `G` stays within `c / 2` of `G x`, so it is coercive with constant `c / 2` and
  -- bounded by `M = ‖G x‖ + c / 2`.
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.1 hG (c / 2) (half_pos hc)
  obtain ⟨ρ, hρ, hρr, κ, hκ, hgrad⟩ := h.exists_forall_le_norm_gradient (lt_min hr hδ)
  set M := ‖G x‖ + c / 2 with hMdef
  have hM : 0 < M := by positivity
  refine ⟨ρ, hρ, hρr.trans (min_le_left _ _), c / 2 * (κ / M), by positivity,
    fun w h₁ h₂ ↦ ?_⟩
  have hwδ : dist (G w) (G x) < c / 2 := hGδ (h₂.trans_le (hρr.trans (min_le_right _ _)))
  rw [dist_eq_norm] at hwδ
  have hcoer (v : E) : c / 2 * ‖v‖ ^ 2 ≤ ⟪G w v, v⟫_ℝ := by
    have := ContinuousLinearMap.sub_norm_mul_norm_sq_le_inner hGx (G w) v
    nlinarith [sq_nonneg ‖v‖]
  have hGw : (G w).IsInvertible :=
    (G w).isInvertible_of_coercive (half_pos hc) fun v ↦ by simpa using hcoer v
  set m := metricGradient G f w
  -- `‖∇ f w‖ = ‖G w m‖ ≤ M ‖m‖`, so `κ / M ≤ ‖m‖`, while `df_w(m) = g_w(m, m) ≥ (c / 2) ‖m‖²`.
  have hnorm : κ ≤ M * ‖m‖ := by
    calc κ ≤ ‖∇ f w‖ := hgrad w h₁ h₂
      _ = ‖G w m‖ := by rw [apply_metricGradient hGw]
      _ ≤ ‖G w‖ * ‖m‖ := (G w).le_opNorm m
      _ ≤ M * ‖m‖ := by
        gcongr
        calc ‖G w‖ = ‖G x + (G w - G x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖G x‖ + ‖G w - G x‖ := norm_add_le _ _
          _ ≤ M := by linarith
  have hκm : κ / M ≤ ‖m‖ := (div_le_iff₀ hM).2 (by rwa [mul_comm])
  rw [← inner_apply_metricGradient hGw]
  calc c / 2 * (κ / M) * ‖m‖ ≤ c / 2 * ‖m‖ * ‖m‖ := by
        gcongr
    _ = c / 2 * ‖m‖ ^ 2 := by ring
    _ ≤ ⟪G w m, m⟫_ℝ := hcoer m

variable (hpos : ∀ y v, 0 ≤ ⟪G y v, v⟫_ℝ) (hV : LipschitzWith K (-metricGradient G f))
include hpos

/-- Along the flow of `-metricGradient G f`, for nonnegative quadratic forms, `f` decreases at
the rate `df(metricGradient G f)` and is nonincreasing. -/
private theorem fderiv_apply_neg_metricGradient_nonpos (y : E) :
    fderiv ℝ f y ((-metricGradient G f) y) ≤ 0 := by
  rw [Pi.neg_apply, map_neg, neg_nonpos]
  exact fderiv_apply_metricGradient_nonneg (hpos y)

omit hpos in
/-- The rate of decrease of `f` along `-metricGradient G f`, in the form of the energy barrier. -/
private theorem mul_norm_le_neg_fderiv_apply_neg_metricGradient {β : ℝ} {w : E}
    (h : β * ‖metricGradient G f w‖ ≤ fderiv ℝ f w (metricGradient G f w)) :
    β * ‖(-metricGradient G f) w‖ ≤ -fderiv ℝ f w ((-metricGradient G f) w) := by
  rwa [Pi.neg_apply, norm_neg, map_neg, neg_neg]

/-- **Near a nondegenerate critical point, stable trajectories of a metric gradient flow stay
close.** For a field `G` of nonnegative quadratic forms, continuous at a nondegenerate critical
point `x` of a differentiable function `f` and coercive there, every point near `x` whose
trajectory under `-metricGradient G f` converges to `x` remains within any given distance `r > 0`
of `x` at all nonnegative times. -/
theorem eventually_forall_dist_le_of_mem_stableSet_neg_metricGradient
    (h : IsNondegenerateCriticalPoint f x) (hd : Differentiable ℝ f) (hG : ContinuousAt G x)
    (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 x, z ∈ Flow.stableSet (flowOfLipschitz (-metricGradient G f) hV) x →
      ∀ t, 0 ≤ t → dist (flowOfLipschitz (-metricGradient G f) hV t z) x ≤ r := by
  obtain ⟨ρ, hρ, hρr, β, hβ, hrate⟩ := h.exists_mul_norm_metricGradient_le hG hc hGx hr
  have hgap : f x < f x + β * (ρ - ρ / 2) := lt_add_of_pos_right _ (by nlinarith)
  filter_upwards [ball_mem_nhds x (half_pos hρ),
    (hd.continuous.tendsto x).eventually_lt_const hgap] with z hzb hzf hz t ht
  exact (Flow.dist_le_of_mem_stableSet_of_isIntegralCurve (isIntegralCurve_flowOfLipschitz hV z)
    hz (fun _ ↦ hd _) hd.continuous.continuousAt
    (fun _ ↦ fderiv_apply_neg_metricGradient_nonpos hpos _) hβ.le
    (fun w h₁ h₂ ↦ mul_norm_le_neg_fderiv_apply_neg_metricGradient (hrate w h₁ h₂))
    (mem_ball.1 hzb).le hzf ht).trans hρr

/-- **Near a nondegenerate critical point, unstable trajectories of a metric gradient flow stay
close in backward time.** The backward-time counterpart of
`IsNondegenerateCriticalPoint.eventually_forall_dist_le_of_mem_stableSet_neg_metricGradient`.
-/
theorem eventually_forall_dist_le_of_mem_unstableSet_neg_metricGradient
    (h : IsNondegenerateCriticalPoint f x) (hd : Differentiable ℝ f) (hG : ContinuousAt G x)
    (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 x, z ∈ Flow.unstableSet (flowOfLipschitz (-metricGradient G f) hV) x →
      ∀ t, t ≤ 0 → dist (flowOfLipschitz (-metricGradient G f) hV t z) x ≤ r := by
  obtain ⟨ρ, hρ, hρr, β, hβ, hrate⟩ := h.exists_mul_norm_metricGradient_le hG hc hGx hr
  have hgap : f x - β * (ρ - ρ / 2) < f x := sub_lt_self _ (by nlinarith)
  filter_upwards [ball_mem_nhds x (half_pos hρ),
    (hd.continuous.tendsto x).eventually_const_lt hgap] with z hzb hzf hz t ht
  exact (Flow.dist_le_of_mem_unstableSet_of_isIntegralCurve
    (isIntegralCurve_flowOfLipschitz hV z) hz (fun _ ↦ hd _) hd.continuous.continuousAt
    (fun _ ↦ fderiv_apply_neg_metricGradient_nonpos hpos _) hβ.le
    (fun w h₁ h₂ ↦ mul_norm_le_neg_fderiv_apply_neg_metricGradient (hrate w h₁ h₂))
    (mem_ball.1 hzb).le hzf ht).trans hρr

omit hpos in
/-- An orbit of the flow of `-metricGradient G f`, read in the displacement from `x`, is an integral
curve of the recentred field. -/
private theorem isIntegralCurveOn_flowOfLipschitz_sub (w : E) (s : Set ℝ) :
    IsIntegralCurveOn (fun t ↦ flowOfLipschitz (-metricGradient G f) hV t w - x)
      (fun _ v ↦ -metricGradient G f (x + v)) s := fun t _ ↦ by
  simpa only [add_sub_cancel, Pi.neg_apply] using
    ((isIntegralCurve_flowOfLipschitz hV w t).sub_const x).hasDerivWithinAt

omit hpos in
/-- A solution of the recentred equation on an order-connected time set containing `0` is, on that
set, the orbit of the flow of `-metricGradient G f`, read in the displacement from `x`. -/
private theorem flowOfLipschitz_eq_add_of_isIntegralCurveOn {s : Set ℝ} (hs : s.OrdConnected)
    (h0 : 0 ∈ s) {y : ℝ → E} (hy : IsIntegralCurveOn y (fun _ v ↦ -metricGradient G f (x + v)) s)
    {t : ℝ} (ht : t ∈ s) : flowOfLipschitz (-metricGradient G f) hV t (x + y 0) = x + y t := by
  refine (eq_flowOfLipschitz_of_isIntegralCurveOn hV (γ := fun t ↦ x + y t) (fun τ hτ ↦ ?_)
    (hs.uIcc_subset h0 ht)).symm
  simpa only [Pi.neg_apply] using (hy τ hτ).const_add x

/-- **A stable-set chart of a metric gradient flow at the critical point, tangent to the
identity.** Let `x` be a nondegenerate critical point of a differentiable function `f`, `C^(n+1)`
at `x` with `n ≥ 1`, and let `G` be a field of operators with nonnegative quadratic forms, `C^n` at
`x` and coercive there, such that `-metricGradient G f` is globally Lipschitz. Then there is a
`C^n` ambient chart around `x`, with `C^n` inverse and derivative the identity at `x`, carrying the
stable set of `x` under the flow of `-metricGradient G f` onto the stable subspace of the
linearization `-(G x)⁻¹ ∘ Hess f(x)`, of dimension `dim E - ind_x f`
(`TauCeti.IsNondegenerateCriticalPoint.finrank_stableSubspace_neg_inverse_comp_hessianOperator`).
-/
theorem exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id
    (h : IsNondegenerateCriticalPoint f x) {n : ℕ} (hn : 1 ≤ n) (hf : ContDiffAt ℝ (n + 1) f x)
    (hd : Differentiable ℝ f) (hG : ContDiffAt ℝ n G x) (hc : 0 < c)
    (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) x ∧
      (∀ z ∈ e.source, ContDiffAt ℝ n e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.stableSet (flowOfLipschitz (-metricGradient G f) hV) x ↔
        e z ∈ (-((G x).inverse ∘L hessianOperator f x)).stableSubspace := by
  obtain ⟨P, hP, hPr, r, hr, ρ, hρ, g, C, hg, -, hgd, hgs, hPg, -, hset, hconv⟩ :=
    h.exists_localStableGraph_neg_metricGradient hn hf hG hc hGx
  -- The graph chart `z ↦ z - g (P z)` straightens the local stable graph onto `range P`.
  let q := P.projectionGraphChart g (U := ball 0 ρ) isOpen_ball hg.continuous.continuousOn
    (fun v _ ↦ hPg v)
  have hqs : q.source = P ⁻¹' ball 0 ρ := P.projectionGraphChart_source ..
  have hqt : q.target = P ⁻¹' ball 0 ρ := P.projectionGraphChart_target ..
  have hqd : HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 := by
    simpa using P.hasFDerivAt_projectionGraphChart g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (z := 0) (D := 0) (by simpa using hgd)
  obtain ⟨V, hVconf, hVo, hxV⟩ := _root_.mem_nhds_iff.1
    (h.eventually_forall_dist_le_of_mem_stableSet_neg_metricGradient hpos hV hd hG.continuousAt hc
      hGx hr)
  rw [← hPr]
  refine exists_chart_comp_sub (by simpa [hqs] using hρ) hqd
    (fun z hz ↦ P.contDiffAt_projectionGraphChart g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (hgs _ (ball_subset_closedBall (by rwa [hqs] at hz))))
    (fun z hz ↦ P.contDiffAt_projectionGraphChart_symm g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (hgs _ (ball_subset_closedBall (by rwa [hqt] at hz)))) hVo hxV
    fun w hwV hwq ↦ ?_
  rw [hqs] at hwq
  rw [SetLike.mem_coe, P.projectionGraphChart_mem_range_iff g isOpen_ball
    hg.continuous.continuousOn (fun v _ ↦ hPg v) hP ball_subset_closedBall (fun v _ ↦ hPg v) hwq,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe, ← hset]
  -- Near `x`, a point of the stable set is one whose forward orbit stays in the ball of radius `r`.
  refine ⟨fun hw ↦ ⟨⟨_, isIntegralCurveOn_flowOfLipschitz_sub hV w _, by simp,
    fun t ht ↦ ?_⟩, (mem_ball_zero_iff.1 hwq).le⟩, fun ⟨⟨y, hy, hy0, hmaps⟩, _⟩ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact hVconf hwV hw t ht
  · refine (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn (b := 0) (γ := fun t ↦ x + y t)
      fun t ht ↦ ?_).1 (by simpa using (hconv y hy hmaps).const_add x)
    simp only [sub_zero]
    rw [← flowOfLipschitz_eq_add_of_isIntegralCurveOn hV ordConnected_Ici self_mem_Ici hy ht, hy0,
      add_sub_cancel]

/-- **An unstable-set chart of a metric gradient flow at the critical point, tangent to the
identity.** The backward-time counterpart of
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`: a
`C^n` ambient chart around `x`, with `C^n` inverse and derivative the identity at `x`, carrying the
unstable set of `x` onto the unstable subspace of the linearization `-(G x)⁻¹ ∘ Hess f(x)`, of
dimension the Morse index `ind_x f`
(`TauCeti.IsNondegenerateCriticalPoint.finrank_unstableSubspace_neg_inverse_comp_hessianOperator`).
-/
theorem exists_unstableSet_chart_neg_metricGradient_hasFDerivAt_id
    (h : IsNondegenerateCriticalPoint f x) {n : ℕ} (hn : 1 ≤ n) (hf : ContDiffAt ℝ (n + 1) f x)
    (hd : Differentiable ℝ f) (hG : ContDiffAt ℝ n G x) (hc : 0 < c)
    (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) x ∧
      (∀ z ∈ e.source, ContDiffAt ℝ n e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.unstableSet (flowOfLipschitz (-metricGradient G f) hV) x ↔
        e z ∈ (-((G x).inverse ∘L hessianOperator f x)).unstableSubspace := by
  obtain ⟨P, hP, hPr, r, hr, ρ, hρ, g, C, hg, -, hgd, hgs, hPg, -, hset, hconv⟩ :=
    h.exists_localUnstableGraph_neg_metricGradient hn hf hG hc hGx
  -- The graph chart `z ↦ z - g (Q z)` straightens the local unstable graph onto `range Q`, for the
  -- complementary projection `Q = 1 - P`.
  set Q := ContinuousLinearMap.id ℝ E - P with hQ
  have hQi : IsIdempotentElem Q := by
    rw [hQ, ← ContinuousLinearMap.one_def]
    exact hP.one_sub
  let q := Q.projectionGraphChart g (U := ball 0 ρ) isOpen_ball hg.continuous.continuousOn
    (fun v _ ↦ hPg v)
  have hqs : q.source = Q ⁻¹' ball 0 ρ := Q.projectionGraphChart_source ..
  have hqt : q.target = Q ⁻¹' ball 0 ρ := Q.projectionGraphChart_target ..
  have hqd : HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 := by
    simpa using Q.hasFDerivAt_projectionGraphChart g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (z := 0) (D := 0) (by simpa using hgd)
  obtain ⟨V, hVconf, hVo, hxV⟩ := _root_.mem_nhds_iff.1
    (h.eventually_forall_dist_le_of_mem_unstableSet_neg_metricGradient hpos hV hd hG.continuousAt hc
      hGx hr)
  rw [← hPr]
  refine exists_chart_comp_sub (by simpa [hqs] using hρ) hqd
    (fun z hz ↦ Q.contDiffAt_projectionGraphChart g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (hgs _ (ball_subset_closedBall (by rwa [hqs] at hz))))
    (fun z hz ↦ Q.contDiffAt_projectionGraphChart_symm g isOpen_ball hg.continuous.continuousOn
      (fun v _ ↦ hPg v) (hgs _ (ball_subset_closedBall (by rwa [hqt] at hz)))) hVo hxV
    fun w hwV hwq ↦ ?_
  rw [hqs] at hwq
  have hQw : ‖w - x - P (w - x)‖ ≤ ρ := (mem_ball_zero_iff.1 hwq).le
  rw [SetLike.mem_coe, Q.projectionGraphChart_mem_range_iff g isOpen_ball
    hg.continuous.continuousOn (fun v _ ↦ hPg v) hQi ball_subset_closedBall (fun v _ ↦ hPg v) hwq,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe, ← hset]
  -- Near `x`, a point of the unstable set is one whose backward orbit stays in the ball of radius
  -- `r`.
  refine ⟨fun hw ↦ ⟨⟨_, isIntegralCurveOn_flowOfLipschitz_sub hV w _, by simp,
    fun t ht ↦ ?_⟩, hQw⟩, fun ⟨⟨y, hy, hy0, hmaps⟩, _⟩ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact hVconf hwV hw t ht
  · refine (Flow.tendsto_atBot_iff_mem_unstableSet_of_eqOn (a := 0) (γ := fun t ↦ x + y t)
      fun t ht ↦ ?_).1 (by simpa using (hconv y hy hmaps).const_add x)
    simp only [sub_zero]
    rw [← flowOfLipschitz_eq_add_of_isIntegralCurveOn hV ordConnected_Iic self_mem_Iic hy ht, hy0,
      add_sub_cancel]

/-- **The stable set of a metric gradient flow is an embedded `C^n` submanifold.** Let `x` be a
nondegenerate critical point of a `C^(n+1)` function `f`, with `n ≥ 1`, and let `G` be a `C^n`
field of invertible operators with nonnegative quadratic forms, coercive at `x`, such that
`-metricGradient G f` is globally Lipschitz. Then every point `y` of the stable set of `x` under the
flow of `-metricGradient G f` has a `C^n` ambient chart, with `C^n` inverse, carrying the stable
set onto the stable subspace of the linearization `-(G x)⁻¹ ∘ Hess f(x)`, of dimension
`dim E - ind_x f`
(`TauCeti.IsNondegenerateCriticalPoint.finrank_stableSubspace_neg_inverse_comp_hessianOperator`).
-/
theorem exists_stableSet_chart_neg_metricGradient (h : IsNondegenerateCriticalPoint f x) {n : ℕ}
    (hn : 1 ≤ n) (hf : ContDiff ℝ (n + 1) f) (hG : ContDiff ℝ n G)
    (hGi : ∀ y, (G y).IsInvertible) (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) {y : E}
    (hy : y ∈ Flow.stableSet (flowOfLipschitz (-metricGradient G f) hV) x) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ n e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.stableSet (flowOfLipschitz (-metricGradient G f) hV) x ↔
        e z ∈ (-((G x).inverse ∘L hessianOperator f x)).stableSubspace := by
  obtain ⟨e, hxe, -, heC, heCs, heS⟩ :=
    h.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id hpos hV hn hf.contDiffAt
      (hf.differentiable (by simp)) hG.contDiffAt hc hGx
  obtain ⟨T, hT⟩ := ((Flow.mem_stableSet.1 hy).eventually (e.open_source.mem_nhds hxe)).exists
  exact exists_chart_of_isInvariant
    (contDiff_flowOfLipschitz_neg_metricGradient_apply hV hn hf hG hGi)
    (Flow.isInvariant_stableSet _ x) heC heCs heS hT

/-- **The unstable set of a metric gradient flow is an embedded `C^n` submanifold.** The
backward-time counterpart of
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient`: every point of
the unstable set has a `C^n` ambient chart, with `C^n` inverse, carrying the unstable set onto the
unstable subspace of the linearization `-(G x)⁻¹ ∘ Hess f(x)`, of dimension the Morse index
`ind_x f`
(`TauCeti.IsNondegenerateCriticalPoint.finrank_unstableSubspace_neg_inverse_comp_hessianOperator`).
-/
theorem exists_unstableSet_chart_neg_metricGradient (h : IsNondegenerateCriticalPoint f x) {n : ℕ}
    (hn : 1 ≤ n) (hf : ContDiff ℝ (n + 1) f) (hG : ContDiff ℝ n G)
    (hGi : ∀ y, (G y).IsInvertible) (hc : 0 < c) (hGx : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ) {y : E}
    (hy : y ∈ Flow.unstableSet (flowOfLipschitz (-metricGradient G f) hV) x) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ n e z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ Flow.unstableSet (flowOfLipschitz (-metricGradient G f) hV) x ↔
        e z ∈ (-((G x).inverse ∘L hessianOperator f x)).unstableSubspace := by
  obtain ⟨e, hxe, -, heC, heCs, heS⟩ :=
    h.exists_unstableSet_chart_neg_metricGradient_hasFDerivAt_id hpos hV hn hf.contDiffAt
      (hf.differentiable (by simp)) hG.contDiffAt hc hGx
  obtain ⟨T, hT⟩ :=
    ((Flow.mem_unstableSet.1 hy).eventually (e.open_source.mem_nhds hxe)).exists
  exact exists_chart_of_isInvariant
    (contDiff_flowOfLipschitz_neg_metricGradient_apply hV hn hf hG hGi)
    (Flow.isInvariant_unstableSet _ x) heC heCs heS hT

end IsNondegenerateCriticalPoint

end TauCeti
