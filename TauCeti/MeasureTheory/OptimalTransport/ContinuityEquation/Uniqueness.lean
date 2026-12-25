/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.OrderZero

/-!
# Solutions of the continuity equation with a Lipschitz field are pushforwards

Let `v` be a time-dependent field on a finite-dimensional space, continuous in time and uniformly
Lipschitz in space on `[a, b]`, and let `φ` be its flow. A narrowly continuous curve `ν` of finite
measures that solves the continuity equation with velocity `v` is transported by the flow:
`ν t = (φ t)₊ (ν a)` for `t ∈ [a, b]` (`TauCeti.IsFlowOn.eq_map_of_isContinuityEquation`). So a
solution is determined by its value at time `a`
(`TauCeti.IsContinuityEquation.eq_of_apply_left_eq`).

The proof tests the equation with functions that are constant along the trajectories. For a smooth
`χ` with compact support let `u (t, x)` be the value of `χ` at the starting point of the trajectory
that is at `x` at time `t`. Formally `∂ₜu + ⟨∇ₓu, v t⟩ = 0`, and the equation with boundary terms
says that `∫ u (t, ·) dν t` does not depend on `t`, which is the claim. The function `u` is only
Lipschitz, since `v` need not be differentiable. Its space-time mollifications are admissible test
functions, and their derivative in the direction `(1, v t x)` is uniformly small: on the support of
the mollifier, `u` changes in this direction at most by the oscillation of the field there. The
flow is needed on a neighbourhood of `[a, b]`, for which the field is extended to be constant in
time outside the interval.

`TauCeti.ae_eq_zero_of_weak_continuity_equation` is a uniqueness theorem for a larger class of
fields, the log-Lipschitz ones. It is about densities with respect to the volume and asks for a
bounded field. Here the measures are arbitrary, and the field may grow linearly.

## References

* L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2nd ed. 2008, §8.1.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Convolution NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Transported

variable {w Φ : ℝ → E → E} {A B : ℝ} {χ : E → ℝ} {K M : ℝ≥0}

/-- The function that is constant along the trajectories of a flow `Φ` on `[A, B]` and equal to `χ`
at time `A`. Times outside `[A, B]` are replaced by the nearer endpoint. -/
private noncomputable def transported (Φ : ℝ → E → E) (hAB : A ≤ B) (χ : E → ℝ) (q : ℝ × E) : ℝ :=
  χ (invFun (Φ (projIcc A B hAB q.1)) q.2)

omit [NormedSpace ℝ E] in
private theorem transported_eq (Φ : ℝ → E → E) (hAB : A ≤ B) (χ : E → ℝ) {t : ℝ}
    (ht : t ∈ Icc A B) (x : E) : transported Φ hAB χ (t, x) = χ (invFun (Φ t) x) := by
  simp only [transported, projIcc_of_mem hAB ht]

variable [CompleteSpace E]

/-- Every point is on a trajectory at every time. -/
private theorem apply_invFun (hΦ : IsFlowOn w Φ A B) (hc : ∀ x, ContinuousOn (w · x) (Icc A B))
    (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s)) {t : ℝ} (ht : t ∈ Icc A B) (x : E) :
    Φ t (invFun (Φ t) x) = x :=
  rightInverse_invFun (hΦ.bijective hc hL ht).2 x

/-- The starting point of the trajectory through `x` depends on `x` in a Lipschitz way. -/
private theorem dist_invFun_le (hΦ : IsFlowOn w Φ A B) (hc : ∀ x, ContinuousOn (w · x) (Icc A B))
    (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s)) {t : ℝ} (ht : t ∈ Icc A B) (x z : E) :
    dist (invFun (Φ t) x) z ≤ Real.exp (K * (B - A)) * dist x (Φ t z) := by
  have h := (hΦ.antilipschitzWith hL ht).le_mul_dist (invFun (Φ t) x) z
  rw [apply_invFun hΦ hc hL ht, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) dist_nonneg)
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) K.coe_nonneg

private theorem dist_transported_le (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (hAB : A ≤ B) (hχ : LipschitzWith M χ) (q : ℝ × E) (z : E) :
    dist (transported Φ hAB χ q) (χ z) ≤
      M * Real.exp (K * (B - A)) * dist q.2 (Φ (projIcc A B hAB q.1) z) := by
  rw [mul_assoc]
  exact (hχ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (dist_invFun_le hΦ hc hL (projIcc A B hAB q.1).prop _ _) M.coe_nonneg)

private theorem continuous_transported (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (hAB : A ≤ B) (hχ : LipschitzWith M χ) : Continuous (transported Φ hAB χ) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  set z := invFun (Φ (projIcc A B hAB q₀.1)) q₀.2
  have hz : Φ (projIcc A B hAB q₀.1) z = q₀.2 :=
    apply_invFun hΦ hc hL (projIcc A B hAB q₀.1).prop _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun q ↦ dist_transported_le hΦ hc hL hAB hχ q z) ?_)
  have h : Continuous fun q : ℝ × E ↦ Φ (projIcc A B hAB q.1) z :=
    ((hΦ.isIntegralCurveOn z).continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_projIcc) fun q ↦ (projIcc A B hAB q).prop).comp
      continuous_fst
  simpa [hz] using ((continuous_snd.dist h).const_mul (M * Real.exp (K * (B - A)))).tendsto q₀

/-- Where the transported function is not `0`, the position is in a bounded set. -/
private theorem exists_forall_norm_le_of_transported_ne_zero (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (hAB : A ≤ B) (hχc : HasCompactSupport χ) :
    ∃ R : ℝ, ∀ q, transported Φ hAB χ q ≠ 0 → ‖q.2‖ ≤ R := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc.prod hχc).image_of_continuousOn
    ((hΦ.continuousOn hL).mono (prod_mono_right (subset_univ _)))).isBounded.exists_norm_le
  refine ⟨R, fun q hq ↦ hR _ ⟨(projIcc A B hAB q.1, invFun (Φ (projIcc A B hAB q.1)) q.2),
    ⟨(projIcc A B hAB q.1).prop, subset_tsupport _ hq⟩, ?_⟩⟩
  exact apply_invFun hΦ hc hL (projIcc A B hAB q.1).prop _

/-- The trajectories through the points of a ball stay near these points for a short time, uniformly
in the point and in the starting time. -/
private theorem exists_forall_dist_lt [FiniteDimensional ℝ E] (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Icc A B, ∀ r ∈ Icc A B, dist r t < ρ → ∀ x, ‖x‖ ≤ R →
      dist (Φ r (invFun (Φ t) x)) x < δ := by
  -- The starting points of these trajectories are in a compact set.
  have hbdd : BddAbove ((fun s ↦ ‖Φ s 0‖) '' Icc A B) :=
    (isCompact_Icc.image_of_continuousOn (hΦ.isIntegralCurveOn 0).continuousOn.norm).bddAbove
  set Z := closedBall (0 : E)
    (Real.exp (K * (B - A)) * (R + sSup ((fun s ↦ ‖Φ s 0‖) '' Icc A B)))
  obtain ⟨ρ, hρ, hΦρ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      ((hΦ.continuousOn hL).mono (prod_mono_right (subset_univ Z)))) δ hδ
  refine ⟨ρ, hρ, fun t ht r hr hrt x hx ↦ ?_⟩
  have hzZ : invFun (Φ t) x ∈ Z := by
    refine mem_closedBall.2 ((dist_invFun_le hΦ hc hL ht _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)))
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add hx (le_csSup hbdd ⟨_, ht, rfl⟩))
  have h := hΦρ (r, invFun (Φ t) x) ⟨hr, hzZ⟩ (t, invFun (Φ t) x) ⟨ht, hzZ⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg])
  simpa only [uncurry_apply_pair, apply_invFun hΦ hc hL ht] using h

/-- If the field is close to the vector `d` along a trajectory during a time `s`, then the
transported function changes little from its value at the start of this piece in the direction
`(1, d)`. -/
private theorem dist_transported_add_smul_le (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (hAB : A ≤ B) (hχ : LipschitzWith M χ) {η s t : ℝ} {x d : E} (hs : 0 ≤ s) (ht : t ∈ Icc A B)
    (hts : t + s ∈ Icc A B)
    (hd : ∀ r ∈ Icc t (t + s), ‖w r (Φ r (invFun (Φ t) x)) - d‖ ≤ η) :
    dist (transported Φ hAB χ ((t, x) + s • (1, d))) (transported Φ hAB χ (t, x)) ≤
      s * (M * Real.exp (K * (B - A)) * η) := by
  have hIcc : Icc t (t + s) ⊆ Icc A B := Icc_subset_Icc ht.1 hts.2
  set z := invFun (Φ t) x
  have hΦz : Φ t z = x := apply_invFun hΦ hc hL ht _
  have hbound : ‖x + s • d - Φ (t + s) z‖ ≤ η * s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r ↦ Φ r z - (r - t) • d)
      (f' := fun r ↦ w r (Φ r z) - d) (C := η) (a := t) (b := t + s)
      (fun r hr ↦ (((hΦ.isIntegralCurveOn z r (hIcc hr)).mono hIcc).fun_sub
        (((hasDerivWithinAt_id r _).sub_const _).smul_const d)).congr_deriv (by simp))
      (fun r hr ↦ hd r (Ico_subset_Icc_self hr)) _ (right_mem_Icc.2 (by linarith))
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero, hΦz] at h
    rw [norm_sub_rev]
    convert h using 2
    abel
  rw [transported_eq Φ hAB χ ht]
  refine (dist_transported_le hΦ hc hL hAB hχ _ z).trans ?_
  have hproj : (projIcc A B hAB ((t, x) + s • ((1 : ℝ), d)).1 : ℝ) = t + s := by
    simp [projIcc_of_mem hAB hts]
  rw [hproj, dist_eq_norm]
  calc _ ≤ M * Real.exp (K * (B - A)) * (η * s) := by gcongr; exact hbound
    _ = _ := by ring

/-- Along the field, the transported function changes slowly: from a point near `(t, x)` in the
direction `(1, w t x)` its slope is small, uniformly for the points at a small distance. -/
private theorem eventually_dist_transported_le [FiniteDimensional ℝ E] (hΦ : IsFlowOn w Φ A B)
    (hc : ∀ x, ContinuousOn (w · x) (Icc A B)) (hL : ∀ s ∈ Icc A B, LipschitzWith K (w s))
    (hAB : A ≤ B) (hχ : LipschitzWith M χ) {R δ η t : ℝ} {x : E} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hw : ∀ t ∈ Icc A B, ∀ t' ∈ Icc A B, ∀ x ∈ closedBall (0 : E) (R + 2),
      ∀ x' ∈ closedBall (0 : E) (R + 2), dist t' t ≤ δ → dist x' x ≤ δ → ‖w t' x' - w t x‖ ≤ η)
    (ht : t ∈ Icc (A + 1) (B - 1)) (hx : ‖x‖ ≤ R + 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ ball (0 : ℝ × E) (δ / 2),
      dist (transported Φ hAB χ ((t, x) - y + s • (1, w t x))) (transported Φ hAB χ ((t, x) - y)) ≤
        s * (M * Real.exp (K * (B - A)) * η) := by
  obtain ⟨ρ, hρ, hΦρ⟩ := exists_forall_dist_lt hΦ hc hL (R + 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ρ (δ / 2) by positivity)] with s hs y hy
  obtain ⟨hsρ, hsδ⟩ := lt_min_iff.1 hs.2
  have hs₀ : 0 < s := hs.1
  have hy₁ := abs_lt.1 ((norm_fst_le y).trans_lt (mem_ball_zero_iff.1 hy))
  have hy₂ : ‖y.2‖ < δ / 2 := (norm_snd_le y).trans_lt (mem_ball_zero_iff.1 hy)
  have ht' : t - y.1 ∈ Icc A B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : t - y.1 + s ∈ Icc A B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine dist_transported_add_smul_le hΦ hc hL hAB hχ hs₀.le ht' hts fun r hr ↦ ?_
  have hrAB : r ∈ Icc A B := Icc_subset_Icc ht'.1 hts.2 hr
  -- The trajectory stays near `x` during a time `s`.
  have h₁ := hΦρ _ ht' r hrAB
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]) (x - y.2)
    ((norm_sub_le _ _).trans (by linarith))
  have h₂ : dist (Φ r (invFun (Φ (t - y.1)) (x - y.2))) x ≤ δ := by
    refine (dist_triangle _ (x - y.2) _).trans ?_
    rw [dist_eq_norm (x - y.2) x, sub_sub_cancel_left, norm_neg]
    linarith
  refine hw t ⟨by linarith [ht.1], by linarith [ht.2]⟩ r hrAB x
    (mem_closedBall_zero_iff.2 (by linarith)) _ (mem_closedBall_zero_iff.2 ?_) ?_ h₂
  · rw [dist_eq_norm] at h₂
    linarith [norm_le_norm_add_norm_sub' (Φ r (invFun (Φ (t - y.1)) (x - y.2))) x]
  · rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hr.1, hr.2]

end Transported

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Mollified

variable {v w Φ : ℝ → E → E} {a b : ℝ} {χ : E → ℝ} {K M : ℝ≥0} {ν : ℝ → FiniteMeasure E}
  {m : Measure (ℝ × E)} [m.IsAddHaarMeasure]

/-- The mollified transported function is almost constant along the field, for a mollifier with
small support. -/
private theorem exists_forall_fderiv_convolution_le (hΦ : IsFlowOn w Φ (a - 1) (b + 1))
    (hc : ∀ x, ContinuousOn (w · x) (Icc (a - 1) (b + 1)))
    (hL : ∀ s ∈ Icc (a - 1) (b + 1), LipschitzWith K (w s)) (hAB : a - 1 ≤ b + 1)
    (hχ : LipschitzWith M χ) (hχc : HasCompactSupport χ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ β : ContDiffBump (0 : ℝ × E), β.rOut < δ → ∀ t ∈ Icc a b, ∀ x,
      fderiv ℝ (β.normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] transported Φ hAB χ) (t, x)
        (1, w t x) ≤ M * Real.exp (K * (b + 1 - (a - 1))) * η := by
  obtain ⟨R, hR⟩ := exists_forall_norm_le_of_transported_ne_zero hΦ hc hL hAB hχc
  have hwc : ContinuousOn (uncurry w) (Icc (a - 1) (b + 1) ×ˢ closedBall (0 : E) (R + 2)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K (fun s hs ↦ (hL s hs).lipschitzOnWith)
      fun x _ ↦ hc x
  obtain ⟨δ, hδ, hwδ⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hwc) η hη
  refine ⟨min δ 1 / 2, by positivity, fun β hβ t ht x ↦ ?_⟩
  refine β.hasCompactSupport_normed.fderiv_convolution_left_apply_le β.contDiff_normed
    β.nonneg_normed β.integral_normed (continuous_transported hΦ hc hL hAB hχ).locallyIntegrable ?_
  have hsupp {y : ℝ × E} (hy : y ∈ support (β.normed m)) : y ∈ ball (0 : ℝ × E) (min δ 1 / 2) :=
    ball_subset_ball hβ.le (β.support_normed_eq (μ := m) ▸ hy)
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx
  · filter_upwards [eventually_dist_transported_le hΦ hc hL hAB hχ (lt_min hδ one_pos)
      (min_le_right _ _) (fun t ht t' ht' x hx x' hx' h₁ h₂ ↦ by
        rw [← dist_eq_norm]
        exact hwδ (t', x') ⟨ht', hx'⟩ (t, x) ⟨ht, hx⟩ (by
          rw [Prod.dist_eq]
          exact (max_le h₁ h₂).trans (min_le_left _ _)))
      (t := t) (by simpa using ht) hx] with s hs y hy
    have h := hs y (hsupp hy)
    rw [Real.dist_eq] at h
    linarith [le_abs_self (transported Φ hAB χ ((t, x) - y + s • (1, w t x)) -
      transported Φ hAB χ ((t, x) - y))]
  · -- Far away the function is `0`.
    have hzero {q : ℝ × E} (hq : R < ‖q.2‖) : transported Φ hAB χ q = 0 := by
      by_contra h
      exact (hR q h).not_gt hq
    have hs₀ : Tendsto (fun s : ℝ ↦ s * ‖w t x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)
        (f := fun s : ℝ ↦ s * ‖w t x‖)).mono_left nhdsWithin_le_nhds
    filter_upwards [hs₀.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      self_mem_nhdsWithin] with s hs (hs' : 0 < s) y hy
    have hy₂ : ‖y.2‖ < 1 / 2 := ((norm_snd_le y).trans_lt (mem_ball_zero_iff.1 (hsupp hy))).trans_le
      (by linarith [min_le_right δ 1])
    have h₁ : ‖x‖ - ‖y.2‖ ≤ ‖x - y.2‖ := norm_sub_norm_le _ _
    have h₂ : ‖x - y.2‖ - ‖s • w t x‖ ≤ ‖x - y.2 + s • w t x‖ := by
      simpa using norm_sub_norm_le (x - y.2) (-(s • w t x))
    rw [norm_smul, Real.norm_of_nonneg hs'.le] at h₂
    rw [hzero (q := (t, x) - y) (by simpa using by linarith),
      hzero (q := (t, x) - y + s • (1, w t x)) (by simpa using by linarith), zero_add]
    positivity

/-- If the derivative of a bounded `C¹` function along the field is at most `c`, then its integral
against a solution grows at most at the rate `c` times the total mass. -/
private theorem integral_sub_integral_le (hab : a ≤ b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    {U : ℝ × E → ℝ} (hU : ContDiff ℝ 1 U) {N N' c : ℝ} (hN : ∀ q, ‖U q‖ ≤ N)
    (hN' : ∀ q, ‖fderiv ℝ U q‖ ≤ N') (hc : 0 ≤ c)
    (hUc : ∀ t ∈ Icc a b, ∀ x, fderiv ℝ U (t, x) (1, v t x) ≤ c) :
    ∫ x, U (b, x) ∂(ν b : Measure E) - ∫ x, U (a, x) ∂(ν a : Measure E) ≤
      (b - a) * (c * (ν a : Measure E).real univ) := by
  rw [← h.intervalIntegral_integral_fderiv_eq_sub hν hU hN hN' (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)]
  have hslice (t : ℝ) (ht : t ∈ Ioo a b) :
      ∫ x, fderiv ℝ U (t, x) (1, v t x) ∂(ν t : Measure E) ≤ c * (ν a : Measure E).real univ := by
    have ht' := Ioo_subset_Icc_self ht
    have hmass : (ν t : Measure E).real univ = (ν a : Measure E).real univ := by
      rw [measureReal_def, h.measure_univ_eq hν (left_mem_Icc.2 hab) ht', measureReal_def]
    by_cases hi : Integrable (fun x ↦ fderiv ℝ U (t, x) (1, v t x)) (ν t : Measure E)
    · refine (integral_mono hi (integrable_const c) (hUc t ht')).trans_eq ?_
      rw [integral_const, hmass, smul_eq_mul, mul_comm]
    · rw [integral_undef hi]
      positivity
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      (h.integrableOn_integral_fderiv_of_norm_fderiv_le hN')) intervalIntegrable_const
    hslice).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- The integral of the transported function does not increase from time `a` to time `b`. -/
private theorem integral_transported_le (hab : a ≤ b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hvw : ∀ t ∈ Icc a b, v t = w t) (hΦ : IsFlowOn w Φ (a - 1) (b + 1))
    (hc : ∀ x, ContinuousOn (w · x) (Icc (a - 1) (b + 1)))
    (hL : ∀ s ∈ Icc (a - 1) (b + 1), LipschitzWith K (w s)) (hAB : a - 1 ≤ b + 1)
    (hχ : LipschitzWith M χ) (hχc : HasCompactSupport χ) :
    ∫ x, transported Φ hAB χ (b, x) ∂(ν b : Measure E) ≤
      ∫ x, transported Φ hAB χ (a, x) ∂(ν a : Measure E) := by
  let m : Measure (ℝ × E) := Measure.addHaar
  have huc := continuous_transported hΦ hc hL hAB hχ
  obtain ⟨N, hN⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ⟨1 / (n + 1 : ℝ) / 2, 1 / (n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set U : ℕ → ℝ × E → ℝ := fun n ↦
    (β n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] transported Φ hAB χ
  have hUC (n : ℕ) : ContDiff ℝ 1 (U n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
      huc.locallyIntegrable
  have hUN (n : ℕ) (q : ℝ × E) : ‖U n q‖ ≤ N :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun q _ ↦ hN _
  have hlim (t : ℝ) : Tendsto (fun n ↦ ∫ x, U n (t, x) ∂(ν t : Measure E)) atTop
      (𝓝 (∫ x, transported Φ hAB χ (t, x) ∂(ν t : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ N)
      (fun n ↦ ((hUC n).continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
      (integrable_const N) (fun n ↦ .of_forall fun x ↦ hUN n _)
      (.of_forall fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous hβ huc (t, x))
  set C := M * Real.exp (K * (b + 1 - (a - 1))) * ((ν a : Measure E).real univ * (b - a))
  have _hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (sub_nonneg.2 hab))
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  obtain ⟨δ, hδ, hD⟩ := exists_forall_fderiv_convolution_le (m := m) hΦ hc hL hAB hχ hχc
    (η := θ / (C + 1)) (by positivity)
  refine le_of_tendsto_of_tendsto (hlim b) ((hlim a).add_const θ) ?_
  filter_upwards [hβ.eventually_lt_const hδ] with n hn
  have hDb := ((β n).hasCompactSupport_normed (μ := m)).norm_fderiv_convolution_left_le
    (β n).contDiff_normed (μ := m) huc.locallyIntegrable (M := N) fun q ↦ hN _
  rw [← sub_le_iff_le_add']
  refine (integral_sub_integral_le hab h hν (hUC n) (hUN n) hDb (by positivity) fun t ht x ↦
    hvw t ht ▸ hD (β n) hn t ht x).trans ?_
  calc _ = C * (θ / (C + 1)) := by ring
    _ ≤ θ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end Mollified

namespace IsFlowOn

variable {v φ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0} {ν : ℝ → FiniteMeasure E}

/-- The final time of `eq_map_of_isContinuityEquation`. -/
private theorem eq_map_right_of_isContinuityEquation (hφ : IsFlowOn v φ a b) (hab : a ≤ b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    (ν b : Measure E) = (ν a : Measure E).map (φ b) := by
  -- Extend the field to `[a - 1, b + 1]`, constant in time outside `[a, b]`.
  let w (t : ℝ) : E → E := v (projIcc a b hab t)
  have hvw (t : ℝ) (ht : t ∈ Icc a b) : v t = w t := by simp only [w, projIcc_of_mem hab ht]
  have hc (x : E) : ContinuousOn (w · x) (Icc (a - 1) (b + 1)) :=
    ((hcont x).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun t ↦ (projIcc a b hab t).prop).continuousOn
  have hL (s : ℝ) (_ : s ∈ Icc (a - 1) (b + 1)) : LipschitzWith K (w s) :=
    hLip _ (projIcc a b hab s).prop
  have hAB : a - 1 ≤ b + 1 := by linarith
  have hsub : Icc a b ⊆ Icc (a - 1) (b + 1) := Icc_subset_Icc (by linarith) (by linarith)
  have ha := hsub (left_mem_Icc.2 hab)
  have hb := hsub (right_mem_Icc.2 hab)
  obtain ⟨Φ, hΦ, -⟩ := exists_isFlowOn hc hL
  -- The flow from time `a` is the extended flow read from time `a` on.
  have hφΦ (x : E) : Φ b (invFun (Φ a) x) = φ b x := by
    have hΨ : IsFlowOn v (fun t x ↦ Φ t (invFun (Φ a) x)) a b :=
      ⟨apply_invFun hΦ hc hL ha, fun x t ht ↦ by
        rw [hvw t ht]
        exact (hΦ.isIntegralCurveOn _ t (hsub ht)).mono hsub⟩
    exact congrFun (hΨ.eqOn hφ hLip (right_mem_Icc.2 hab)) x
  have hφc : Continuous (φ b) := (hφ.lipschitzWith hLip (right_mem_Icc.2 hab)).continuous
  obtain ⟨e, he, -⟩ := hΦ.exists_homeomorph hc hL hb
  -- Test with the function that is `ψ` at time `b`.
  have hle (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
      ∫ x, ψ x ∂(ν b : Measure E) ≤ ∫ x, ψ (φ b x) ∂(ν a : Measure E) := by
    obtain ⟨M, hM⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
    have hχc : HasCompactSupport (ψ ∘ Φ b) := he ▸ hψc.comp_homeomorph e
    have := integral_transported_le hab h hν hvw hΦ hc hL hAB (hM.comp (hΦ.lipschitzWith hL hb)) hχc
    simpa only [transported_eq _ _ _ ha, transported_eq _ _ _ hb, comp_apply,
      apply_invFun hΦ hc hL hb, hφΦ] using this
  refine Measure.ext_of_forall_integral_eq_of_contDiff fun ψ hψ hψc ↦ ?_
  rw [integral_map hφc.aemeasurable hψ.continuous.aestronglyMeasurable]
  refine (hle ψ hψ hψc).antisymm ?_
  have := hle (-ψ) hψ.neg hψc.neg
  simpa [integral_neg] using this

/-- **Solutions of the continuity equation are pushforwards by the flow.** Let `v` be a field that
is continuous in time and uniformly Lipschitz in space on `[a, b]`, with flow `φ`. If a narrowly
continuous curve `ν` of finite measures solves the continuity equation with velocity `v` on
`(a, b)`, then `ν t` is the image of `ν a` under `φ t` for every `t ∈ [a, b]`. -/
theorem eq_map_of_isContinuityEquation (hφ : IsFlowOn v φ a b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) : (ν t : Measure E) = (ν a : Measure E).map (φ t) :=
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  (hφ.mono ht.2).eq_map_right_of_isContinuityEquation ht.1 (h.mono le_rfl ht.2)
    (hν.mono hsub) (fun x ↦ (hcont x).mono hsub)
    fun s hs ↦ hLip s (hsub hs)

end IsFlowOn

namespace IsContinuityEquation

variable {v : ℝ → E → E} {a b : ℝ} {K : ℝ≥0} {ν ν' : ℝ → FiniteMeasure E}

/-- **Uniqueness for the continuity equation with a Lipschitz field.** Two narrowly continuous
solutions of the continuity equation, for a field that is continuous in time and uniformly Lipschitz
in space on `[a, b]`, agree on `[a, b]` if they agree at time `a`. -/
theorem eq_of_apply_left_eq (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (h' : IsContinuityEquation (fun t ↦ (ν' t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hν' : ContinuousOn ν' (Icc a b)) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) (h₀ : ν a = ν' a) {t : ℝ} (ht : t ∈ Icc a b) :
    ν t = ν' t := by
  obtain ⟨φ, hφ, -⟩ := exists_isFlowOn hcont hLip
  refine Subtype.ext (?_ : (ν t : Measure E) = ν' t)
  rw [hφ.eq_map_of_isContinuityEquation h hν hcont hLip ht,
    hφ.eq_map_of_isContinuityEquation h' hν' hcont hLip ht, h₀]

end IsContinuityEquation

end TauCeti
