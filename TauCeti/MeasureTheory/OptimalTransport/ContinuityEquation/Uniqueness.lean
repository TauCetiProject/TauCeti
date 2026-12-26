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
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Subsolution

/-!
# Solutions of the continuity equation with a Lipschitz field are pushforwards

Let `v` be a time-dependent field on a finite-dimensional space, continuous in time and uniformly
Lipschitz in space on `[a, b]`, and let `φ` be its flow. A narrowly continuous curve `ν` of finite
measures that solves the continuity equation with velocity `v` is transported by the flow:
`ν t = (φ t)₊ (ν a)` for `t ∈ [a, b]` (`TauCeti.IsFlowOn.eq_map_of_isContinuityEquation`). So a
solution is determined by its value at one time
(`TauCeti.IsContinuityEquation.eq_of_apply_eq`).

The proof tests the equation with functions that are constant along the trajectories. For a smooth
`χ` with compact support let `u (t, x)` be the value of `χ` at the starting point of the trajectory
that is at `x` at time `t`. Formally `∂ₜu + ⟨∇ₓu, v t⟩ = 0`, and the equation with boundary terms
says that `∫ u (t, ·) dν t` does not depend on `t`, which is the claim. The function `u` is only
Lipschitz, since `v` need not be differentiable. Its space-time mollifications are admissible test
functions, and their derivative in the direction `(1, v t x)` is uniformly small: on the support of
the mollifier, `u` changes in this direction at most by the oscillation of the field there. The
trajectories are needed on a neighbourhood of `[a, b]`, for which the field is extended to be
constant in time outside the interval.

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

variable [CompleteSpace E] {w : ℝ → E → E} {χ : E → ℝ} {K M : ℝ≥0}

/-- The function that is constant along the trajectories of the field `w` and equal to `χ` at time
`a`. -/
private noncomputable def transported (hw : ∀ x, Continuous (w · x))
    (hL : ∀ t, LipschitzWith K (w t)) (a : ℝ) (χ : E → ℝ) (q : ℝ × E) : ℝ :=
  χ (ODE.nonautonomousSolution w hw hL q.1 q.2 a)

variable {hw : ∀ x, Continuous (w · x)} {hL : ∀ t, LipschitzWith K (w t)} {a b : ℝ}

private theorem continuous_transported (hχ : Continuous χ) : Continuous (transported hw hL a χ) :=
  hχ.comp ((ODE.continuous_nonautonomousSolution w hw hL).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))

/-- During a bounded time the transported function is supported in a bounded set. -/
private theorem exists_forall_norm_le_of_transported_ne_zero (hχc : HasCompactSupport χ) :
    ∃ R : ℝ, ∀ q : ℝ × E, q.1 ∈ Icc (a - 1) (b + 1) → transported hw hL a χ q ≠ 0 → ‖q.2‖ ≤ R := by
  have hc : Continuous fun q : ℝ × E ↦ ODE.nonautonomousSolution w hw hL a q.2 q.1 :=
    (ODE.continuous_nonautonomousSolution w hw hL).comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  obtain ⟨R, hR⟩ := ((isCompact_Icc.prod hχc).image hc).isBounded.exists_norm_le
  refine ⟨R, fun q hq₁ hq ↦ hR _ ⟨(q.1, ODE.nonautonomousSolution w hw hL q.1 q.2 a),
    ⟨hq₁, subset_tsupport _ hq⟩, ?_⟩⟩
  simp only [ODE.nonautonomousSolution_trans, ODE.nonautonomousSolution_self]

/-- The trajectories through the points of a ball stay near these points for a short time, uniformly
in the point and in the starting time. -/
private theorem exists_forall_dist_lt [FiniteDimensional ℝ E] (hw : ∀ x, Continuous (w · x))
    (hL : ∀ t, LipschitzWith K (w t)) (A B R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Icc A B, ∀ r ∈ Icc A B, dist r t < ρ → ∀ x, ‖x‖ ≤ R →
      dist (ODE.nonautonomousSolution w hw hL t x r) x < δ := by
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod ((isCompact_closedBall (0 : E) R).prod
      isCompact_Icc)).uniformContinuousOn_of_continuous
        (ODE.continuous_nonautonomousSolution w hw hL).continuousOn) δ hδ
  refine ⟨ρ, hρ, fun t ht r hr hrt x hx ↦ ?_⟩
  have hx' : x ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.2 hx
  simpa only [ODE.nonautonomousSolution_self] using h (t, x, r) ⟨ht, hx', hr⟩ (t, x, t)
    ⟨ht, hx', ht⟩ (by simpa [Prod.dist_eq, hρ] using hrt)

/-- If the field is close to the vector `d` along a trajectory during a time `s`, then the
transported function changes little from its value at the start of this piece in the direction
`(1, d)`. -/
private theorem dist_transported_add_smul_le (hχ : LipschitzWith M χ) {C η s t : ℝ} {x d : E}
    (hs : 0 ≤ s) (hC : |a - (t + s)| ≤ C)
    (hd : ∀ r ∈ Icc t (t + s), ‖w r (ODE.nonautonomousSolution w hw hL t x r) - d‖ ≤ η) :
    dist (transported hw hL a χ ((t, x) + s • (1, d))) (transported hw hL a χ (t, x)) ≤
      s * (M * Real.exp (K * C) * η) := by
  set γ := ODE.nonautonomousSolution w hw hL t x
  have hbound : dist (x + s • d) (γ (t + s)) ≤ η * s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r ↦ γ r - (r - t) • d)
      (f' := fun r ↦ w r (γ r) - d) (C := η) (a := t) (b := t + s)
      (fun r _ ↦ ((ODE.hasDerivAt_nonautonomousSolution w hw hL t x r).hasDerivWithinAt.fun_sub
        (((hasDerivWithinAt_id r _).sub_const _).smul_const d)).congr_deriv
          (by simp [γ]))
      (fun r hr ↦ hd r (Ico_subset_Icc_self hr)) _ (right_mem_Icc.2 (by linarith))
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero, γ,
      ODE.nonautonomousSolution_self] at h
    rwa [dist_comm, dist_eq_norm, add_comm x, ← sub_sub]
  have hη : 0 ≤ η * s := dist_nonneg.trans hbound
  have htrans : ODE.nonautonomousSolution w hw hL (t + s) (γ (t + s)) a = γ a :=
    ODE.nonautonomousSolution_trans w hw hL t (t + s) a x
  calc _ = dist (χ (ODE.nonautonomousSolution w hw hL (t + s) (x + s • d) a))
        (χ (ODE.nonautonomousSolution w hw hL (t + s) (γ (t + s)) a)) := by
        simp [transported, htrans, γ]
    _ ≤ M * (dist (x + s • d) (γ (t + s)) * Real.exp (K * |a - (t + s)|)) :=
        (hχ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (ODE.dist_nonautonomousSolution_le w hw hL _ _ _ _) M.coe_nonneg)
    _ ≤ M * (η * s * Real.exp (K * C)) := by gcongr
    _ = _ := by ring

/-- Along the field, the transported function changes slowly: from a point near `(t, x)` in the
direction `(1, w t x)` its slope is small, uniformly for the points at a small distance. -/
private theorem eventually_dist_transported_le [FiniteDimensional ℝ E]
    (hχ : LipschitzWith M χ) {R δ η t : ℝ} {x : E} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hwη : ∀ t ∈ Icc (a - 1) (b + 1), ∀ t' ∈ Icc (a - 1) (b + 1), ∀ x ∈ closedBall (0 : E) (R + 2),
      ∀ x' ∈ closedBall (0 : E) (R + 2), dist t' t ≤ δ → dist x' x ≤ δ → ‖w t' x' - w t x‖ ≤ η)
    (ht : t ∈ Icc a b) (hx : ‖x‖ ≤ R + 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ ball (0 : ℝ × E) (δ / 2),
      dist (transported hw hL a χ ((t, x) - y + s • (1, w t x)))
        (transported hw hL a χ ((t, x) - y)) ≤ s * (M * Real.exp (K * (b - a + 1)) * η) := by
  obtain ⟨ρ, hρ, hΦρ⟩ := exists_forall_dist_lt hw hL (a - 1) (b + 1) (R + 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ρ (δ / 2) by positivity)] with s hs y hy
  obtain ⟨hsρ, hsδ⟩ := lt_min_iff.1 hs.2
  have hs₀ : 0 < s := hs.1
  have hy₁ := abs_lt.1 ((norm_fst_le y).trans_lt (mem_ball_zero_iff.1 hy))
  have hy₂ : ‖y.2‖ < δ / 2 := (norm_snd_le y).trans_lt (mem_ball_zero_iff.1 hy)
  have ht' : t - y.1 ∈ Icc (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : t - y.1 + s ∈ Icc (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine dist_transported_add_smul_le hχ hs₀.le
    (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩) fun r hr ↦ ?_
  have hrab : r ∈ Icc (a - 1) (b + 1) := Icc_subset_Icc ht'.1 hts.2 hr
  -- The trajectory stays near `x` during a time `s`.
  have h₁ := hΦρ _ ht' r hrab
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]) (x - y.2)
    ((norm_sub_le _ _).trans (by linarith))
  have h₂ : dist (ODE.nonautonomousSolution w hw hL (t - y.1) (x - y.2) r) x ≤ δ := by
    refine (dist_triangle _ (x - y.2) _).trans ?_
    rw [dist_eq_norm (x - y.2) x, sub_sub_cancel_left, norm_neg]
    linarith
  refine hwη t ⟨by linarith [ht.1], by linarith [ht.2]⟩ r hrab x
    (mem_closedBall_zero_iff.2 (by linarith)) _ (mem_closedBall_zero_iff.2 ?_) ?_ h₂
  · rw [dist_eq_norm] at h₂
    linarith [norm_le_norm_add_norm_sub'
      (ODE.nonautonomousSolution w hw hL (t - y.1) (x - y.2) r) x]
  · rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hr.1, hr.2]

end Transported

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Mollified

variable {v w : ℝ → E → E} {a b : ℝ} {χ : E → ℝ} {K M : ℝ≥0} {ν : ℝ → FiniteMeasure E}
  {m : Measure (ℝ × E)} [m.IsAddHaarMeasure] {hw : ∀ x, Continuous (w · x)}
  {hL : ∀ t, LipschitzWith K (w t)}

/-- The mollified transported function is almost constant along the field, for a mollifier with
small support. -/
private theorem exists_forall_fderiv_convolution_le (hχ : LipschitzWith M χ)
    (hχc : HasCompactSupport χ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ β : ContDiffBump (0 : ℝ × E), β.rOut < δ → ∀ t ∈ Icc a b, ∀ x,
      fderiv ℝ (β.normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] transported hw hL a χ) (t, x)
        (1, w t x) ≤ M * Real.exp (K * (b - a + 1)) * η := by
  obtain ⟨R, hR⟩ := exists_forall_norm_le_of_transported_ne_zero (hw := hw) (hL := hL) (a := a)
    (b := b) hχc
  obtain ⟨δ, hδ, hwδ⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      (s := Icc (a - 1) (b + 1) ×ˢ closedBall (0 : E) (R + 2))
      (continuous_prod_of_continuous_lipschitzWith' (uncurry w) K hL hw).continuousOn) η hη
  refine ⟨min δ 1 / 2, by positivity, fun β hβ t ht x ↦ ?_⟩
  refine β.hasCompactSupport_normed.fderiv_convolution_left_apply_le β.contDiff_normed
    β.nonneg_normed β.integral_normed (continuous_transported hχ.continuous).locallyIntegrable ?_
  have hsupp {y : ℝ × E} (hy : y ∈ support (β.normed m)) : y ∈ ball (0 : ℝ × E) (min δ 1 / 2) :=
    ball_subset_ball hβ.le (β.support_normed_eq (μ := m) ▸ hy)
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx
  · filter_upwards [eventually_dist_transported_le (hw := hw) (hL := hL) (η := η) hχ
      (lt_min hδ one_pos)
      (min_le_right _ _) (fun t ht t' ht' x hx x' hx' h₁ h₂ ↦ by
        rw [← dist_eq_norm]
        exact hwδ (t', x') ⟨ht', hx'⟩ (t, x) ⟨ht, hx⟩ (by
          rw [Prod.dist_eq]
          exact (max_le h₁ h₂).trans (min_le_left _ _))) ht hx] with s hs y hy
    have h := hs y (hsupp hy)
    rw [Real.dist_eq] at h
    linarith [le_abs_self (transported hw hL a χ ((t, x) - y + s • (1, w t x)) -
      transported hw hL a χ ((t, x) - y))]
  · -- Far away the function is `0`.
    have hzero {q : ℝ × E} (hq₁ : q.1 ∈ Icc (a - 1) (b + 1)) (hq : R < ‖q.2‖) :
        transported hw hL a χ q = 0 := by
      by_contra h
      exact (hR q hq₁ h).not_gt hq
    have hs₀ : Tendsto (fun s : ℝ ↦ s * ‖w t x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)
        (f := fun s : ℝ ↦ s * ‖w t x‖)).mono_left nhdsWithin_le_nhds
    filter_upwards [hs₀.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hs' y hy
    have hy₁ := abs_lt.1 (((norm_fst_le y).trans_lt (mem_ball_zero_iff.1 (hsupp hy))).trans_le
      (show min δ 1 / 2 ≤ 1 / 2 by linarith [min_le_right δ 1]))
    have hy₂ : ‖y.2‖ < 1 / 2 := ((norm_snd_le y).trans_lt (mem_ball_zero_iff.1 (hsupp hy))).trans_le
      (by linarith [min_le_right δ 1])
    have h₁ : ‖x‖ - ‖y.2‖ ≤ ‖x - y.2‖ := norm_sub_norm_le _ _
    have h₂ : ‖x - y.2‖ - ‖s • w t x‖ ≤ ‖x - y.2 + s • w t x‖ := by
      simpa using norm_sub_norm_le (x - y.2) (-(s • w t x))
    rw [norm_smul, Real.norm_of_nonneg hs'.1.le] at h₂
    rw [hzero (q := (t, x) - y)
        ⟨by simpa using by linarith [ht.1], by simpa using by linarith [ht.2]⟩
        (by simpa using by linarith),
      hzero (q := (t, x) - y + s • (1, w t x))
        ⟨by simpa using by linarith [ht.1, hs'.1], by simpa using by linarith [ht.2, hs'.2]⟩
        (by simpa using by linarith), zero_add]
    exact mul_nonneg hs'.1.le (by positivity)

/-- If the derivative of a bounded `C¹` function along the field is at most `c`, then its integral
against a solution grows at most at the rate `c` times the total mass. -/
private theorem integral_sub_integral_le (hab : a ≤ b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    {U : ℝ × E → ℝ} (hU : ContDiff ℝ 1 U) {N N' c : ℝ} (hN : ∀ q, ‖U q‖ ≤ N)
    (hN' : ∀ q, ‖fderiv ℝ U q‖ ≤ N') (hc : 0 ≤ c)
    (hUc : ∀ t ∈ Icc a b, ∀ x, fderiv ℝ U (t, x) (1, v t x) ≤ c) :
    ∫ x, U (b, x) ∂(ν b : Measure E) - ∫ x, U (a, x) ∂(ν a : Measure E) ≤
      c * ((ν a : Measure E).real univ * (b - a)) := by
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc (mul_nonneg measureReal_nonneg (sub_nonneg.2 hab)))).1
    ((h.ofReal_integral_sub_integral_le_lintegral_of_fderiv_le (L := fun _ ↦ c) hν hab hU hN hN'
      fun t ht x ↦ hUc t (Ioo_subset_Icc_self ht) x).trans_eq ?_)
  rw [setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal c * (ν a : Measure E) univ)
    measurableSet_Ioo fun t ht ↦ by
      simp only [lintegral_const,
        h.measure_univ_eq hν (left_mem_Icc.2 hab) (Ioo_subset_Icc_self ht)],
    setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_assoc]

/-- The integral of the transported function does not increase from time `a` to time `b`. -/
private theorem integral_transported_le (hab : a ≤ b)
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hvw : ∀ t ∈ Icc a b, v t = w t) (hχ : LipschitzWith M χ) (hχc : HasCompactSupport χ) :
    ∫ x, transported hw hL a χ (b, x) ∂(ν b : Measure E) ≤
      ∫ x, transported hw hL a χ (a, x) ∂(ν a : Measure E) := by
  let m : Measure (ℝ × E) := Measure.addHaar
  have huc := continuous_transported (hw := hw) (hL := hL) (a := a) hχ.continuous
  obtain ⟨N, hN⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ⟨1 / (n + 1 : ℝ) / 2, 1 / (n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set U : ℕ → ℝ × E → ℝ := fun n ↦
    (β n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] transported hw hL a χ
  have hUC (n : ℕ) : ContDiff ℝ 1 (U n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
      huc.locallyIntegrable
  have hUN (n : ℕ) (q : ℝ × E) : ‖U n q‖ ≤ N :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun q _ ↦ hN _
  have hlim (t : ℝ) : Tendsto (fun n ↦ ∫ x, U n (t, x) ∂(ν t : Measure E)) atTop
      (𝓝 (∫ x, transported hw hL a χ (t, x) ∂(ν t : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ N)
      (fun n ↦ ((hUC n).continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
      (integrable_const N) (fun n ↦ .of_forall fun x ↦ hUN n _)
      (.of_forall fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous hβ huc (t, x))
  set C := M * Real.exp (K * (b - a + 1)) * ((ν a : Measure E).real univ * (b - a))
  have _hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (sub_nonneg.2 hab))
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  obtain ⟨δ, hδ, hD⟩ := exists_forall_fderiv_convolution_le (m := m) (hw := hw) (hL := hL) (a := a)
    (b := b) hχ hχc (η := θ / (C + 1)) (by positivity)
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
  -- Extend the field to all times, constant in time outside `[a, b]`.
  let w (t : ℝ) : E → E := v (projIcc a b hab t)
  have hvw (t : ℝ) (ht : t ∈ Icc a b) : v t = w t := by simp only [w, projIcc_of_mem hab ht]
  have hw (x : E) : Continuous (w · x) :=
    (hcont x).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun t ↦ (projIcc a b hab t).prop
  have hL (t : ℝ) : LipschitzWith K (w t) := hLip _ (projIcc a b hab t).prop
  have hφw (x : E) : ODE.nonautonomousSolution w hw hL a x b = φ b x := by
    have hΨ : IsFlowOn v (fun t x ↦ ODE.nonautonomousSolution w hw hL a x t) a b :=
      ⟨ODE.nonautonomousSolution_self w hw hL a, fun x t ht ↦
        hvw t ht ▸ (ODE.hasDerivAt_nonautonomousSolution w hw hL a x t).hasDerivWithinAt⟩
    exact congrFun (hΨ.eqOn hφ hLip (right_mem_Icc.2 hab)) x
  have hφL := hφ.lipschitzWith hLip (right_mem_Icc.2 hab)
  obtain ⟨e, he, -⟩ := hφ.exists_homeomorph hcont hLip (right_mem_Icc.2 hab)
  -- Test with the function that is `ψ` at time `b`.
  have hle (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
      ∫ x, ψ x ∂(ν b : Measure E) ≤ ∫ x, ψ (φ b x) ∂(ν a : Measure E) := by
    obtain ⟨M, hM⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
    have hχc : HasCompactSupport (ψ ∘ φ b) := he ▸ hψc.comp_homeomorph e
    have := integral_transported_le (hw := hw) (hL := hL) hab h hν hvw (hM.comp hφL) hχc
    simpa only [transported, comp_apply, ← hφw, ODE.nonautonomousSolution_trans,
      ODE.nonautonomousSolution_self] using this
  refine Measure.ext_of_forall_integral_eq_of_contDiff fun ψ hψ hψc ↦ ?_
  rw [integral_map hφL.continuous.aemeasurable hψ.continuous.aestronglyMeasurable]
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
in space on `[a, b]`, agree on `[a, b]` if they agree at one time `s ∈ [a, b]`. -/
theorem eq_of_apply_eq (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (h' : IsContinuityEquation (fun t ↦ (ν' t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hν' : ContinuousOn ν' (Icc a b)) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) {s t : ℝ} (hs : s ∈ Icc a b) (h₀ : ν s = ν' s)
    (ht : t ∈ Icc a b) : ν t = ν' t := by
  obtain ⟨φ, hφ, -⟩ := exists_isFlowOn hcont hLip
  have hmap {r : ℝ} (hr : r ∈ Icc a b) := hφ.eq_map_of_isContinuityEquation h hν hcont hLip hr
  have hmap' {r : ℝ} (hr : r ∈ Icc a b) := hφ.eq_map_of_isContinuityEquation h' hν' hcont hLip hr
  obtain ⟨e, he, -⟩ := hφ.exists_homeomorph hcont hLip hs
  have ha : (ν a : Measure E) = ν' a := e.toMeasurableEquiv.map_measurableEquiv_injective <| by
    rw [Homeomorph.toMeasurableEquiv_coe, he, ← hmap hs, ← hmap' hs, h₀]
  exact Subtype.ext ((hmap ht).trans (ha ▸ (hmap' ht).symm))

end IsContinuityEquation

end TauCeti
