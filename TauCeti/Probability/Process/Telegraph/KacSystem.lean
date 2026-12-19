/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.FirstSwitch
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kac's first-order system for the telegraph process

Let the holding times `T 0, T 1, …` be independent with the exponential law of rate `a`, let
`X^c` be the position of the telegraph process with speed `c` and initial sign `1`
(`TauCeti.Probability.telegraphPosition c (fun _ ↦ 1) T`), and for a function `f` let
`u_c(t, x) = E f(x + X^c_t)`. For a continuously differentiable `f`, Kac's first-order system

`∂_t u_c(t, x) = c E f′(x + X^c_t) + a (u_(-c)(t, x) - u_c(t, x))`

holds at every time `t ≥ 0`, the derivative being taken within `[0, ∞)`. Since
`E f′(x + X^c_t) = ∂_x u_c(t, x)`, this is the hyperbolic system `∂_t u_(±c) = ±c ∂_x u_(±c) +
a (u_(∓c) - u_(±c))`: the particle is transported at velocity `±c` and switches direction at
rate `a`. Eliminating `u_(-c)` from the two equations gives the telegraph equation.

The system comes from the first-switch equation
(`TauCeti.Probability.integral_comp_telegraphPosition_eq_of_continuous`). Along the line
`x = y - c s`, followed at the velocity of the particle before its first switch, the first-switch
equation reads `e^(as) u_c(s, y - c s) = f(y) + ∫₀ˢ a e^(ar) u_(-c)(r, y - c r) dr`; so `u_c`
changes along that line at the rate `a (u_(-c) - u_c)`. The term `c E f′(x + X^c_t)` accounts for
the motion of the line itself.

## Main statements

* `TauCeti.Probability.continuous_integral_comp_telegraphPosition`: for a continuous `g`, the
  expectation `E g(y + X^c_s)` is jointly continuous in `(s, y)`.
* `TauCeti.Probability.hasDerivAt_integral_comp_add_telegraphPosition`: for a continuously
  differentiable `f`, `∂_y E f(y + X^c_s) = E f′(y + X^c_s)`.
* `TauCeti.Probability.hasDerivWithinAt_integral_comp_telegraphPosition`: Kac's first-order
  system.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0}

omit [MeasurableSpace Ω] in
/-- A continuous function is bounded on the values `y + X^c_s` of the shifted telegraph position
for `|y| ≤ R` and `|s| ≤ R`. -/
private theorem exists_bound_comp_add_telegraphPosition {g : ℝ → ℝ} (hg : Continuous g)
    (T : ℕ → Ω → ℝ≥0) (c R : ℝ) : ∃ M, ∀ y s ω, |y| ≤ R → |s| ≤ R →
      |g (y + telegraphPosition c (fun _ ↦ 1) T s ω)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (R + |c| * R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, fun y s ω hy hs ↦ hM _ (mem_closedBall_zero_iff.2 ?_)⟩
  have hX : |telegraphPosition c (fun _ ↦ 1) T s ω| ≤ |c| * |s| := by
    simpa using abs_telegraphPosition_le c (fun _ ↦ 1) T s ω
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans
    (add_le_add hy (hX.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg c))))

/-- For a finite measure, measurable holding times and a continuous `g`, the expectation
`E g(y + X^c_s)` is jointly continuous in the time `s` and the starting point `y`. -/
theorem continuous_integral_comp_telegraphPosition [IsFiniteMeasure P]
    (hT : ∀ n, Measurable (T n)) {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ ∫ ω, g (p.2 + telegraphPosition c (fun _ ↦ 1) T p.1 ω) ∂P := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨M, hM⟩ := exists_bound_comp_add_telegraphPosition hg T c (|p₀.1| + |p₀.2| + 1)
  refine continuousAt_of_dominated (bound := fun _ ↦ M) (Eventually.of_forall fun p ↦ ?_) ?_
    (integrable_const M) (ae_of_all _ fun ω ↦ ?_)
  · exact (hg.measurable.comp (measurable_const.add
      (measurable_telegraphPosition hT measurable_const p.1))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    exact hM _ _ ω (by linarith [abs_sub_abs_le_abs_sub p.2 p₀.2, abs_nonneg p₀.1])
      (by linarith [abs_sub_abs_le_abs_sub p.1 p₀.1, abs_nonneg p₀.2])
  · exact (hg.comp (continuous_snd.add
      ((continuous_telegraphPosition c _ T ω).comp continuous_fst))).continuousAt

/-- For a finite measure, measurable holding times and a continuously differentiable `f`, the
expectation `E f(y + X^c_s)` is differentiable in the starting point `y`, with derivative
`E f′(y + X^c_s)`. -/
theorem hasDerivAt_integral_comp_add_telegraphPosition [IsFiniteMeasure P]
    (hT : ∀ n, Measurable (T n)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c s y : ℝ) :
    HasDerivAt (fun y ↦ ∫ ω, f (y + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
      (∫ ω, deriv f (y + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P) y := by
  have hmeas (g : ℝ → ℝ) (hg : Continuous g) (z : ℝ) :
      AEStronglyMeasurable (fun ω ↦ g (z + telegraphPosition c (fun _ ↦ 1) T s ω)) P :=
    (hg.measurable.comp (measurable_const.add
      (measurable_telegraphPosition hT measurable_const s))).aestronglyMeasurable
  have hf' := hf.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := exists_bound_comp_add_telegraphPosition hf' T c (|y| + |s| + 1)
  obtain ⟨M₀, hM₀⟩ := exists_bound_comp_add_telegraphPosition hf.continuous T c (|y| + |s|)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y one_pos)
    (F' := fun z ω ↦ deriv f (z + telegraphPosition c (fun _ ↦ 1) T s ω))
    (bound := fun _ ↦ M) (Eventually.of_forall (hmeas f hf.continuous))
    (Integrable.of_bound (hmeas f hf.continuous y) M₀ (ae_of_all _ fun ω ↦ ?_))
    (hmeas _ hf' y) (ae_of_all _ fun ω z hz ↦ ?_) (integrable_const M)
    (ae_of_all _ fun ω z _ ↦ ?_)).2
  · rw [Real.norm_eq_abs]
    exact hM₀ _ _ ω (by linarith [abs_nonneg s]) (by linarith [abs_nonneg y])
  · rw [Metric.mem_ball, Real.dist_eq] at hz
    rw [Real.norm_eq_abs]
    exact hM _ _ ω (by linarith [abs_sub_abs_le_abs_sub z y, abs_nonneg s])
      (by linarith [abs_nonneg y])
  · exact ((hf.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_add_const _ _

/-- If `u s` has derivative `D s y` at every point `y` and `D` is jointly continuous at `(t, x)`,
then `s ↦ u s x - u s (x - c (s - t))` has derivative `c D t x` at `t`: the spatial increment
`c (s - t)` changes `u s` by `c (s - t) D t x` up to `o(s - t)`. -/
private theorem hasDerivAt_sub_comp_sub_mul {u D : ℝ → ℝ → ℝ}
    (hu : ∀ s y, HasDerivAt (u s) (D s y) y) {t x : ℝ}
    (hD : ContinuousAt (Function.uncurry D) (t, x)) (c : ℝ) :
    HasDerivAt (fun s ↦ u s x - u s (x - c * (s - t))) (c * D t x) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hD'⟩ := Metric.continuousAt_iff.1 hD (ε / (|c| + 1)) (div_pos hε hc)
  filter_upwards [Metric.ball_mem_nhds t (div_pos hδ hc)] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hst : |s - t| < δ := hs.trans_le (div_le_self hδ.le (by linarith [abs_nonneg c]))
  have hcst : |c * (s - t)| < δ := by
    rw [abs_mul]
    calc |c| * |s - t| ≤ (|c| + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
      _ < (|c| + 1) * (δ / (|c| + 1)) := mul_lt_mul_of_pos_left hs hc
      _ = δ := mul_div_cancel₀ _ hc.ne'
  -- The mean value inequality for `ξ ↦ u s ξ - ξ D t x` on the ball of radius `δ` around `x`.
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ξ ↦ u s ξ - ξ * D t x) (f' := fun ξ ↦ D s ξ - D t x) (C := ε / (|c| + 1))
    (fun ξ _ ↦ ((hu s ξ).sub (hasDerivAt_mul_const (D t x))).hasDerivWithinAt)
    (fun ξ hξ ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hξ
      rw [← dist_eq_norm]
      exact (hD' (x := (s, ξ)) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨hst, hξ⟩)).le)
    (convex_ball x δ) (x := x - c * (s - t)) (y := x)
    (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact hcst)
    (Metric.mem_ball_self hδ)
  rw [sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [sub_self, mul_zero, sub_zero, sub_self, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    smul_eq_mul]
  calc |u s x - u s (x - c * (s - t)) - (s - t) * (c * D t x)|
      = |u s x - x * D t x - (u s (x - c * (s - t)) - (x - c * (s - t)) * D t x)| := by
        ring_nf
    _ ≤ ε / (|c| + 1) * |c * (s - t)| := hmvt
    _ ≤ ε * |s - t| := by
      rw [abs_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith

/-- **Kac's equation along the characteristics.** For independent exponential holding times of
rate `a` and a continuous `f`, along the line `y = x - c (s - t)` the function
`s ↦ u_c(s, y) = E f(y + X^c_s)` has derivative `a (u_(-c)(t, x) - u_c(t, x))` at `s = t`, within
`[0, ∞)`. -/
private theorem hasDerivWithinAt_integral_comp_sub_mul_add_telegraphPosition
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : Continuous f) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, f (x - c * (s - t) + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
      (a * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P -
        ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P)) (Ici 0) t := by
  have := hindep.isProbabilityMeasure
  -- The integrand of the first-switch equation, read along the line.
  set k : ℝ → ℝ := fun r ↦ a * Real.exp (a * r) *
    ∫ ω, f (x + c * t - c * r + telegraphPosition (-c) (fun _ ↦ 1) T r ω) ∂P with hk_def
  have hk : Continuous k := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul
      ((continuous_integral_comp_telegraphPosition hT hf (-c)).comp
        (continuous_id.prodMk (continuous_const.sub (continuous_const.mul continuous_id))))
  -- The first-switch equation along the line, with the substitution `r ↦ s - r`.
  have heq (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      ∫ ω, f (x - c * (s - t) + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P =
        Real.exp (-(a * s)) * (f (x + c * t) + ∫ r in (0 : ℝ)..s, k r) := by
    rw [integral_comp_telegraphPosition_eq_of_continuous hT hindep hlaw hf c _ s hs,
      show x - c * (s - t) + c * s = x + c * t by ring, mul_add,
      ← intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r ↦ Real.exp (-(a * s)) * k r) s (a := 0) (b := s)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hexp : Real.exp (-(a * s)) * Real.exp (a * (s - r)) = Real.exp (-(a * r)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hk_def, show x + c * t - c * (s - r) = x - c * (s - t) + c * r by ring]
    rw [← hexp]
    ring
  -- Differentiate the right side.
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(a * s))) (Real.exp (-(a * t)) * -(a : ℝ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (a : ℝ)).neg.exp
  have hH := hexp.mul ((hk.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f (x + c * t)))
  refine (hH.hasDerivWithinAt.congr_of_mem heq (mem_Ici.2 ht)).congr_deriv ?_
  · have h₁ := heq t ht
    simp only [sub_self, mul_zero, sub_zero] at h₁
    have h₂ : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by rw [← Real.exp_add]; simp
    simp only [hk_def, add_sub_cancel_right]
    linear_combination (a : ℝ) * h₁ +
      (a : ℝ) * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P) * h₂

/-- **Kac's first-order system.** Let the holding times be independent with the exponential law of
rate `a`, and for a continuously differentiable `f` let `u_c(t, x) = E f(x + X^c_t)`, where `X^c`
is the position with speed `c` and initial sign `1`. At every time `t ≥ 0`, the function
`s ↦ u_c(s, x)` has derivative `c E f′(x + X^c_t) + a (u_(-c)(t, x) - u_c(t, x))` within
`[0, ∞)`. -/
theorem hasDerivWithinAt_integral_comp_telegraphPosition (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
      (c * ∫ ω, deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
        a * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P -
          ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P)) (Ici 0) t := by
  have := hindep.isProbabilityMeasure
  -- Split `u_c(s, x)` into the change across space at time `s` and the change along the line.
  have hA := hasDerivAt_sub_comp_sub_mul
    (u := fun s y ↦ ∫ ω, f (y + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
    (fun s y ↦ hasDerivAt_integral_comp_add_telegraphPosition hT hf c s y) (t := t) (x := x)
    (continuous_integral_comp_telegraphPosition hT (hf.continuous_deriv le_rfl) c).continuousAt c
  have hB := hasDerivWithinAt_integral_comp_sub_mul_add_telegraphPosition hT hindep hlaw
    hf.continuous c x ht
  convert hA.hasDerivWithinAt.add hB using 1
  exact funext fun s ↦ (sub_add_cancel _ _).symm

end TauCeti.Probability
