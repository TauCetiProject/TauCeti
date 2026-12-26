/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.FirstSwitch
import TauCeti.Analysis.Calculus.FDeriv.AlongCurve
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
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

The first three statements are for the position `X` with any bounded initial sign.

* `TauCeti.Probability.continuous_integral_comp_telegraphPosition`: for a continuous `g`, the
  expectation `E g(y + X_s)` is jointly continuous in `(s, y)`.
* `TauCeti.Probability.hasDerivAt_integral_comp_add_telegraphPosition`: for a continuously
  differentiable `f`, `∂_y E f(y + X_s) = E f′(y + X_s)`.
* `TauCeti.Probability.hasDerivAt_deriv_integral_comp_add_telegraphPosition`: for a twice
  continuously differentiable `f`, `∂²_y E f(y + X_s) = E f''(y + X_s)`.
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
/-- A continuous function is bounded on the values `y + X_s` of the shifted telegraph position for
`|y| ≤ R`, `|s| ≤ R` and an initial sign of absolute value at most `C`. -/
theorem exists_bound_comp_add_telegraphPosition {g : ℝ → ℝ} (hg : Continuous g)
    (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (c C R : ℝ) : ∃ M, ∀ y s ω, |y| ≤ R → |s| ≤ R → |σ ω| ≤ C →
      |g (y + telegraphPosition c σ T s ω)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (R + |c| * C * R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, fun y s ω hy hs hω ↦ hM _ (mem_closedBall_zero_iff.2 ?_)⟩
  rw [Real.norm_eq_abs]
  refine (abs_add_telegraphPosition_le c σ T y s ω).trans (add_le_add hy ?_)
  rw [abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hω (abs_nonneg c)) hs (abs_nonneg s)
    (mul_nonneg (abs_nonneg c) ((abs_nonneg _).trans hω))

variable {σ : Ω → ℝ} {C : ℝ}

/-- For a finite measure, almost everywhere measurable holding times and initial sign, a bounded
sign and a continuous `g`, the function `g` of the shifted telegraph position is integrable. -/
theorem integrable_comp_add_telegraphPosition [IsFiniteMeasure P] (hT : ∀ n, AEMeasurable (T n) P)
    (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C) {g : ℝ → ℝ} (hg : Continuous g)
    (c s y : ℝ) : Integrable (fun ω ↦ g (y + telegraphPosition c σ T s ω)) P := by
  obtain ⟨M, hM⟩ := exists_bound_comp_add_telegraphPosition hg σ T c C (|y| + |s|)
  refine .of_bound (by fun_prop) M ?_
  filter_upwards [hσ] with ω hω
  rw [Real.norm_eq_abs]
  exact hM _ _ ω (by linarith [abs_nonneg s]) (by linarith [abs_nonneg y]) hω

/-- For a finite measure, almost everywhere measurable holding times and initial sign, a bounded
sign and a continuous `g`, the expectation `E g(y + X_s)` is jointly continuous in the time `s` and
the starting point `y`. -/
theorem continuous_integral_comp_telegraphPosition [IsFiniteMeasure P]
    (hT : ∀ n, AEMeasurable (T n) P) (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C)
    {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ ∫ ω, g (p.2 + telegraphPosition c σ T p.1 ω) ∂P := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨M, hM⟩ := exists_bound_comp_add_telegraphPosition hg σ T c C (|p₀.1| + |p₀.2| + 1)
  refine continuousAt_of_dominated (bound := fun _ ↦ M) (Eventually.of_forall fun p ↦ ?_) ?_
    (integrable_const M) (ae_of_all _ fun ω ↦ ?_)
  · exact (integrable_comp_add_telegraphPosition hT hσm hσ hg c p.1 p.2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    filter_upwards [hσ] with ω hω
    rw [Real.norm_eq_abs]
    exact hM _ _ ω (by linarith [abs_sub_abs_le_abs_sub p.2 p₀.2, abs_nonneg p₀.1])
      (by linarith [abs_sub_abs_le_abs_sub p.1 p₀.1, abs_nonneg p₀.2]) hω
  · exact (hg.comp (continuous_snd.add
      ((continuous_telegraphPosition c _ T ω).comp continuous_fst))).continuousAt

/-- For a finite measure, almost everywhere measurable holding times and initial sign, a bounded
sign and a continuously differentiable `f`, the expectation `E f(y + X_s)` is differentiable in the
starting point `y`, with derivative `E f′(y + X_s)`. -/
theorem hasDerivAt_integral_comp_add_telegraphPosition [IsFiniteMeasure P]
    (hT : ∀ n, AEMeasurable (T n) P) (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c s y : ℝ) :
    HasDerivAt (fun y ↦ ∫ ω, f (y + telegraphPosition c σ T s ω) ∂P)
      (∫ ω, deriv f (y + telegraphPosition c σ T s ω) ∂P) y := by
  have hf' := hf.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := exists_bound_comp_add_telegraphPosition hf' σ T c C (|y| + |s| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y one_pos)
    (F' := fun z ω ↦ deriv f (z + telegraphPosition c σ T s ω)) (bound := fun _ ↦ M)
    (Eventually.of_forall fun z ↦ (integrable_comp_add_telegraphPosition hT hσm hσ
      hf.continuous c s z).aestronglyMeasurable)
    (integrable_comp_add_telegraphPosition hT hσm hσ hf.continuous c s y)
    (integrable_comp_add_telegraphPosition hT hσm hσ hf' c s y).aestronglyMeasurable ?_
    (integrable_const M) (ae_of_all _ fun ω z _ ↦ ?_)).2
  · filter_upwards [hσ] with ω hω z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    rw [Real.norm_eq_abs]
    exact hM _ _ ω (by linarith [abs_sub_abs_le_abs_sub z y, abs_nonneg s])
      (by linarith [abs_nonneg y]) hω
  · exact ((hf.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_add_const _ _

/-- For a finite measure, almost everywhere measurable holding times and initial sign, a bounded
sign and a twice continuously differentiable `f`, the second derivative of `E f(y + X_s)` in the
starting point `y` is `E f''(y + X_s)`. -/
theorem hasDerivAt_deriv_integral_comp_add_telegraphPosition [IsFiniteMeasure P]
    (hT : ∀ n, AEMeasurable (T n) P) (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c s y : ℝ) :
    HasDerivAt (deriv fun z ↦ ∫ ω, f (z + telegraphPosition c σ T s ω) ∂P)
      (∫ ω, deriv (deriv f) (y + telegraphPosition c σ T s ω) ∂P) y := by
  rw [deriv_eq (hasDerivAt_integral_comp_add_telegraphPosition hT hσm hσ hf.of_succ c s)]
  exact hasDerivAt_integral_comp_add_telegraphPosition hT hσm hσ hf.deriv' c s y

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
  have hTm (n : ℕ) : AEMeasurable (T n) P := (hT n).aemeasurable
  -- The integrand of the first-switch equation, read along the line.
  set k : ℝ → ℝ := fun r ↦ a * Real.exp (a * r) *
    ∫ ω, f (x + c * t - c * r + telegraphPosition (-c) (fun _ ↦ 1) T r ω) ∂P with hk_def
  have hk : Continuous k := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul
      ((continuous_integral_comp_telegraphPosition (C := 1) hTm aemeasurable_const
        (.of_forall fun _ ↦ by simp) hf (-c)).comp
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
      congr 1
      ring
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
  -- Read `u_c(s, x)` as `u_c(s, y - c (s - t))` on the curve `y = x + c (s - t)`: the chain rule
  -- along that curve adds the derivative along the line to the transport term.
  have hTm (n : ℕ) : AEMeasurable (T n) P := (hT n).aemeasurable
  have hσ : ∀ᵐ _ ∂P, |(1 : ℝ)| ≤ 1 := .of_forall fun _ ↦ by simp
  have hD := continuous_integral_comp_telegraphPosition hTm aemeasurable_const hσ
    (hf.continuous_deriv le_rfl) c
  have hcurve : HasDerivWithinAt (fun s ↦ x + c * (s - t)) (c * 1) (Ici 0) t :=
    (((hasDerivAt_id t).sub_const t).const_mul c).const_add x |>.hasDerivWithinAt
  have hline := hasDerivWithinAt_integral_comp_sub_mul_add_telegraphPosition hT hindep hlaw
    hf.continuous c x ht
  have h := hasDerivWithinAt_comp_curve_of_continuousWithinAt
    (f := fun s y ↦ ∫ ω, f (y - c * (s - t) + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
    (f' := fun s y ↦ ContinuousLinearMap.toSpanSingleton ℝ
      (∫ ω, deriv f (y - c * (s - t) + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P))
    hcurve (by simpa only [sub_self, mul_zero, add_zero] using hline)
    (Eventually.of_forall fun p ↦ ((hasDerivAt_integral_comp_add_telegraphPosition hTm
      aemeasurable_const hσ hf c p.1 (p.2 - c * (p.1 - t))).comp_sub_const p.2
        (c * (p.1 - t))).hasFDerivAt)
    (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp (hD.comp
      (continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))))).continuousWithinAt)
  simp only [add_sub_cancel_right, sub_self, mul_zero, add_zero, sub_zero, mul_one,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  exact h.congr_deriv (add_comm _ _)

end TauCeti.Probability
