/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.Equation
import Mathlib.Probability.Distributions.Gamma
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Kac's telegraph equation for a random initial direction

Let `V` and `X` be the velocity and the position of the telegraph process with speed `c`, whose
holding times are independent with exponential law of rate `a`, and let `σ` be its initial sign.
For a function `f` on the line put

`u(t, x) = E f(x + X_t)`,  `v(t, x) = E[V_t f′(x + X_t)]`.

For a continuously differentiable `f` one has `∂_t u = v` at every time, with
`∂_t u(0, x) = c E[σ] f′(x)`. Here `σ` may be any bounded random variable, and it may depend on the
holding times: at a fixed time almost no path has a switch, so almost every path is differentiable
there with derivative `V_t`.

If `σ = ±1` is independent of the holding times and `f` is twice continuously differentiable, then
`∂_t v = c² E f''(x + X_t) - 2a v` for `t ≥ 0`, with the right derivative at zero. Since
`E f''(x + X_t) = ∂²_x u(t, x)`
(`TauCeti.Probability.hasDerivAt_deriv_integral_comp_add_telegraphPosition`), this is the telegraph
equation `∂²_t u + 2a ∂_t u = c² ∂²_x u`.

`TauCeti.Probability.hasDerivWithinAt_telegraph_equation_one` is the case of the constant sign `1`,
with the expression of Kac's first-order system in place of `v`. Both are the time derivative of
`u`, so they agree. A random sign gives a mixture: the expectations are `P(σ = 1)` and `P(σ = -1)`
times those at the speeds `c` and `-c` with the constant sign `1`.

## Main statements

* `TauCeti.Probability.hasDerivAt_telegraphPosition`: the derivative of a path at a time without a
  switch.
* `TauCeti.Probability.hasDerivAt_time_integral_comp_telegraphPosition`: `∂_t u = v`.
* `TauCeti.Probability.hasDerivAt_time_integral_comp_telegraphPosition_zero`:
  `∂_t u(0, x) = c E[σ] f′(x)`.
* `TauCeti.Probability.hasDerivWithinAt_telegraph_equation`: `∂_t v = c² E f''(x + X_t) - 2a v`.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510, doi:10.1216/RMJ-1974-4-3-497.
* A. D. Kolesnik, *The explicit probability distribution of the sum of two telegraph processes*,
  arXiv:1402.6866v1, Section 2, for the symmetric initial sign.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*}

/-- **The derivative of a path.** On a nonexplosive path the position is differentiable, with
derivative `V_t`, at every time `t` that is not the time of a switch. -/
theorem hasDerivAt_telegraphPosition (c : ℝ) (σ : Ω → ℝ) {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) {t : ℝ}
    (ht : ∀ n, arrival T (n + 1) ω ≠ t.toNNReal) :
    HasDerivAt (fun s ↦ telegraphPosition c σ T s ω) (telegraphVelocity c σ T t ω) t := by
  -- The number of switches is constant near `t`.
  have hev : (fun s ↦ telegraphVelocity c σ T s ω) =ᶠ[𝓝 t]
      fun _ ↦ telegraphVelocity c σ T t ω := by
    obtain ⟨h₁, h₂⟩ := (renewalCountNat_eq_iff hω).1 (rfl : renewalCountNat T t.toNNReal ω = _)
    have h₁' : ∀ᶠ s : ℝ in 𝓝 t, arrival T (renewalCountNat T t.toNNReal ω) ω ≤ s.toNNReal := by
      cases hn : renewalCountNat T t.toNNReal ω with
      | zero => simp
      | succ n =>
        rw [hn] at h₁
        exact ((continuous_real_toNNReal.tendsto t).eventually
          (lt_mem_nhds (h₁.lt_of_ne (ht n)))).mono fun _ hs ↦ hs.le
    filter_upwards [h₁', (continuous_real_toNNReal.tendsto t).eventually (gt_mem_nhds h₂)]
      with s hs hs'
    rw [telegraphVelocity_def, telegraphVelocity_def, (renewalCountNat_eq_iff hω).2 ⟨hs, hs'⟩]
  simp only [telegraphPosition_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_telegraphVelocity c σ T ω 0 t)
    (measurable_telegraphVelocity_apply c σ T ω).stronglyMeasurable.stronglyMeasurableAtFilter
    (tendsto_const_nhds.congr' hev.symm)

variable [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} {σ : Ω → ℝ} {C : ℝ}
  {f g : ℝ → ℝ}

/-- For independent exponential holding times almost every path has the derivative `V_t` at the
fixed time `t`. -/
theorem ae_hasDerivAt_telegraphPosition (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (c : ℝ) (σ : Ω → ℝ) (t : ℝ) :
    ∀ᵐ ω ∂P, HasDerivAt (fun s ↦ telegraphPosition c σ T s ω) (telegraphVelocity c σ T t ω) t := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, arrival T (n + 1) ω ≠ t.toNNReal := by
    have hne : ∀ᵐ x ∂gammaMeasure (n + 1 : ℕ) a, x ≠ (t.toNNReal : ℝ) :=
      withDensity_absolutelyContinuous _ _ (Measure.ae_ne volume _)
    filter_upwards [((hasLaw_arrival_gammaMeasure hindep hlaw n.succ_ne_zero).ae_iff
      (measurableSet_setOfPred.1 (measurableSet_singleton _).compl)).2 hne] with ω hω h
    exact hω (congrArg _ h)
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw, ae_all_iff.2 h] with ω h₁ h₂
  exact hasDerivAt_telegraphPosition c σ h₁ h₂

/-! ### The first time derivative -/

/-- **The first time derivative.** Let the holding times be independent with exponential law of rate
`a`, let the initial sign be bounded, and let `f` be continuously differentiable. The derivative of
`E f(x + X_s)` at every time `s = t` is `E[V_t f′(x + X_t)]`. The sign may depend on the holding
times. -/
theorem hasDerivAt_time_integral_comp_telegraphPosition (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
    (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C) (hf : ContDiff ℝ 1 f) (c x t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ω, f (x + telegraphPosition c σ T s ω) ∂P)
      (∫ ω, telegraphVelocity c σ T t ω * deriv f (x + telegraphPosition c σ T t ω) ∂P) t := by
  have := hindep.isProbabilityMeasure
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    aemeasurable_coe_nnreal_real_iff.1 (hlaw n).aemeasurable
  have hf' := hf.continuous_deriv le_rfl
  have hint (s : ℝ) := integrable_comp_add_telegraphPosition hT hσm hσ hf.continuous c s x
  -- Where the position can be up to time `|t| + 1`, the function `f` is Lipschitz.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ)
    (|x| + |c| * C * (|t| + 1))).exists_bound_of_continuousOn hf'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ ↦ M * (|c| * C))
    (Metric.ball_mem_nhds t one_pos) (.of_forall fun s ↦ (hint s).aestronglyMeasurable) (hint t)
    (by fun_prop) ?_ (integrable_const _) ?_).2
  · filter_upwards [hσ] with ω hω
    have hC : 0 ≤ C := (abs_nonneg _).trans hω
    have hcσ : |c * σ ω| ≤ |c| * C := by
      rw [abs_mul]
      gcongr
    have hX (s : ℝ) (hs : s ∈ Metric.ball t 1) :
        x + telegraphPosition c σ T s ω ∈
          Metric.closedBall (0 : ℝ) (|x| + |c| * C * (|t| + 1)) := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      refine (abs_add_telegraphPosition_le c σ T x s ω).trans ?_
      gcongr
      linarith [abs_sub_abs_le_abs_sub s t]
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hX t (Metric.mem_ball_self one_pos)))
    refine LipschitzOnWith.of_dist_le_mul fun s hs r hr ↦ ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), dist_eq_norm, Real.dist_eq]
    calc _ ≤ M * |telegraphPosition c σ T s ω - telegraphPosition c σ T r ω| := by
          simpa using (convex_closedBall (0 : ℝ) _).norm_image_sub_le_of_norm_deriv_le
            (fun y _ ↦ hf.differentiable one_ne_zero y) hM (hX r hr) (hX s hs)
      _ ≤ M * (|c| * C * |s - r|) := by
          gcongr
          exact (abs_telegraphPosition_sub_le c σ T r s ω).trans (by gcongr)
      _ = M * (|c| * C) * |s - r| := by ring
  · filter_upwards [ae_hasDerivAt_telegraphPosition hindep hlaw c σ t] with ω hω
    rw [mul_comm]
    exact (hf.differentiable one_ne_zero _).hasDerivAt.comp t (hω.const_add x)

/-- **The initial velocity.** Under the hypotheses of
`TauCeti.Probability.hasDerivAt_time_integral_comp_telegraphPosition`, the derivative of
`E f(x + X_s)` at time `0` is `c E[σ] f′(x)`. -/
theorem hasDerivAt_time_integral_comp_telegraphPosition_zero (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
    (hσ : ∀ᵐ ω ∂P, |σ ω| ≤ C) (hf : ContDiff ℝ 1 f) (c x : ℝ) :
    HasDerivAt (fun s ↦ ∫ ω, f (x + telegraphPosition c σ T s ω) ∂P)
      (c * (∫ ω, σ ω ∂P) * deriv f x) 0 := by
  refine (hasDerivAt_time_integral_comp_telegraphPosition hindep hlaw hσm hσ hf c x
    0).congr_deriv ?_
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_renewalCountNat_zero_eq_zero_of_expMeasure (hlaw 0)] with ω hω
  simp [telegraphVelocity_def, hω]

/-! ### The telegraph equation -/

/-- The telegraph equation for the constant sign `1` and measurable holding times, with
`E[V_t f′(x + X_t)]` for the first time derivative. -/
private theorem hasDerivWithinAt_telegraph_equation_const (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hf : ContDiff ℝ 2 f) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, telegraphVelocity c (fun _ ↦ 1) T s ω *
        deriv f (x + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
      (c ^ 2 * ∫ ω, deriv (deriv f) (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P -
        2 * a * ∫ ω, telegraphVelocity c (fun _ ↦ 1) T t ω *
          deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P) (Ici 0) t := by
  have hv {s : ℝ} (hs : 0 ≤ s) := (uniqueDiffOn_Ici (0 : ℝ) s hs).eq_deriv _
    (hasDerivAt_time_integral_comp_telegraphPosition hindep hlaw (σ := fun _ ↦ 1) (C := 1)
      aemeasurable_const (.of_forall fun _ ↦ by simp) hf.of_succ c x s).hasDerivWithinAt
    (hasDerivWithinAt_integral_comp_telegraphPosition hT hindep hlaw hf.of_succ c x hs)
  rw [hv ht]
  exact (hasDerivWithinAt_telegraph_equation_one hT hindep hlaw hf c x ht).congr
    (fun s hs ↦ hv hs) (hv ht)

/-- For an independent initial sign, the expectation of a continuous function of the velocity and
the position is the mixture of the expectations for the constant sign `1` at the speeds `c` and
`-c`. -/
theorem integral_comp_telegraphVelocity_telegraphPosition_eq_add [IsFiniteMeasure P]
    (hT : ∀ n, AEMeasurable (T n) P) (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1)
    (hσT : IndepFun σ (fun ω n ↦ T n ω) P) {G : ℝ × ℝ → ℝ} (hG : Continuous G) (c t : ℝ) :
    ∫ ω, G (telegraphVelocity c σ T t ω, telegraphPosition c σ T t ω) ∂P =
      P.real {ω | σ ω = 1} * ∫ ω, G (telegraphVelocity c (fun _ ↦ 1) T t ω,
          telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
        P.real {ω | σ ω = -1} * ∫ ω, G (telegraphVelocity (-c) (fun _ ↦ 1) T t ω,
          telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P := by
  have hint (c : ℝ) : Integrable (fun ω ↦ G (telegraphVelocity c (fun _ ↦ 1) T t ω,
      telegraphPosition c (fun _ ↦ 1) T t ω)) P := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ)
      (max |c| (|c| * |t|))).exists_bound_of_continuousOn hG.continuousOn
    refine .of_bound (hG.measurable.comp_aemeasurable (by fun_prop)).aestronglyMeasurable M
      (.of_forall fun ω ↦ hM _ (mem_closedBall_zero_iff.2 (max_le_max ?_ ?_)))
    · simp
    · simpa using abs_telegraphPosition_le c (fun _ ↦ 1) T t ω
  have h := hσT.integral_comp_eq_add_of_ae_eq_or_eq hσm (by norm_num) hσ (H := fun s w ↦
    G (telegraphVelocity (c * s) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t w,
      telegraphPosition (c * s) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t w))
  simp only [← telegraphPosition_comp _ _ _ fun ω n ↦ T n ω,
    ← telegraphVelocity_comp _ _ _ fun ω n ↦ T n ω, mul_one, mul_neg, smul_eq_mul] at h
  rw [← h (hG.measurable.comp ((measurable_telegraphVelocity measurable_pi_apply measurable_const
      t).prodMk (measurable_telegraphPosition measurable_pi_apply measurable_const t)))
    (hG.measurable.comp ((measurable_telegraphVelocity measurable_pi_apply measurable_const
      t).prodMk (measurable_telegraphPosition measurable_pi_apply measurable_const t)))
    (hint c) (hint (-c))]
  congr with ω
  rw [telegraphPosition_eq_mul c σ, telegraphPosition_eq_mul (c * σ ω),
    telegraphVelocity_eq_mul c σ, telegraphVelocity_eq_mul (c * σ ω)]
  simp

/-- **Kac's telegraph equation for a random initial direction.** Let the holding times be
independent with exponential law of rate `a`, let the initial sign `σ = ±1` be independent of them,
and let `f` be twice continuously differentiable. Then `v(t, x) = E[V_t f′(x + X_t)]`, which is the
time derivative of `u(t, x) = E f(x + X_t)`, has at `t ≥ 0` the time derivative
`c² E f''(x + X_t) - 2a v(t, x)`, from the right at zero. (A derivative within `[0, ∞)` says
nothing at `t < 0`.) -/
theorem hasDerivWithinAt_telegraph_equation (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
    (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσT : IndepFun σ (fun ω n ↦ T n ω) P)
    (hf : ContDiff ℝ 2 f) (c x t : ℝ) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, telegraphVelocity c σ T s ω * deriv f (x + telegraphPosition c σ T s ω) ∂P)
      (c ^ 2 * ∫ ω, deriv (deriv f) (x + telegraphPosition c σ T t ω) ∂P -
        2 * a * ∫ ω, telegraphVelocity c σ T t ω * deriv f (x + telegraphPosition c σ T t ω) ∂P)
      (Ici 0) t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by simpa using ht))
  have := hindep.isProbabilityMeasure
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    aemeasurable_coe_nnreal_real_iff.1 (hlaw n).aemeasurable
  -- Pass to measurable holding times.
  let U (n : ℕ) := (hT n).mk (T n)
  have he (n : ℕ) : T n =ᵐ[P] U n := (hT n).ae_eq_mk
  have hmix {G : ℝ × ℝ → ℝ} (hG : Continuous G) (s : ℝ) :
      ∫ ω, G (telegraphVelocity c σ T s ω, telegraphPosition c σ T s ω) ∂P =
        P.real {ω | σ ω = 1} * ∫ ω, G (telegraphVelocity c (fun _ ↦ 1) U s ω,
            telegraphPosition c (fun _ ↦ 1) U s ω) ∂P +
          P.real {ω | σ ω = -1} * ∫ ω, G (telegraphVelocity (-c) (fun _ ↦ 1) U s ω,
            telegraphPosition (-c) (fun _ ↦ 1) U s ω) ∂P := by
    have hU (c : ℝ) : ∫ ω, G (telegraphVelocity c (fun _ ↦ 1) T s ω,
        telegraphPosition c (fun _ ↦ 1) T s ω) ∂P = ∫ ω, G (telegraphVelocity c (fun _ ↦ 1) U s ω,
        telegraphPosition c (fun _ ↦ 1) U s ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [telegraphVelocity_congr_ae he (.refl _ fun _ ↦ 1) c,
        telegraphPosition_congr_ae he (.refl _ fun _ ↦ 1) c] with ω h₁ h₂
      rw [h₁, h₂]
    rw [integral_comp_telegraphVelocity_telegraphPosition_eq_add hT hσm hσ hσT hG, hU, hU]
  have h (v : ℝ) := hasDerivWithinAt_telegraph_equation_const (fun n ↦ (hT n).measurable_mk)
    (hindep.congr he) (fun n ↦ (hlaw n).congr
      ((he n).symm.fun_comp (fun x : ℝ≥0 ↦ (x : ℝ)))) hf v x ht
  have h₁ := hmix (G := fun p ↦ p.1 * deriv f (x + p.2))
    (continuous_fst.mul ((hf.of_succ.continuous_deriv le_rfl).comp
      (continuous_const.add continuous_snd)))
  have h₂ := hmix (G := fun p ↦ deriv (deriv f) (x + p.2))
    ((hf.deriv'.continuous_deriv le_rfl).comp (continuous_const.add continuous_snd)) t
  simp only at h₁ h₂
  simp only [h₁, h₂]
  exact (((h c).const_mul _).fun_add ((h (-c)).const_mul _)).congr_deriv (by ring)

end TauCeti.Probability
