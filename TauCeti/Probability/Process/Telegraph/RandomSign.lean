/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.Equation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Kac's telegraph equation for a random initial direction

Let `V` and `X` be the velocity and the position of the telegraph process with speed `c`, whose
initial sign `σ = ±1` is random and independent of the holding times, which are independent with
exponential law of rate `a`. For a function `f` on the line put

`u(t, x) = E f(x + X_t)`,  `v(t, x) = E[V_t f′(x + X_t)]`.

Then `∂_t u = v` for a continuously differentiable `f`, and `∂_t v = c² E f''(x + X_t) - 2a v` for a
twice continuously differentiable `f`, for `t ≥ 0` with right derivatives at zero. Since
`E f''(x + X_t) = ∂²_x u(t, x)`, this is the telegraph equation `∂²_t u + 2a ∂_t u = c² ∂²_x u`,
with the initial values `u(0, x) = f(x)` and `∂_t u(0, x) = c E[σ] f′(x)`. The second one follows from
`TauCeti.Probability.integral_telegraphVelocity`, which gives `E V_0 = c E[σ]`.

`TauCeti.Probability.hasDerivWithinAt_telegraph_equation_one` is the case of the constant sign `1`,
with the expression of Kac's first-order system in place of `v`. The two expressions agree: `X` has
the right derivative `V_t` at every time `t`, since the count of the switches is a right-continuous
step function, so both are the right derivative of `u`
(`TauCeti.Probability.integral_telegraphVelocity_mul_deriv_comp`). A random sign gives a mixture:
the expectations are `P(σ = 1)` and `P(σ = -1)` times those at the speeds `c` and `-c` with the
constant sign `1`.

## Main statements

* `TauCeti.Probability.hasDerivWithinAt_telegraphPosition`: the right derivative of a path.
* `TauCeti.Probability.hasDerivWithinAt_integral_comp_telegraphPosition_sign`: `∂_t u = v`.
* `TauCeti.Probability.hasDerivWithinAt_telegraph_equation`: `∂_t v = c² E f''(x + X_t) - 2a v`.
* `TauCeti.Probability.hasDerivAt_deriv_integral_comp_telegraphPosition_sign`:
  `∂²_x u = E f''(x + X_t)`.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510, doi:10.1216/RMJ-1974-4-3-497.
* A. D. Kolesnik, *The explicit probability distribution of the sum of two telegraph processes*,
  Section 2, for the symmetric initial sign.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*}

/-- **The right derivative of a path.** On a nonexplosive path the position has the right
derivative `V_t` at every time `t`. -/
theorem hasDerivWithinAt_telegraphPosition (c : ℝ) (σ : Ω → ℝ) {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ telegraphPosition c σ T s ω) (telegraphVelocity c σ T t ω)
      (Ici t) t := by
  obtain ⟨h₁, h₂⟩ := (renewalCountNat_eq_iff hω).1 (rfl : renewalCountNat T t.toNNReal ω = _)
  have hev : (fun s ↦ telegraphVelocity c σ T s ω) =ᶠ[𝓝[>] t]
      fun _ ↦ telegraphVelocity c σ T t ω := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_real_toNNReal.tendsto t).eventually (gt_mem_nhds h₂))] with s hs hs'
    rw [telegraphVelocity_def, telegraphVelocity_def, (renewalCountNat_eq_iff hω).2
      ⟨h₁.trans (Real.toNNReal_le_toNNReal (mem_Ioi.1 hs).le), hs'⟩]
  simp only [telegraphPosition_def]
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_telegraphVelocity c σ T ω 0 t)
    (measurable_telegraphVelocity_apply c σ T ω).stronglyMeasurable.stronglyMeasurableAtFilter
    (tendsto_const_nhds.congr' hev.symm)

variable [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} {σ : Ω → ℝ}
  {f g : ℝ → ℝ}

/-- For a finite measure, measurable holding times and a continuous `g`, the function `g` of the
shifted telegraph position is integrable. -/
theorem integrable_comp_telegraphPosition [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
    (hg : Continuous g) (c x t : ℝ) :
    Integrable (fun ω ↦ g (x + telegraphPosition c (fun _ ↦ 1) T t ω)) P := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (|x| + |c| * |t|)).exists_bound_of_continuousOn
    hg.continuousOn
  refine .of_bound (hg.measurable.comp (measurable_const.add
    (measurable_telegraphPosition hT measurable_const t))).aestronglyMeasurable M
    (.of_forall fun ω ↦ hM _ (mem_closedBall_zero_iff.2 ?_))
  simpa using abs_add_telegraphPosition_le c (fun _ ↦ 1) T x t ω

/-- For a finite measure, measurable holding times and a continuous `g`, the product of the
velocity and the function `g` of the shifted telegraph position is integrable. -/
theorem integrable_telegraphVelocity_mul_comp [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
    (hg : Continuous g) (c x t : ℝ) :
    Integrable (fun ω ↦ telegraphVelocity c (fun _ ↦ 1) T t ω *
      g (x + telegraphPosition c (fun _ ↦ 1) T t ω)) P :=
  (integrable_comp_telegraphPosition hT hg c x t).bdd_mul
    (measurable_telegraphVelocity hT measurable_const t).aestronglyMeasurable
    (c := |c|) (.of_forall fun ω ↦ by simp)

/-- For measurable holding times and an almost everywhere measurable sign, the position at each time
is almost everywhere measurable. -/
theorem aemeasurable_telegraphPosition (hT : ∀ n, Measurable (T n)) (hσ : AEMeasurable σ P)
    (c t : ℝ) : AEMeasurable (telegraphPosition c σ T t) P :=
  ((hσ.const_mul c).mul (measurable_telegraphPosition hT measurable_const t).aemeasurable).congr
    (.of_forall fun ω ↦ (telegraphPosition_eq_mul c σ T t ω).symm)

/-! ### The time derivative for a constant sign -/

/-- For the constant sign `1`, the right derivative of `E f(x + X_s)` at `s = t` is
`E[V_t f′(x + X_t)]`. -/
private theorem hasDerivWithinAt_Ici_integral_comp [IsFiniteMeasure P]
    (hT : ∀ n, Measurable (T n)) (hω : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop)
    (hf : ContDiff ℝ 1 f) (c x t : ℝ) :
    HasDerivWithinAt (fun s ↦ ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P)
      (∫ ω, telegraphVelocity c (fun _ ↦ 1) T t ω *
        deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P) (Ici t) t := by
  set X := telegraphPosition c (fun _ ↦ 1) T
  have hint (s : ℝ) := integrable_comp_telegraphPosition (P := P) hT hf.continuous c x s
  -- `f′` is bounded by `M` where the position can be up to time `|t| + 1`.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ)
    (|x| + |c| * (|t| + 1))).exists_bound_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn
  have hX (s : ℝ) (hs : |s| ≤ |t| + 1) (ω : Ω) :
      x + X s ω ∈ Metric.closedBall (0 : ℝ) (|x| + |c| * (|t| + 1)) := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    refine (abs_add_telegraphPosition_le c (fun _ ↦ 1) T x s ω).trans ?_
    rw [mul_one]
    gcongr
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hslope (s : ℝ) : slope (fun s ↦ ∫ ω, f (x + X s ω) ∂P) t s =
      ∫ ω, slope (fun s ↦ f (x + X s ω)) t s ∂P := by
    simp only [slope_def_module]
    rw [integral_smul, integral_sub (hint s) (hint t)]
  simp only [funext hslope]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * |c|)
    (.of_forall fun s ↦ ?_) ?_ (integrable_const _) ?_
  · simp only [slope_def_module]
    exact (((hint s).sub (hint t)).smul (s - t)⁻¹).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with s hs
    refine .of_forall fun ω ↦ ?_
    have hst : |s| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub s t
      rw [abs_of_pos (sub_pos.2 hs.1)] at this
      linarith [hs.2]
    have h₁ := (convex_closedBall (0 : ℝ) _).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hf.differentiable one_ne_zero y) hM (hX t (by linarith) ω) (hX s hst ω)
    have h₂ := abs_telegraphPosition_sub_le c (fun _ ↦ 1) T t s ω
    rw [add_sub_add_left_eq_sub, Real.norm_eq_abs (X s ω - X t ω)] at h₁
    rw [mul_one] at h₂
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hX t (by linarith) ω))
    rw [slope_def_field, norm_div, Real.norm_eq_abs (s - t),
      div_le_iff₀ (abs_pos.2 (sub_pos.2 hs.1).ne')]
    calc ‖f (x + X s ω) - f (x + X t ω)‖ ≤ M * |X s ω - X t ω| := h₁
      _ ≤ M * (|c| * |s - t|) := by gcongr
      _ = M * |c| * |s - t| := by ring
  · filter_upwards [hω] with ω hω
    have h := ((hf.differentiable one_ne_zero (x + X t ω)).hasDerivAt).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_telegraphPosition c (fun _ ↦ 1) hω t).const_add x)
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi,
      mul_comm] at h
    exact h

/-- **The two forms of the time derivative.** For the constant sign `1` and `t ≥ 0`, the expression
of Kac's first-order system for the time derivative of `E f(x + X_t)` is `E[V_t f′(x + X_t)]`. -/
theorem integral_telegraphVelocity_mul_deriv_comp (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hf : ContDiff ℝ 1 f) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, telegraphVelocity c (fun _ ↦ 1) T t ω *
        deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P =
      c * ∫ ω, deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
        a * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P -
          ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P) := by
  have := hindep.isProbabilityMeasure
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _
    (hasDerivWithinAt_Ici_integral_comp hT (ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw)
      hf c x t)
    ((hasDerivWithinAt_integral_comp_telegraphPosition hT hindep hlaw hf c x ht).mono
      (Ici_subset_Ici.2 ht))

/-! ### Mixtures over the initial sign -/

/-- Let the sign `σ = ±1` be independent of `Y`. Then the expectation of `H (σ, Y)` is the mixture
of the expectations of `H (1, Y)` and `H (-1, Y)` with the weights `P(σ = 1)` and `P(σ = -1)`. -/
private theorem integral_eq_add_of_sign {β : Type*} [MeasurableSpace β] {Y : Ω → β}
    (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσY : IndepFun σ Y P)
    {H : ℝ → β → ℝ} (hH : ∀ s, Measurable (H s)) (hint : ∀ s, Integrable (fun ω ↦ H s (Y ω)) P) :
    ∫ ω, H (σ ω) (Y ω) ∂P = P.real {ω | σ ω = 1} * ∫ ω, H 1 (Y ω) ∂P +
      P.real {ω | σ ω = -1} * ∫ ω, H (-1) (Y ω) ∂P := by
  have hind (s : ℝ) : Measurable (indicator {s} (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton s)
  have hterm (s : ℝ) : ∫ ω, indicator {s} (1 : ℝ → ℝ) (σ ω) * H s (Y ω) ∂P =
      P.real {ω | σ ω = s} * ∫ ω, H s (Y ω) ∂P := by
    refine (IndepFun.integral_fun_mul_eq_mul_integral (hσY.comp (hind s) (hH s))
      ((hind s).comp_aemeasurable hσm).aestronglyMeasurable (hint s).aestronglyMeasurable).trans ?_
    congr 1
    exact (integral_map hσm (hind s).aestronglyMeasurable).symm.trans <| by
      rw [integral_indicator_one (measurableSet_singleton s),
        map_measureReal_apply_of_aemeasurable hσm (measurableSet_singleton s)]
      rfl
  have hint' (s : ℝ) : Integrable (fun ω ↦ indicator {s} (1 : ℝ → ℝ) (σ ω) * H s (Y ω)) P :=
    (hint s).bdd_mul ((hind s).comp_aemeasurable hσm).aestronglyMeasurable (c := 1)
      (.of_forall fun ω ↦ by by_cases h : σ ω = s <;> simp [h])
  rw [← hterm, ← hterm, ← integral_add (hint' 1) (hint' (-1))]
  refine integral_congr_ae ?_
  filter_upwards [hσ] with ω hω
  rcases hω with h | h <;> norm_num [h]

variable (hT : ∀ n, Measurable (T n)) (hσm : AEMeasurable σ P)
  (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσT : IndepFun σ (fun ω n ↦ T n ω) P)

include hT hσm hσ hσT

/-- For an independent initial sign, the expectation of a continuous function of the position is the
mixture of the expectations for the constant sign `1` at the speeds `c` and `-c`. -/
theorem integral_comp_telegraphPosition_eq_add [IsFiniteMeasure P] (hg : Continuous g)
    (c x t : ℝ) :
    ∫ ω, g (x + telegraphPosition c σ T t ω) ∂P =
      P.real {ω | σ ω = 1} * ∫ ω, g (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
        P.real {ω | σ ω = -1} * ∫ ω, g (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P := by
  have h := integral_eq_add_of_sign hσm hσ hσT (H := fun s w ↦
    g (x + telegraphPosition (c * s) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t w))
    (fun s ↦ hg.measurable.comp (measurable_const.add
      (measurable_telegraphPosition measurable_pi_apply measurable_const t))) fun s ↦ by
      simpa only [← telegraphPosition_comp _ _ _ fun ω n ↦ T n ω] using
        integrable_comp_telegraphPosition hT hg (c * s) x t
  simp only [← telegraphPosition_comp _ _ _ fun ω n ↦ T n ω, mul_one, mul_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only []
  rw [telegraphPosition_eq_mul c σ, telegraphPosition_eq_mul (c * σ ω)]
  simp

/-- For an independent initial sign, the expectation of the velocity times a continuous function of
the position is the mixture of the expectations for the constant sign `1` at the speeds `c` and
`-c`. -/
theorem integral_telegraphVelocity_mul_comp_eq_add [IsFiniteMeasure P] (hg : Continuous g)
    (c x t : ℝ) :
    ∫ ω, telegraphVelocity c σ T t ω * g (x + telegraphPosition c σ T t ω) ∂P =
      P.real {ω | σ ω = 1} * ∫ ω, telegraphVelocity c (fun _ ↦ 1) T t ω *
          g (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
        P.real {ω | σ ω = -1} * ∫ ω, telegraphVelocity (-c) (fun _ ↦ 1) T t ω *
          g (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P := by
  have h := integral_eq_add_of_sign hσm hσ hσT (H := fun s w ↦
    telegraphVelocity (c * s) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t w *
      g (x + telegraphPosition (c * s) (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t w))
    (fun s ↦ (measurable_telegraphVelocity measurable_pi_apply measurable_const t).mul
      (hg.measurable.comp (measurable_const.add
        (measurable_telegraphPosition measurable_pi_apply measurable_const t)))) fun s ↦ by
      simpa only [← telegraphPosition_comp _ _ _ fun ω n ↦ T n ω,
        ← telegraphVelocity_comp _ _ _ fun ω n ↦ T n ω] using
        integrable_telegraphVelocity_mul_comp hT hg (c * s) x t
  simp only [← telegraphPosition_comp _ _ _ fun ω n ↦ T n ω,
    ← telegraphVelocity_comp _ _ _ fun ω n ↦ T n ω, mul_one, mul_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only []
  rw [telegraphPosition_eq_mul c σ, telegraphPosition_eq_mul (c * σ ω),
    telegraphVelocity_eq_mul c σ, telegraphVelocity_eq_mul (c * σ ω)]
  simp

/-! ### The telegraph equation -/

/-- For a twice continuously differentiable `f` and an independent initial sign, the second space
derivative of `E f(x + X_t)` is `E f''(x + X_t)`. -/
theorem hasDerivAt_deriv_integral_comp_telegraphPosition_sign [IsFiniteMeasure P]
    (hf : ContDiff ℝ 2 f) (c t x : ℝ) :
    HasDerivAt (deriv fun y ↦ ∫ ω, f (y + telegraphPosition c σ T t ω) ∂P)
      (∫ ω, deriv (deriv f) (x + telegraphPosition c σ T t ω) ∂P) x := by
  have h (v y : ℝ) := hasDerivAt_integral_comp_add_telegraphPosition (P := P) hT hf.of_succ v t y
  simp only [integral_comp_telegraphPosition_eq_add hT hσm hσ hσT hf.continuous]
  rw [integral_comp_telegraphPosition_eq_add hT hσm hσ hσT (hf.deriv'.continuous_deriv le_rfl),
    deriv_eq fun y ↦ ((h c y).const_mul _).fun_add ((h (-c) y).const_mul _)]
  exact ((hasDerivAt_integral_comp_add_telegraphPosition hT hf.deriv' c t x).const_mul _).fun_add
    ((hasDerivAt_integral_comp_add_telegraphPosition hT hf.deriv' (-c) t x).const_mul _)

variable (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)

include hindep hlaw

/-- **The first time derivative.** For independent exponential holding times, an independent initial
sign and a continuously differentiable `f`, the time derivative of `E f(x + X_s)` at `t ≥ 0` is
`E[V_t f′(x + X_t)]`, from the right at zero. -/
theorem hasDerivWithinAt_integral_comp_telegraphPosition_sign (hf : ContDiff ℝ 1 f) (c x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, f (x + telegraphPosition c σ T s ω) ∂P)
      (∫ ω, telegraphVelocity c σ T t ω * deriv f (x + telegraphPosition c σ T t ω) ∂P)
      (Ici 0) t := by
  have := hindep.isProbabilityMeasure
  have h (v : ℝ) := (hasDerivWithinAt_integral_comp_telegraphPosition hT hindep hlaw hf v x
    ht).congr_deriv (integral_telegraphVelocity_mul_deriv_comp hT hindep hlaw hf v x ht).symm
  simp only [integral_comp_telegraphPosition_eq_add hT hσm hσ hσT hf.continuous]
  rw [integral_telegraphVelocity_mul_comp_eq_add hT hσm hσ hσT (hf.continuous_deriv le_rfl)]
  exact ((h c).const_mul _).fun_add ((h (-c)).const_mul _)

/-- **Kac's telegraph equation for a random initial direction.** Let the holding times be
independent with exponential law of rate `a`, let the initial sign `σ = ±1` be independent of them,
and let `f` be twice continuously differentiable. Then `v(t, x) = E[V_t f′(x + X_t)]`, which is the
time derivative of `u(t, x) = E f(x + X_t)`, has at `t ≥ 0` the time derivative
`c² E f''(x + X_t) - 2a v(t, x)`, from the right at zero. -/
theorem hasDerivWithinAt_telegraph_equation (hf : ContDiff ℝ 2 f) (c x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, telegraphVelocity c σ T s ω * deriv f (x + telegraphPosition c σ T s ω) ∂P)
      (c ^ 2 * ∫ ω, deriv (deriv f) (x + telegraphPosition c σ T t ω) ∂P -
        2 * a * ∫ ω, telegraphVelocity c σ T t ω * deriv f (x + telegraphPosition c σ T t ω) ∂P)
      (Ici 0) t := by
  have := hindep.isProbabilityMeasure
  have hv (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :=
    integral_telegraphVelocity_mul_deriv_comp hT hindep hlaw hf.of_succ v x hs
  have h (v : ℝ) := (hasDerivWithinAt_telegraph_equation_one hT hindep hlaw hf v x ht).congr
    (fun s hs ↦ hv v hs) (hv v ht)
  simp only [integral_telegraphVelocity_mul_comp_eq_add hT hσm hσ hσT
    (hf.of_succ.continuous_deriv le_rfl)]
  rw [integral_comp_telegraphPosition_eq_add hT hσm hσ hσT (hf.deriv'.continuous_deriv le_rfl)]
  refine (((h c).const_mul _).fun_add ((h (-c)).const_mul _)).congr_deriv ?_
  rw [hv c ht, hv (-c) ht]
  ring

end TauCeti.Probability
