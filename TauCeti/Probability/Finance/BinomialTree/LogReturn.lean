/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Finance.BinomialTree.RiskNeutralProb
public import TauCeti.Probability.Finance.DiscreteTime.CoxRossRubinstein
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The log-return of the refined Cox-Ross-Rubinstein tree

The Cox-Ross-Rubinstein tree with `N` periods over `[0, T]` has the gross moves `exp (± x)` of the
stock, `x = σ √(T / N)`, and the bank factor `exp (r T / N)` per period. For `N ≠ 0` its log-return
`log (S_N / S_0)` is a sum of `N` steps `± x`, independent under the path measure with weight
`p ∈ [0, 1]`. For `σ ≠ 0` and `T ≥ 0` the risk-neutral weights lie in `[0, 1]` for `N` large, and
the means of bounded continuous functions of the log-return converge to those under a Gaussian law.

## Main statements

* `TauCeti.Finance.crrLogReturn_eq`: for `N ≠ 0`, the log-return `TauCeti.Finance.crrLogReturn` is
  `x (2 k - N)` on a path with `k` up moves.
* `TauCeti.Finance.integral_crrLogReturn`, `TauCeti.Finance.variance_crrLogReturn`,
  `TauCeti.Finance.charFun_map_crrLogReturn`: its mean, variance and characteristic function, for
  `0 ≤ p ≤ 1`, and for `N ≠ 0` in the first and the last.
* `TauCeti.Finance.tendsto_integral_crrLogReturn`: for `σ ≠ 0` and `T ≥ 0`, the convergence in law
  to the Gaussian law with mean `(r - σ² / 2) T` and variance `σ² T`.

## References

* N. H. Bingham, *M345F22 Mathematical Finance*, lecture notes, Imperial College London, 2016:
  Lecture 17, https://www.ma.imperial.ac.uk/~bin06/M3A22/2016/m3a22l17.pdf, Lemma, p. 2, and
  Lecture 18, https://www.ma.imperial.ac.uk/~bin06/M3A22/2016/m3a22l18.pdf, p. 1. The Lemma needs in
  addition a condition such as Lindeberg's; here the limit of the characteristic functions is
  computed directly. Bingham's bank factor per period is `1 + r T / N`, here it is `exp (r T / N)`.
* J. C. Cox, S. A. Ross and M. Rubinstein, Option pricing: a simplified approach, *Journal of
  Financial Economics* 7 (1979), no. 3, 229-263.
* R. Coelho, *formal-mathfin*, https://github.com/formal-applied-math/formal-mathfin: an earlier
  Lean formalization of the limit in law, also by characteristic functions, in
  `MathFin/Models/Binomial/CRRCharFun.lean` (`MathFin.crr_charFun_pow_tendsto`); not used here.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti.Finance

/-- The log-return `log (S_N / S_0)` of the Cox-Ross-Rubinstein tree with `N` periods over
`[0, T]`, as a function of the path: the logarithm of `exp (r T)` times the discounted terminal
price of the tree started at `1`. -/
noncomputable def crrLogReturn (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) : ℝ :=
  Real.log (Real.exp (r * T) *
    crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)

/-- Unfolds `crrLogReturn`. -/
theorem crrLogReturn_def (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω = Real.log (Real.exp (r * T) *
      crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0) := (rfl)

/-- The log-return of the tree with no periods is `r T`, that of the bank account. -/
@[simp]
theorem crrLogReturn_zero (r σ T : ℝ) (ω : Fin 0 → Bool) : crrLogReturn r σ T 0 ω = r * T := by
  rw [crrLogReturn_def, crrPrice_zero, mul_one, Real.log_exp]

/-- Over the horizon `T = 0` the log-return is `0`. -/
@[simp]
theorem crrLogReturn_horizon_zero (r σ : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrLogReturn r σ 0 N ω = 0 := by
  simp [crrLogReturn_def, crrPrice_of_le, crrDownReturn_def, crrUpReturn_def]

/-- The discounted terminal price of the tree started at `1`, as an exponential. -/
private lemma crrPrice_one_eq_exp (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 =
      Real.exp (∑ k, ((if ω k then σ * √(T / N) else -(σ * √(T / N))) - r * T / N)) := by
  rw [crrPrice_of_le _ _ _ le_rfl, one_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [crrUpReturn_def, crrDownReturn_def]

/-- The exponential of the log-return is the undiscounted terminal price from the spot `1`. -/
theorem exp_crrLogReturn (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    Real.exp (crrLogReturn r σ T N ω) = Real.exp (r * T) *
      crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 := by
  rw [crrLogReturn_def, crrPrice_one_eq_exp, Real.exp_log (by positivity)]

variable {r σ T p : ℝ} {N : ℕ}

/-- For `N ≠ 0`, the log-return is the sum over the periods of `σ √(T / N)` for an up move and
`-σ √(T / N)` for a down move. -/
theorem crrLogReturn_eq_sum (hN : N ≠ 0) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω = ∑ k, if ω k then σ * √(T / N) else -(σ * √(T / N)) := by
  have hconst : ∑ _ : Fin N, r * T / N = r * T := by simp [mul_div_cancel₀, hN]
  rw [crrLogReturn_def, crrPrice_one_eq_exp, ← Real.exp_add, Real.log_exp, Finset.sum_sub_distrib]
  linear_combination -hconst

/-- For `N ≠ 0`, the log-return of a path with `k` up moves is `σ √(T / N) (2 k - N)`. -/
theorem crrLogReturn_eq (hN : N ≠ 0) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω =
      σ * √(T / N) * (2 * (Finset.univ.filter fun k ↦ ω k = true).card - N) := by
  have hstep (k : Fin N) : (if ω k then σ * √(T / N) else -(σ * √(T / N))) =
      σ * √(T / N) * (2 * (if ω k = true then 1 else 0) - 1) := by
    split_ifs <;> ring
  simp only [crrLogReturn_eq_sum hN, hstep, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- For `N ≠ 0`, the log-return is `0` when `T ≤ 0` or `σ = 0`. -/
theorem crrLogReturn_eq_zero (hN : N ≠ 0) (h : T ≤ 0 ∨ σ = 0) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω = 0 := by
  rw [crrLogReturn_eq hN, mul_eq_zero, mul_eq_zero, Real.sqrt_eq_zero']
  exact .inl (h.symm.imp_right (div_nonpos_of_nonpos_of_nonneg · N.cast_nonneg))

/-! ### The law of the log-return -/

/-- For `N ≠ 0` and `0 ≤ p ≤ 1`, the log-return has the mean `N x (2 p - 1)` under the path measure
with up-probability `p`, where `x = σ √(T / N)`. -/
theorem integral_crrLogReturn (hN : N ≠ 0) (hp : p ∈ Set.Icc 0 1) :
    ∫ ω, crrLogReturn r σ T N ω ∂crrMeasure N p = N * (σ * √(T / N)) * (2 * p - 1) := by
  simp only [crrLogReturn_eq_sum hN, crrMeasure_eq_pi hp]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  have hstep (k : Fin N) := integral_comp_eval (i := k)
    (μ := fun _ : Fin N ↦ bernoulliMeasure true false ⟨p, hp⟩)
    (f := fun y : Bool ↦ if y then σ * √(T / N) else -(σ * √(T / N))) .of_discrete
  simp only [hstep, integral_bernoulliMeasure, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- For `0 ≤ p ≤ 1`, the log-return has the variance `N x² · 4 p (1 - p)` under the path measure
with up-probability `p`, where `x = σ √(T / N)`. -/
theorem variance_crrLogReturn (hp : p ∈ Set.Icc 0 1) :
    Var[crrLogReturn r σ T N; crrMeasure N p] =
      N * (σ * √(T / N)) ^ 2 * (4 * p * (1 - p)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have := isProbabilityMeasure_crrMeasure (T := 0) hp.1 hp.2
    simp [funext (crrLogReturn_zero r σ T), ← covariance_self aemeasurable_const]
  have hsum : crrLogReturn r σ T N =
      ∑ k, fun ω : Fin N → Bool ↦ if ω k then σ * √(T / N) else -(σ * √(T / N)) :=
    funext fun ω ↦ by rw [crrLogReturn_eq_sum hN, Finset.sum_apply]
  rw [hsum, crrMeasure_eq_pi hp]
  refine (variance_sum_pi (X := fun (_ : Fin N) (y : Bool) ↦
    if y then σ * √(T / N) else -(σ * √(T / N))) fun _ ↦ .of_discrete).trans ?_
  simp only [Probability.variance_bernoulliMeasure, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- For `N ≠ 0` and `0 ≤ p ≤ 1`, the characteristic function of the log-return under the path
measure with up-probability `p` is `(cos (t x) + (2 p - 1) sin (t x) i) ^ N`, where
`x = σ √(T / N)`. -/
theorem charFun_map_crrLogReturn (hN : N ≠ 0) (hp : p ∈ Set.Icc 0 1) (t : ℝ) :
    charFun ((crrMeasure N p).map (crrLogReturn r σ T N)) t =
      (Real.cos (t * (σ * √(T / N))) +
        (2 * p - 1) * Real.sin (t * (σ * √(T / N))) * Complex.I) ^ N := by
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp only [crrLogReturn_eq_sum hN, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
    Complex.exp_sum, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  rw [integral_prod_crrMeasure hp fun _ y ↦
    ((Real.cos (t * if y then σ * √(T / N) else -(σ * √(T / N))) : ℝ) : ℂ) +
      (Real.sin (t * if y then σ * √(T / N) else -(σ * √(T / N))) : ℝ) * Complex.I]
  simp only [ite_true, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_fin, mul_neg,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.coe_algebraMap]
  ring

/-- When the two returns of the refined tree differ and its risk-neutral weight lies in `[0, 1]`,
the discounted price has the mean `S₀` at every time under the path measure with that weight. -/
theorem integral_crrPrice_crrRiskNeutralProb (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N)
    (hq : crrRiskNeutralProb r σ T N ∈ Set.Icc 0 1) (S₀ : ℝ) (t : ℕ) (i : Fin 1) :
    ∫ ω, crrPrice N S₀ (crrDownReturn r σ T N) (crrUpReturn r σ T N) t ω i
      ∂crrMeasure N (crrRiskNeutralProb r σ T N) = S₀ := by
  rw [integral_crrPrice hq, crrRiskNeutralProb_mul_one_add_add_one_sub_mul h, one_pow, mul_one]

/-! ### Convergence in law -/

/-- For `σ ≠ 0` and `T ≥ 0`, the log-returns' characteristic functions tend to the Gaussian one. -/
private lemma tendsto_cos_add_sin_pow (hσ : σ ≠ 0) (hT : 0 ≤ T) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ((Real.cos (t * (σ * √(T / N))) : ℂ) +
        (2 * crrRiskNeutralProb r σ T N - 1) * Real.sin (t * (σ * √(T / N))) * Complex.I) ^ N)
      atTop (𝓝 (charFun (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) t)) := by
  have hx : Tendsto (fun N : ℕ ↦ σ * √(T / N)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat T).sqrt).const_mul σ
  have hsinc (c : ℝ) : Tendsto (fun N : ℕ ↦ Real.sinc (c * (σ * √(T / N)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto _).comp (hx.const_mul c)
  -- `N (cos (t x) - 1) = -(N x²) (t² / 2) sinc (t x / 2) ²`, and `N x² = σ² T`.
  have hcos : Tendsto (fun N : ℕ ↦ N * (Real.cos (t * (σ * √(T / N))) - 1)) atTop
      (𝓝 (-(σ ^ 2 * T * t ^ 2 / 2) * 1 ^ 2)) := by
    refine (((hsinc (t / 2)).pow 2).const_mul _).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hhalf := Real.one_sub_cos_eq_sq_div_two_mul_sinc_sq (t * (σ * √(T / N)))
    rw [mul_div_right_comm] at hhalf
    rw [← Real.mul_sq_mul_sqrt_div (div_nonneg hT N.cast_nonneg) (Nat.cast_ne_zero.2 hN) σ]
    linear_combination N * hhalf
  -- `N (2 q - 1) sin (t x) = N x (2 q - 1) t sinc (t x)`.
  have hsin : Tendsto (fun N : ℕ ↦
      N * ((2 * crrRiskNeutralProb r σ T N - 1) * Real.sin (t * (σ * √(T / N))))) atTop
      (𝓝 (t * ((r - σ ^ 2 / 2) * T) * 1)) := by
    refine (((tendsto_mul_two_mul_crrRiskNeutralProb_sub_one hσ hT).const_mul t).mul
      (hsinc t)).congr fun N ↦ ?_
    rw [← Real.mul_sinc (t * (σ * √(T / N)))]
    ring
  have hexp := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun N : ℕ ↦ ((Real.cos (t * (σ * √(T / N))) - 1 : ℝ) : ℂ) +
      ((2 * crrRiskNeutralProb r σ T N - 1) * Real.sin (t * (σ * √(T / N))) : ℝ) * Complex.I)
    ((hcos.ofReal.add (hsin.ofReal.mul_const Complex.I)).congr fun N ↦ by push_cast; ring)
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  refine (hexp.congr fun N ↦ by push_cast; ring).trans_eq (congrArg (𝓝 <| Complex.exp ·) ?_)
  push_cast
  ring

/-- **The log-return of the tree converges in law to a Gaussian law.** For `σ ≠ 0` and `T ≥ 0`, the
means of every bounded continuous function of the log-return, under the path measures with the
risk-neutral weights, converge to its mean under the Gaussian law with mean `(r - σ² / 2) T` and
variance `σ² T`, as the number of periods tends to infinity. -/
theorem tendsto_integral_crrLogReturn (hσ : σ ≠ 0) (hT : 0 ≤ T) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, f (crrLogReturn r σ T N ω)
        ∂crrMeasure N (crrRiskNeutralProb r σ T N))
      atTop (𝓝 (∫ x, f x ∂gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal)) := by
  -- The weights clamped to `[0, 1]` give probability measures and are the weights for large `N`.
  let p (N : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one (crrRiskNeutralProb r σ T N)
  have hp : ∀ᶠ N : ℕ in atTop, (p N : ℝ) = crrRiskNeutralProb r σ T N := by
    rcases hT.eq_or_lt with rfl | hT
    · simp [p, crrRiskNeutralProb_def, crrDownReturn_def]
    · filter_upwards [eventually_crrRiskNeutralProb_mem_Ioo hσ hT] with N hN
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hN))
  have (N : ℕ) : IsProbabilityMeasure (crrMeasure N (p N)) :=
    isProbabilityMeasure_crrMeasure (unitInterval.nonneg _) (unitInterval.le_one _)
  have hlaw : TendstoInDistribution (fun N : ℕ ↦ crrLogReturn r σ T N) atTop (fun x ↦ x)
      (fun N ↦ crrMeasure N (p N))
      (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal) := by
    refine .of_tendsto_charFun (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id'
      fun t ↦ ?_
    rw [Measure.map_id']
    refine (tendsto_cos_add_sin_pow hσ hT t).congr' ?_
    filter_upwards [hp, eventually_ne_atTop 0] with N hpN hN
    rw [charFun_map_crrLogReturn hN (p N).property, hpN]
  refine ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hlaw.forall_aemeasurable
    hlaw.aemeasurable_limit).1 hlaw f).congr' ?_
  filter_upwards [hp] with N hpN using by rw [hpN]

/-! ### Examples -/

/-- With `σ = log 2`, `T = N = 2` and `r = 0`, the log-return is `2 log 2` after two up moves, `0`
after an up move and a down move, and `-2 log 2` after two down moves. -/
example : crrLogReturn 0 (Real.log 2) 2 2 ![true, true] = 2 * Real.log 2 ∧
    crrLogReturn 0 (Real.log 2) 2 2 ![true, false] = 0 ∧
    crrLogReturn 0 (Real.log 2) 2 2 ![false, false] = -2 * Real.log 2 := by
  simp [crrLogReturn_eq_sum two_ne_zero, two_mul, ← sub_eq_add_neg]

/-- For the same tree the risk-neutral weight is `1 / 3`, and under the path measure with this
weight the log-return has the mean `-(2 / 3) log 2` and the variance `(16 / 9) (log 2)²`. -/
example : crrRiskNeutralProb 0 (Real.log 2) 2 2 = 1 / 3 ∧
    ∫ ω, crrLogReturn 0 (Real.log 2) 2 2 ω ∂crrMeasure 2 (1 / 3) = -(2 / 3) * Real.log 2 ∧
    Var[crrLogReturn 0 (Real.log 2) 2 2; crrMeasure 2 (1 / 3)] = 16 / 9 * Real.log 2 ^ 2 := by
  rw [integral_crrLogReturn two_ne_zero (by norm_num), variance_crrLogReturn (by norm_num),
    Nat.cast_ofNat, div_self two_ne_zero, Real.sqrt_one]
  refine ⟨?_, by ring, by ring⟩
  norm_num [crrRiskNeutralProb_eq, Real.exp_neg, Real.exp_log]

end TauCeti.Finance
