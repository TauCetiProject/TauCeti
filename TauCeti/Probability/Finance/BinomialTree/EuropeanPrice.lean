/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.BinomialTree.LogReturn
public import TauCeti.Probability.Finance.BlackScholes.Basic

/-!
# European prices in the Cox-Ross-Rubinstein tree and their Black–Scholes limit

The tree price `TauCeti.Finance.crrEuropeanPrice` of the claim paying `h (S_N)` at `T` is the
discounted mean `exp (-r T) E[h (S_N)]` under the path measure with the risk-neutral weight. As the
tree is refined, the tree prices converge to the Black–Scholes prices. For a payoff continuous and
bounded on `(0, ∞)`, such as that of a put, this is the convergence in law of the log-return. The
payoff of a call is unbounded, and put–call parity in the tree reduces it to the put.

## Main statements

* `TauCeti.Finance.crrEuropeanPrice_call_sub_put`: put–call parity `C - P = s - K exp (-r T)` in the
  tree, when its two returns differ and its risk-neutral weight lies in `[0, 1]`.
* `TauCeti.Finance.tendsto_crrEuropeanPrice`: for `s ≥ 0`, `σ ≠ 0`, `T ≥ 0` and a payoff continuous
  and bounded on `(0, ∞)`, the tree prices converge to the risk-neutral price.
* `TauCeti.Finance.tendsto_crrEuropeanPrice_put`, `TauCeti.Finance.tendsto_crrEuropeanPrice_call`:
  the limits for the put and the call, in closed form, for `s, σ, K, T > 0`.

## References

* N. H. Bingham, *M345F22 Mathematical Finance*, lecture notes, Imperial College London, 2016:
  Lecture 18, https://www.ma.imperial.ac.uk/~bin06/M3A22/2016/m3a22l18.pdf, pp. 1-2: the limit of
  the call price, and formula (∗) on p. 1 for a general payoff, by analogy with the call. Here the
  payoff is assumed continuous and bounded on `(0, ∞)`, and the call is reduced to the put.
* J. C. Cox, S. A. Ross and M. Rubinstein, Option pricing: a simplified approach, *Journal of
  Financial Economics* 7 (1979), no. 3, 229-263.
* R. Coelho, *formal-mathfin*, https://github.com/formal-applied-math/formal-mathfin: an earlier
  Lean formalization of the limit of the call, also by the put and parity, not used here:
  `MathFin.binomialPrice_call_tendsto_bs_closed` in `MathFin/Models/Binomial/CRRClosedForm.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.BlackScholes

namespace TauCeti.Finance

/-- The price at time `0`, from the spot `s`, of the European claim paying `h (S_N)` at `T` in the
Cox-Ross-Rubinstein tree with `N` periods over `[0, T]`: the mean of `exp (-r T) h (S_N)` under the
path measure with the risk-neutral weight. The path measure is a probability measure when that
weight lies in `[0, 1]`. -/
noncomputable def crrEuropeanPrice (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-r * T) * ∫ ω, h (Real.exp (r * T) *
    crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)
      ∂crrMeasure N (crrRiskNeutralProb r σ T N)

/-- Unfolds `crrEuropeanPrice`. -/
theorem crrEuropeanPrice_def (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ T N = Real.exp (-r * T) * ∫ ω, h (Real.exp (r * T) *
      crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)
        ∂crrMeasure N (crrRiskNeutralProb r σ T N) := (rfl)

/-- The tree price in terms of the log-return: the terminal price is `s exp (crrLogReturn)`. -/
theorem crrEuropeanPrice_eq_integral_exp (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ T N = Real.exp (-r * T) *
      ∫ ω, h (s * Real.exp (crrLogReturn r σ T N ω))
        ∂crrMeasure N (crrRiskNeutralProb r σ T N) := by
  simp only [crrEuropeanPrice_def, exp_crrLogReturn, mul_left_comm s,
    ← crrPrice_eq_mul_crrPrice_one s]

/-- The price in the tree with no periods, whose terminal price is `exp (r T) s`. -/
@[simp]
theorem crrEuropeanPrice_zero (h : ℝ → ℝ) (s r σ T : ℝ) :
    crrEuropeanPrice h s r σ T 0 = Real.exp (-r * T) * h (Real.exp (r * T) * s) := by
  simp [crrEuropeanPrice_def, crrMeasure_def]

/-- Over the horizon `T = 0` the tree price of a payoff is its value at the spot. -/
@[simp]
theorem crrEuropeanPrice_horizon_zero (h : ℝ → ℝ) (s r σ : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ 0 N = h s := by
  have := isProbabilityMeasure_crrMeasure (T := N) le_rfl zero_le_one
  simp [crrEuropeanPrice_eq_integral_exp, crrRiskNeutralProb_def, crrDownReturn_def]

variable {s r σ K T : ℝ}

/-- **Put–call parity in the tree.** When the two returns of the refined tree differ and its
risk-neutral weight lies in `[0, 1]`, the price of the call minus the price of the put with the
same strike `K` is `s - K exp (-r T)`. -/
theorem crrEuropeanPrice_call_sub_put {N : ℕ} (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N)
    (hq : crrRiskNeutralProb r σ T N ∈ Set.Icc 0 1) (s K : ℝ) :
    crrEuropeanPrice (fun x ↦ (x - K)⁺) s r σ T N - crrEuropeanPrice (fun x ↦ (K - x)⁺) s r σ T N =
      s - K * Real.exp (-r * T) := by
  have := isProbabilityMeasure_crrMeasure (T := N) hq.1 hq.2
  have hparity (x : ℝ) : (x - K)⁺ - (K - x)⁺ = x - K := by
    rw [← neg_sub x K, posPart_neg, posPart_sub_negPart]
  rw [crrEuropeanPrice_def, crrEuropeanPrice_def, ← mul_sub, ← integral_sub .of_finite .of_finite]
  simp only [hparity]
  rw [integral_sub .of_finite .of_finite, integral_const_mul,
    integral_crrPrice_crrRiskNeutralProb h hq, integral_const, probReal_univ, one_smul]
  have hexp : Real.exp (-r * T) * Real.exp (r * T) = 1 := by rw [← Real.exp_add]; simp
  linear_combination s * hexp

/-- **Tree prices converge to Black–Scholes prices.** Let `h` be continuous on `(0, ∞)` with
`|h x| ≤ C` for all `x > 0`, and let `s ≥ 0`, `σ ≠ 0` and `T ≥ 0`. As the number of periods tends to
infinity, the tree prices of the claim paying `h (S_N)` at `T` converge to its risk-neutral
Black–Scholes price. -/
theorem tendsto_crrEuropeanPrice {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioi 0)) {C : ℝ}
    (hC : ∀ x, 0 < x → |h x| ≤ C) (hs : 0 ≤ s) (hσ : σ ≠ 0) (hT : 0 ≤ T) :
    Tendsto (crrEuropeanPrice h s r σ T) atTop (𝓝 (riskNeutralPrice h s r σ T)) := by
  obtain ⟨g, hg⟩ : ∃ g : BoundedContinuousFunction ℝ ℝ, ∀ y, g y = h (s * Real.exp y) := by
    rcases hs.eq_or_lt with rfl | hs
    · exact ⟨.const ℝ (h 0), fun y ↦ by simp⟩
    · have hpos (y : ℝ) : 0 < s * Real.exp y := by positivity
      exact ⟨.ofNormedAddCommGroup _ (hh.comp_continuous (by fun_prop) hpos) C
        fun y ↦ hC _ (hpos y), fun _ ↦ by simp⟩
  have hlim := (tendsto_integral_crrLogReturn (r := r) hσ hT g).const_mul (Real.exp (-r * T))
  simp only [hg] at hlim
  rw [riskNeutralPrice_eq_integral_exp]
  exact hlim.congr fun N ↦ (crrEuropeanPrice_eq_integral_exp h s r σ T N).symm

/-- For `s, σ, K, T > 0`, the tree prices of the put with strike `K` converge to its Black–Scholes
price `K exp (-r T) Φ(-d₋) - s Φ(-d₊)`. -/
theorem tendsto_crrEuropeanPrice_put (hs : 0 < s) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (crrEuropeanPrice (fun x ↦ (K - x)⁺) s r σ T) atTop (𝓝 (putPrice s r σ K T)) := by
  rw [← riskNeutralPrice_put hs hσ hK hT]
  refine tendsto_crrEuropeanPrice (by fun_prop) (C := K) (fun x hx ↦ ?_) hs.le hσ.ne' hT.le
  rw [abs_of_nonneg (posPart_nonneg _), posPart_def]
  exact sup_le (by linarith) hK.le

/-- **The Cox-Ross-Rubinstein call prices converge to the Black–Scholes formula.** For
`s, σ, K, T > 0`, the tree prices of the call with strike `K` converge to
`s Φ(d₊) - K exp (-r T) Φ(d₋)`. -/
theorem tendsto_crrEuropeanPrice_call (hs : 0 < s) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (crrEuropeanPrice (fun x ↦ (x - K)⁺) s r σ T) atTop (𝓝 (callPrice s r σ K T)) := by
  rw [sub_eq_iff_eq_add'.1 (callPrice_sub_putPrice s r σ K T)]
  refine ((tendsto_crrEuropeanPrice_put hs hσ hK hT).add_const _).congr' ?_
  filter_upwards [eventually_crrRiskNeutralProb_mem_Ioo (r := r) hσ.ne' hT,
    eventually_gt_atTop 0] with N hq hN
  have hne : crrUpReturn r σ T N ≠ crrDownReturn r σ T N :=
    (crrDownReturn_lt_crrUpReturn_iff.2 (by positivity)).ne'
  rw [← crrEuropeanPrice_call_sub_put hne (Set.Ioo_subset_Icc_self hq) s K, add_sub_cancel]

/-! ### Examples -/

/-- In the tree with `σ = log 2`, `T = N = 2`, `r = log (5 / 4)` and `s = K = 1`, the terminal
prices `4, 1, 1, 1 / 4` have the mass `1 / 4` each. The call price is `(16 / 25) (3 / 4) = 12 / 25`
and the put price is `(16 / 25) (3 / 16) = 3 / 25`. -/
example : crrEuropeanPrice (fun x ↦ (x - 1)⁺) 1 (Real.log (5 / 4)) (Real.log 2) 2 2 = 12 / 25 ∧
    crrEuropeanPrice (fun x ↦ (1 - x)⁺) 1 (Real.log (5 / 4)) (Real.log 2) 2 2 = 3 / 25 := by
  have hB : Real.exp (Real.log (5 / 4) * 2) = 25 / 16 := by
    norm_num [mul_two, Real.exp_add, Real.exp_log]
  have hq : crrRiskNeutralProb (Real.log (5 / 4)) (Real.log 2) 2 2 = 1 / 2 := by
    norm_num [crrRiskNeutralProb_eq, Real.exp_neg, Real.exp_log]
  have := isProbabilityMeasure_crrMeasure (T := 2) (q := 1 / 2) (by norm_num) (by norm_num)
  constructor <;>
  · rw [crrEuropeanPrice_eq_integral_exp, hq, neg_mul, Real.exp_neg, hB,
      integral_fintype .of_finite, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    norm_num [measureReal_def, crrLogReturn_eq_sum, Fin.prod_univ_two, Real.exp_add, Real.exp_neg,
      Real.exp_log, posPart_def]

/-- At `T = 0` the tree prices the call at its payoff `(s - K)⁺`, while the closed form evaluates to
`(s - K) / 2`. So `T > 0` is needed in the limit of the call. -/
example (N : ℕ) : crrEuropeanPrice (fun x ↦ (x - 1)⁺) 2 0 1 0 N = 1 ∧
    callPrice 2 0 1 1 0 = 1 / 2 := by
  norm_num [callPrice_of_mul_sqrt_eq_zero, posPart_def]

end TauCeti.Finance
