/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MeanInequalities.LogMean
public import TauCeti.Probability.MarkovChain.LogSobolev.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.ExpNegHyperbola
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
import TauCeti.MeasureTheory.Measure.Bool.Basic
import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.Probability.Moments.Variance

/-!
# The logarithmic Sobolev constant on two points

The two-point constant `c(p)` is `(1 - 2p) / log ((1 - p) / p)` for `p ≠ 1/2`, and `1/2`, its
limit, at `p = 1/2`; it is the logarithmic mean of `1 - p` and `p`. It is the logarithmic
Sobolev constant of the chain on two points that redraws from the law with masses `p` and `1 - p`
at every step, whose Dirichlet form is the variance. For a law that is not a point mass, every
Dirichlet form on two points is a multiple of the variance, so the two-point constant determines
the logarithmic Sobolev constant of every kernel on `Bool`; for a point mass that constant is `0`.

## Main declarations

* `Real.twoPointConstant`: the two-point constant `c(p)`, with `c(1 - p) = c(p)`,
  `c(0) = c(1) = 0`, `c(1/2) = 1/2`, `0 ≤ c(p)` on `[0, 1]` and `0 < c(p) ≤ 1/2` for `0 < p < 1`;
  it is continuous on `(0, 1)` and monotone on `(0, 1/2]`, and `c(p) ≤ c(q)` for
  `0 ≤ p ≤ q ≤ 1 - p`.
* `Real.twoPointConstant_mul_entropy_le`: the two-point entropy inequality for `0 ≤ p ≤ 1` and two
  real values.
* `Real.twoPointConstant_eq_logMean`: `c(p)` is the logarithmic mean `TauCeti.logMean (1 - p) p`.
* `MeasureTheory.Measure.twoPointConstant_mul_entropy_sq_le_variance`: for a probability
  measure `π` on `Bool`, `c(π {false}) Ent_π(f²) ≤ Var_π(f)`.
* `ProbabilityTheory.Kernel.logSobolevConstant_bool`: the logarithmic Sobolev constant of every
  kernel on `Bool` is `(π₀ κ(false, true) + π₁ κ(true, false)) / (2 π₀ π₁) · c(π₀)`, where
  `π₀ = π {false}` and `π₁ = π {true}`.

## Implementation notes

The inequality `c(p) Ent_π(f²) ≤ Var_π(f)` is proved through the variational form of the
entropy. With `C = 1 / c(p)`, `q = 1 - p` and `h = log (f² / ‖f‖₂²)`, the entropy of `f²` is
`p f(false)² h(false) + q f(true)² h(true)`, and `p e^{h(false)} + q e^{h(true)} = 1`. Writing
`A = C q - h(false)` and `B = C p - h(true)`, the inequality reduces to `A, B > 0` and
`A B ≥ C² p q`, on the curve `e^{-A} + e^{-B} = e^{-C q} + e^{-C p}`. The pair `(C q, C p)`
satisfies `C q - C p = log (C q) - log (C p)`, and the least value of `e^{-A} + e^{-B}` on the
hyperbola `A B = C² p q` is attained there, by `Real.mul_le_mul_of_exp_neg_add_exp_neg_eq` from
`TauCeti.Analysis.SpecialFunctions.Hyperbolic.ExpNegHyperbola`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, Chapter 8,
  Example 28 (the chain that redraws from its law) and Example 29 (a two-state chain with its
  stationary law). The form for an arbitrary kernel and law is proved here.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750, to whom the value of the two-point constant is due.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Real

/-- The two-point constant `c(p) = (1 - 2p) / log ((1 - p) / p)`, with the value `1/2`, its
limit, at `p = 1/2`. For `0 < p < 1` it is the logarithmic Sobolev constant of the chain on two
points that redraws from the law with masses `p` and `1 - p`. -/
noncomputable def twoPointConstant (p : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / 2 else (1 - 2 * p) / log ((1 - p) / p)

/-- The two-point constant at `1/2` is `1/2`. -/
theorem twoPointConstant_half : twoPointConstant (1 / 2) = 1 / 2 := by
  simp [twoPointConstant]

/-- The two-point constant at `2⁻¹` is `2⁻¹`: `twoPointConstant_half` in the form `simp` sees,
since `simp` rewrites `1 / 2` to `2⁻¹`. -/
@[simp]
theorem twoPointConstant_inv_two : twoPointConstant 2⁻¹ = 2⁻¹ := by
  simpa using twoPointConstant_half

/-- The defining formula of the two-point constant away from `1/2`. -/
theorem twoPointConstant_of_ne {p : ℝ} (hp : p ≠ 1 / 2) :
    twoPointConstant p = (1 - 2 * p) / log ((1 - p) / p) := by
  rw [twoPointConstant, ite_eq_right hp]

/-- The two-point constant at `0` is `0`, by the junk values of division and of the logarithm. -/
@[simp]
theorem twoPointConstant_zero : twoPointConstant 0 = 0 := by
  simp [twoPointConstant]

/-- The two-point constant at `1` is `0`, by the junk values of division and of the logarithm. -/
@[simp]
theorem twoPointConstant_one : twoPointConstant 1 = 0 := by
  simp [twoPointConstant]

/-- The two-point constant `c(p)` is the logarithmic mean of `1 - p` and `p`, for every real
`p` (at `p = 0` and `p = 1` both sides are `0` by the junk values of division and of the
logarithm). -/
theorem twoPointConstant_eq_logMean (p : ℝ) : twoPointConstant p = TauCeti.logMean (1 - p) p := by
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · norm_num [twoPointConstant_half]
  have hne : 1 - p ≠ p := fun h => hp (by linarith)
  rw [twoPointConstant_of_ne hp, TauCeti.logMean_of_ne hne]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne (1 - p) 0 with hp1 | hp1
  · obtain rfl : p = 1 := by linarith
    simp
  rw [log_div hp1 hp0]
  ring

/-- The two-point constant is symmetric under `p ↦ 1 - p`. -/
@[simp]
theorem twoPointConstant_one_sub (p : ℝ) : twoPointConstant (1 - p) = twoPointConstant p := by
  rw [twoPointConstant_eq_logMean, twoPointConstant_eq_logMean, sub_sub_cancel,
    TauCeti.logMean_comm]

/-- `log (1 + x) - log (1 - x)` at `x = 1 - 2p` is `log ((1 - p) / p)`. -/
private theorem log_one_add_sub_log_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    log (1 + (1 - 2 * p)) - log (1 - (1 - 2 * p)) = log ((1 - p) / p) := by
  rw [← log_div (by linarith) (by linarith)]
  congr 1
  field_simp
  ring

/-- `log ((1 - p) / p) ≥ 2 (1 - 2p)` for `0 < p ≤ 1/2`, the first term of the series of
`log (1 + x) - log (1 - x)` at `x = 1 - 2p`. -/
private theorem two_mul_le_log_div {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    2 * (1 - 2 * p) ≤ log ((1 - p) / p) := by
  have hx : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hle := le_hasSum (hasSum_log_sub_log_of_abs_lt_one hx) 0 fun j _ => by
    have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  rw [log_one_add_sub_log_one_sub hp0 (by linarith)] at hle
  simpa using hle

/-- For `0 < p < 1/2`, `log ((1 - p) / p) / (1 - 2p)` is the sum of `2 x^{2k} / (2k + 1)` at
`x = 1 - 2p`. -/
private theorem hasSum_log_div_div {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    HasSum (fun k : ℕ => 2 * (1 / (2 * k + 1)) * (1 - 2 * p) ^ (2 * k))
      (log ((1 - p) / p) / (1 - 2 * p)) := by
  have hx : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := (hasSum_log_sub_log_of_abs_lt_one hx).div_const (1 - 2 * p)
  rw [log_one_add_sub_log_one_sub hp0 (by linarith)] at h
  convert h using 1
  funext k
  have : 1 - 2 * p ≠ 0 := by linarith
  rw [pow_succ]
  field_simp

/-- On `(0, 1)` the two-point constant is positive. -/
theorem twoPointConstant_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < twoPointConstant p := by
  rw [twoPointConstant_eq_logMean]
  exact TauCeti.logMean_pos (by linarith) hp0

/-- On `[0, 1]` the two-point constant is nonnegative. -/
theorem twoPointConstant_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ twoPointConstant p := by
  rcases hp0.lt_or_eq with hp0 | rfl
  · rcases hp1.lt_or_eq with hp1 | rfl
    · exact (twoPointConstant_pos hp0 hp1).le
    · simp
  · simp

/-- On `[0, 1]` the two-point constant is at most `1/2`. -/
theorem twoPointConstant_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPointConstant p ≤ 1 / 2 := by
  wlog hp : p ≤ 1 / 2 generalizing p
  · rw [← twoPointConstant_one_sub]
    exact this (by linarith) (by linarith) (by linarith)
  rcases hp0.lt_or_eq with hp0 | rfl
  · rcases hp.lt_or_eq with hp | rfl
    · have hlog := two_mul_le_log_div hp0 hp.le
      rw [twoPointConstant_of_ne hp.ne, div_le_iff₀ (by linarith)]
      linarith
    · exact twoPointConstant_half.le
  · norm_num

/-- The two-point constant is monotone on `(0, 1/2]`: `c(p) = 1 / Σ 2 x^{2k} / (2k + 1)` with
`x = 1 - 2p`. -/
theorem monotoneOn_twoPointConstant : MonotoneOn twoPointConstant (Ioc 0 (1 / 2)) := by
  intro p hp p' hp' hpp'
  rcases hp'.2.lt_or_eq with hp'2 | rfl
  · have hp2 : p < 1 / 2 := hpp'.trans_lt hp'2
    rw [twoPointConstant_of_ne hp2.ne, twoPointConstant_of_ne hp'2.ne,
      ← inv_div (log ((1 - p) / p)), ← inv_div (log ((1 - p') / p'))]
    have hle : log ((1 - p') / p') / (1 - 2 * p') ≤ log ((1 - p) / p) / (1 - 2 * p) :=
      hasSum_le (fun k => by gcongr; linarith) (hasSum_log_div_div (hp.1.trans_le hpp') hp'2)
        (hasSum_log_div_div hp.1 hp2)
    have hpos : 0 < log ((1 - p') / p') / (1 - 2 * p') := by
      have := two_mul_le_log_div (hp.1.trans_le hpp') hp'2.le
      exact div_pos (by linarith) (by linarith)
    exact inv_anti₀ hpos hle
  · exact (twoPointConstant_le_half hp.1.le (by linarith [hp.2])).trans_eq
      twoPointConstant_half.symm

/-- For `0 ≤ p ≤ q ≤ 1 - p`, `c(p) ≤ c(q)`: the two-point constant is larger at the point nearer
to `1/2`. -/
theorem twoPointConstant_le_of_mem_Icc {p q : ℝ} (hp : 0 ≤ p) (hq : q ∈ Icc p (1 - p)) :
    twoPointConstant p ≤ twoPointConstant q := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [twoPointConstant_zero]
    exact twoPointConstant_nonneg hq.1 (by linarith [hq.2])
  have hp2 : p ≤ 1 / 2 := by linarith [hq.1, hq.2]
  rcases le_total q (1 / 2) with hq2 | hq2
  · exact monotoneOn_twoPointConstant ⟨hp, hp2⟩ ⟨hp.trans_le hq.1, hq2⟩ hq.1
  · rw [← twoPointConstant_one_sub q]
    exact monotoneOn_twoPointConstant ⟨hp, hp2⟩ ⟨by linarith [hq.2], by linarith⟩
      (by linarith [hq.2])

/-- The two-point constant is continuous on `(0, 1)`; in particular `c(p) → 1/2` as `p → 1/2`. -/
theorem continuousOn_twoPointConstant : ContinuousOn twoPointConstant (Ioo 0 1) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne p (1 / 2) with rfl | hp2
  · -- At `1/2`, `log ((1 - p) / p)` vanishes with derivative `-4`, so
    -- `(1 - 2p) / log ((1 - p) / p)`, the quotient of slopes `-2` and `-4`, tends to `1/2`.
    have hderiv : HasDerivAt (fun x : ℝ => log ((1 - x) / x)) (-4) (1 / 2) := by
      have h := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).div (hasDerivAt_id (1 / 2 : ℝ))
        (by norm_num)).log (by norm_num)
      refine h.congr_deriv ?_
      simp only [id, Pi.div_apply]
      norm_num
    have hlim := (tendsto_const_nhds (x := (-2 : ℝ))).div hderiv.tendsto_slope
      (by norm_num : (-4 : ℝ) ≠ 0)
    have h24 : (-2 : ℝ) / -4 = 1 / 2 := by norm_num
    rw [h24] at hlim
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, twoPointConstant_half]
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    have hlog0 : log ((1 - 1 / 2) / (1 / 2) : ℝ) = 0 := by norm_num
    rw [twoPointConstant_of_ne (mem_compl_singleton_iff.mp hx)]
    simp only [Pi.div_apply, slope_def_field, hlog0, sub_zero]
    field_simp
    ring
  · have hne : (1 - p) / p ≠ 0 := div_ne_zero (by linarith [hp.2]) hp.1.ne'
    have hlog : log ((1 - p) / p) ≠ 0 := log_ne_zero_of_pos_of_ne_one
      (div_pos (by linarith [hp.2]) hp.1) fun h => hp2 (by
        rw [div_eq_one_iff_eq hp.1.ne'] at h
        linarith)
    have hcont : ContinuousAt (fun x : ℝ => (1 - 2 * x) / log ((1 - x) / x)) p :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.1.ne' |>.log hne) hlog
    exact hcont.congr ((eventually_ne_nhds hp2).mono fun x hx =>
      (twoPointConstant_of_ne hx).symm)

/-! ### The two-point inequality -/

/-- For `0 < p < 1`, `q = 1 - p` and `C = 1 / c(p)`, the pair `(C q, C p)` satisfies the
hypotheses of `Real.exp_neg_add_exp_neg_le`, and `q e^{-C q} = p e^{-C p}`. -/
private theorem inv_twoPointConstant_pair {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : C = (twoPointConstant p)⁻¹) :
    0 < C * (1 - p) ∧ 0 < C * p ∧ C * (1 - p) - C * p = log (C * (1 - p)) - log (C * p) ∧
      2 ≤ C * (1 - p) + C * p ∧ (1 - p) * exp (-(C * (1 - p))) = p * exp (-(C * p)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hc := twoPointConstant_pos hp0 hp1
  have hC0 : 0 < C := hC ▸ inv_pos.2 hc
  have hC2 : 2 ≤ C := by
    rw [hC]
    exact (le_inv_comm₀ two_pos hc).2 (by linarith [twoPointConstant_le_half hp0.le hp1.le])
  have hCdiff : C * (1 - p - p) = log (1 - p) - log p := by
    by_cases hp : p = 1 / 2
    · subst hp
      norm_num
    · have hne : 1 - 2 * p ≠ 0 := fun h => hp (by linarith)
      rw [hC, twoPointConstant_of_ne hp, inv_div, ← log_div hq0.ne' hp0.ne', div_mul_eq_mul_div,
        div_eq_iff hne]
      ring
  refine ⟨mul_pos hC0 hq0, mul_pos hC0 hp0, ?_, by linarith, ?_⟩
  · rw [log_mul hC0.ne' hq0.ne', log_mul hC0.ne' hp0.ne']
    linear_combination hCdiff
  · have e1 : (1 - p) * exp (-(C * (1 - p))) = exp (log (1 - p) + -(C * (1 - p))) := by
      rw [exp_add, exp_log hq0]
    have e2 : p * exp (-(C * p)) = exp (log p + -(C * p)) := by rw [exp_add, exp_log hp0]
    rw [e1, e2]
    congr 1
    linarith

/-- The two-point entropy inequality when both values are nonzero, for a pair `(α, β)` as in
`Real.exp_neg_add_exp_neg_le` with `p α = q β`. With `m = p a² + q b²`, `h₀ = log (a² / m)` and
`h₁ = log (b² / m)`, the entropy is `p a² h₀ + q b² h₁`, and `A = α - h₀`, `B = β - h₁` lie on
the curve `e^{-A} + e^{-B} = e^{-α} + e^{-β}`, so that `A > 0` and `A B ≥ α β`. -/
private theorem entropy_le_of_ne_zero {p q α β a b : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β)
    (hpq : p * α = q * β) (hαk : exp (-α) = p * (exp (-α) + exp (-β)))
    (hβk : exp (-β) = q * (exp (-α) + exp (-β))) (ha : a ≠ 0) (hb : b ≠ 0) :
    p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + q * b ^ 2) * log (p * a ^ 2 + q * b ^ 2) ≤ p * α * (a - b) ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  set m := p * a ^ 2 + q * b ^ 2 with hm
  have hm0 : 0 < m := by positivity
  set A := α - log (a ^ 2 / m)
  set B := β - log (b ^ 2 / m)
  have hcurve : exp (-A) + exp (-B) = exp (-α) + exp (-β) := by
    have hA : exp (-A) = exp (-α) * (a ^ 2 / m) := by
      rw [← exp_log (div_pos ha2 hm0), ← exp_add]
      congr 1
      simp only [A]
      ring
    have hB : exp (-B) = exp (-β) * (b ^ 2 / m) := by
      rw [← exp_log (div_pos hb2 hm0), ← exp_add]
      congr 1
      simp only [B]
      ring
    rw [hA, hB]
    nth_rewrite 1 [hαk]
    nth_rewrite 2 [hβk]
    field_simp
    ring
  obtain ⟨hA, -, hAB⟩ := mul_le_mul_of_exp_neg_add_exp_neg_eq hα hβ hlog h2 hcurve
  have hent : p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) - m * log m =
      p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B) := by
    simp only [A, B, sub_sub_cancel]
    rw [log_div ha2.ne' hm0.ne', log_div hb2.ne' hm0.ne']
    linear_combination (-log m) * hm
  rw [hent]
  -- `A · (p α (a - b)² - entropy) = p (A a - α b)² + q b² (A B - α β) ≥ 0`.
  have hprod : 0 ≤ A * (p * α * (a - b) ^ 2 - (p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B))) := by
    have hid : A * (p * α * (a - b) ^ 2 - (p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B))) =
        p * (A * a - α * b) ^ 2 + q * b ^ 2 * (A * B - α * β) := by
      linear_combination (A * b ^ 2 - α * b ^ 2) * hpq
    rw [hid]
    have : 0 ≤ A * B - α * β := by linarith
    positivity
  linarith [(mul_nonneg_iff_of_pos_left hA).mp hprod]

/-- The two-point entropy inequality when the other value is zero: if `0 < p` and `e^{-γ} ≤ p`,
then the entropy `p a² log a² - p a² log (p a²) = -p a² log p` is at most `γ p a²`. -/
private theorem entropy_le_of_exp_neg_le {p γ : ℝ} (hp0 : 0 < p) (h : exp (-γ) ≤ p) (a : ℝ) :
    p * (a ^ 2 * log (a ^ 2)) - p * a ^ 2 * log (p * a ^ 2) ≤ γ * (p * a ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hlp : -γ ≤ log p := (le_log_iff_exp_le hp0).2 h
  rw [log_mul hp0.ne' (pow_ne_zero 2 ha)]
  nlinarith [mul_le_mul_of_nonneg_left hlp (by positivity : (0 : ℝ) ≤ p * a ^ 2)]

/-- The two-point entropy inequality: for `0 ≤ p ≤ 1`, `q = 1 - p` and real `a, b`,
`c(p) (p a² log a² + q b² log b² - m log m) ≤ p q (a - b)²`, where `m = p a² + q b²`. -/
theorem twoPointConstant_mul_entropy_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    twoPointConstant p * (p * (a ^ 2 * log (a ^ 2)) + (1 - p) * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + (1 - p) * b ^ 2) * log (p * a ^ 2 + (1 - p) * b ^ 2)) ≤
      p * (1 - p) * (a - b) ^ 2 := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp
  rcases hp1.eq_or_lt with rfl | hp1
  · simp
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hc := twoPointConstant_pos hp0 hp1
  set C := (twoPointConstant p)⁻¹ with hCdef
  obtain ⟨hα, hβ, hlog, h2, hrel⟩ := inv_twoPointConstant_pair hp0 hp1 hCdef
  -- With `k = e^{-C q} + e^{-C p} ≤ 1`, `e^{-C q} = p k ≤ p` and `e^{-C p} = q k ≤ q`.
  have hk1 := exp_neg_add_exp_neg_le_one hα hβ hlog h2
  have hαk : exp (-(C * q)) = p * (exp (-(C * q)) + exp (-(C * p))) := by
    linear_combination hrel - exp (-(C * q)) * hq
  have hβk : exp (-(C * p)) = q * (exp (-(C * q)) + exp (-(C * p))) := by
    linear_combination -hrel - exp (-(C * p)) * hq
  suffices key : p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + q * b ^ 2) * log (p * a ^ 2 + q * b ^ 2) ≤ C * (p * q * (a - b) ^ 2) by
    calc _ ≤ twoPointConstant p * (C * (p * q * (a - b) ^ 2)) :=
          mul_le_mul_of_nonneg_left key hc.le
      _ = p * q * (a - b) ^ 2 := by rw [hCdef, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = 0`: the entropy is `-q b² log q`, and `e^{-C p} = q k ≤ q`.
    have hexp : exp (-(C * p)) ≤ q := by nlinarith [exp_pos (-(C * q)), exp_pos (-(C * p))]
    have := entropy_le_of_exp_neg_le hq0 hexp b
    simp only [zero_pow two_ne_zero, zero_mul, mul_zero, zero_add, zero_sub, neg_sq]
    linarith
  rcases eq_or_ne b 0 with rfl | hb
  · -- `b = 0`: the entropy is `-p a² log p`, and `e^{-C q} = p k ≤ p`.
    have hexp : exp (-(C * q)) ≤ p := by nlinarith [exp_pos (-(C * q)), exp_pos (-(C * p))]
    have := entropy_le_of_exp_neg_le hp0 hexp a
    simp only [zero_pow two_ne_zero, zero_mul, mul_zero, add_zero, sub_zero]
    linarith
  have := entropy_le_of_ne_zero hp0 hq0 hα hβ hlog h2 (by ring) hαk hβk ha hb
  linarith

end Real

namespace MeasureTheory.Measure

variable (π : Measure Bool)

/-- The logarithmic Sobolev inequality of the chain on two points that redraws from `π`: for a
probability measure `π` on `Bool`, `c(π {false}) Ent_π(f²) ≤ Var_π(f)`, where `c` is the
two-point constant. -/
theorem twoPointConstant_mul_entropy_sq_le_variance [IsProbabilityMeasure π] (f : Bool → ℝ) :
    Real.twoPointConstant (π.real {false}) * π.entropy (fun x => f x ^ 2) ≤ Var[f; π] := by
  rw [entropy_bool, variance_bool, probReal_singleton_true_eq_one_sub]
  exact Real.twoPointConstant_mul_entropy_le measureReal_nonneg measureReal_le_one _ _

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

section Bool

variable {κ : Kernel Bool Bool} {π : Measure Bool} [IsProbabilityMeasure π] {r : ℝ}

/-- Lower bound of `logSobolevConstant_bool`, for a Dirichlet form `r (f(false) - f(true))² / 2`
and a law that is not a point mass: the two-point inequality scaled by `r / (2 π₀ π₁)`. -/
private theorem le_logSobolevConstant_of_dirichletForm_bool (hr : 0 ≤ r)
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hp : 0 < π.real {false}) (hq : 0 < π.real {true}) :
    r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) ≤
      κ.logSobolevConstant π := by
  have hq := probReal_singleton_true_eq_one_sub (μ := π)
  refine κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm π
    (π.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one
      (Bool.forall_bool.2 ⟨by linarith, by linarith⟩)) fun f => ?_
  have h := π.twoPointConstant_mul_entropy_sq_le_variance f
  rw [Measure.variance_bool] at h
  rw [hE, mul_assoc]
  calc r / (2 * π.real {false} * π.real {true}) *
        (Real.twoPointConstant (π.real {false}) * π.entropy fun x => f x ^ 2)
      ≤ r / (2 * π.real {false} * π.real {true}) *
        (π.real {false} * π.real {true} * (f false - f true) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = r * (f false - f true) ^ 2 / 2 := by
        field_simp

/-- Upper bound of `logSobolevConstant_bool` at `π₀ = 1/2`: linearizing the inequality at the
constant function one bounds `2 α Var_π(f)` by `E(f)`. -/
private theorem logSobolevConstant_le_of_dirichletForm_bool_of_eq_half
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hhalf : π.real {false} = 1 / 2) :
    κ.logSobolevConstant π ≤
      r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  have h := κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le π
    (fun g _ => κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm π g)
    (fun x => if x then 0 else 1)
  rw [Measure.variance_bool, hE] at h
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_pow, mul_one] at h
  have hq2 : π.real {true} = 1 / 2 := by
    rw [probReal_singleton_true_eq_one_sub (μ := π), hhalf]
    norm_num
  rw [hhalf, hq2] at h ⊢
  have hr : r / (2 * (1 / 2) * (1 / 2)) * (1 / 2) = r := by ring
  rw [Real.twoPointConstant_half, hr]
  linarith

/-- Upper bound of `logSobolevConstant_bool` away from `π₀ = 1/2`: the test function
`f = (π₁, π₀)` has `Ent_π(f²) = π₀ π₁ (π₁ - π₀) (log π₁ - log π₀)` and attains the ratio. -/
private theorem logSobolevConstant_le_of_dirichletForm_bool_of_ne_half
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hp : 0 < π.real {false}) (hq : 0 < π.real {true}) (hhalf : π.real {false} ≠ 1 / 2) :
    κ.logSobolevConstant π ≤
      r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  set p := π.real {false} with hpdef
  set q := π.real {true} with hqdef
  have hpq : q = 1 - p := probReal_singleton_true_eq_one_sub (μ := π)
  have hqp : q - p ≠ 0 := fun h => hhalf (by linarith)
  have hlog : Real.log q - Real.log p ≠ 0 := fun h =>
    hqp (sub_eq_zero.2 (Real.log_injOn_pos hq hp (sub_eq_zero.1 h)))
  have hent : π.entropy (fun x => (if x then p else q) ^ 2) =
      p * q * ((q - p) * (Real.log q - Real.log p)) := by
    have hm : p * q ^ 2 + q * p ^ 2 = p * q := by rw [hpq]; ring
    rw [Measure.entropy_bool, ← hpdef, ← hqdef]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm, Real.log_pow, Real.log_pow, Real.log_mul hp.ne' hq.ne', hpq]
    ring
  have hle := κ.logSobolevConstant_le_dirichletForm_div_entropy_sq π
    (f := fun x => if x then p else q) (by rw [hent]; positivity)
  rw [hE, hent] at hle
  simp only [Bool.false_eq_true, ↓reduceIte] at hle
  refine hle.trans (le_of_eq ?_)
  have h12 : 1 - 2 * p = q - p := by linarith
  rw [Real.twoPointConstant_of_ne hhalf, ← hpq, Real.log_div hq.ne' hp.ne', h12]
  field_simp

end Bool

/-- The logarithmic Sobolev constant of a kernel `κ` on `Bool` for a probability measure `π` is
`(π₀ κ(false, true) + π₁ κ(true, false)) / (2 π₀ π₁) · c(π₀)`, where `π₀ = π {false}`,
`π₁ = π {true}` and `c` is the two-point constant. When `π` is a point mass both sides are `0`. -/
theorem logSobolevConstant_bool (κ : Kernel Bool Bool) (π : Measure Bool)
    [IsProbabilityMeasure π] :
    κ.logSobolevConstant π =
      (π.real {false} * (κ false).real {true} + π.real {true} * (κ true).real {false}) /
        (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  have hE := dirichletForm_bool κ π
  have hq := probReal_singleton_true_eq_one_sub (μ := π)
  have hp0 : 0 ≤ π.real {false} := measureReal_nonneg
  have hq0 : 0 ≤ π.real {true} := measureReal_nonneg
  by_cases hdeg : π.real {false} = 0 ∨ π.real {true} = 0
  · -- A point mass: every squared function has zero entropy, and the right side divides by `0`.
    have hpq : 2 * π.real {false} * π.real {true} = 0 := by
      rcases hdeg with h | h <;> simp [h]
    rw [hpq, div_zero, zero_mul]
    refine κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero π fun f => ?_
    rw [Measure.entropy_bool, hq]
    rcases hdeg with h | h
    · simp [h]
    · have hp1 : π.real {false} = 1 := by linarith
      simp [hp1]
  push Not at hdeg
  have hp := hp0.lt_of_ne' hdeg.1
  have hq' := hq0.lt_of_ne' hdeg.2
  refine le_antisymm ?_ (le_logSobolevConstant_of_dirichletForm_bool (by positivity) hE hp hq')
  by_cases hhalf : π.real {false} = 1 / 2
  · exact logSobolevConstant_le_of_dirichletForm_bool_of_eq_half hE hhalf
  · exact logSobolevConstant_le_of_dirichletForm_bool_of_ne_half hE hp hq' hhalf

end ProbabilityTheory.Kernel
