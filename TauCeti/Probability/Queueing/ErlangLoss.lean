/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Poisson.RealMass
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.Factorial.Asymptotics
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.UniformSampling

/-!
# The Erlang loss system

A loss system has `c` servers and no waiting room: a customer who finds every server busy is
lost. With Poisson arrivals of rate `λ` and exponential service of rate `μ` at each server, the
number of busy servers is a birth–death chain on `{0, …, c}` with birth rates `λ` and death rates
`n μ`, and its stationary law depends only on the offered load `a = λ / μ`: it is the truncated
Poisson law

`erlangLaw c a n = (a ^ n / n !) / ∑_(k ≤ c) a ^ k / k !` for `n ≤ c`, and `0` for `n > c`.

Its mass at the full state, `erlangB c a = B(c, a)`, is Erlang's loss formula: the stationary
probability that all servers are busy. This file develops the explicit theory of these numbers
for a real load; their identification with the stationary law of the birth–death generator is a
specialization of the product form of that law and is not stated here.

## Main results

* `TauCeti.erlangLaw_nonneg`, `TauCeti.sum_erlangLaw`: for `a ≥ 0`, `erlangLaw c a` is a
  probability vector on `{0, …, c}`.
* `TauCeti.erlangLaw_eq_cond_poissonMeasure_real`: for `a ≥ 0` it is the Poisson law of mean `a`
  conditioned on `{0, …, c}`.
* `TauCeti.erlangB_succ`: the Erlang recursion `B(c + 1, a) = a B(c, a) / (c + 1 + a B(c, a))`.
* `TauCeti.inv_erlangB_eq_sum`: for `a ≠ 0`, `1 / B(c, a) = ∑_(j ≤ c) c (c - 1) ⋯ (c - j + 1) / aʲ`.
* `TauCeti.inv_erlangB_eq_integral`: Jagerman's integral, for `a > 0`,
  `1 / B(c, a) = a ∫_(y > 0) e^(-a y) (1 + y)^c dy`.
* `TauCeti.sum_mul_erlangLaw`: the carried load, the mean number of busy servers, is
  `a (1 - B(c, a))`.
* `TauCeti.erlangB_succ_lt`: for `a > 0`, an extra server strictly lowers the loss probability.
* `TauCeti.erlangB_strictMonoOn`: with at least one server, `B(c, a)` strictly increases in the
  load on `[0, ∞)`.
* `TauCeti.tendsto_erlangLaw_poissonMass`: at a fixed load, as `c → ∞` each mass of the truncated
  Poisson law tends to the Poisson mass `e^(-a) aⁿ / n!`.
* `TauCeti.tendsto_erlangB_mul`: at a fixed load `a ≥ 0` per server, `B(c, a c)` tends to `0` if
  `a ≤ 1` and to `1 - 1 / a` if `a > 1`.

The many-server limit of `B(c, a c)` is proved from the finite-sum form of `1 / B(c, a c)`: for
`a > 1` its terms `c (c - 1) ⋯ (c - j + 1) / (a c)ʲ` increase to the terms `a⁻ʲ` of a geometric
series (Tannery's theorem, `tendsto_tsum_of_dominated_convergence`), and the case `a ≤ 1`
follows by comparison with the loads `1 + ε`, using the monotonicity in the load.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, §8.2–§8.7 (the truncated Poisson law, equations (339)–(344); the recursion,
  equations (345)–(347); Jagerman's integral, equation (350); the monotonicity, §8.6; the
  many-server limit, Homework 8.5 in §8.7).
* I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology,
  §11.1–§11.3 (the Poisson law of the system with infinitely many servers, equation (11.1);
  equations (11.2) and (11.3) and the carried load).
-/

public noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped Nat NNReal

namespace TauCeti

/-- The **truncated Poisson law** of the Erlang loss system with `c` servers and offered load `a`:
`(a ^ n / n !) / ∑_(k ≤ c) a ^ k / k !` for `n ≤ c`, and `0` for `n > c`. For `a ≥ 0` it is the
stationary law of the number of busy servers. -/
def erlangLaw (c : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  if n ≤ c then (a ^ n / n !) / ∑ k ∈ range (c + 1), a ^ k / k ! else 0

/-- **Erlang's loss formula** `B(c, a)`: the mass of the full state `c` under the truncated
Poisson law, the stationary probability that all `c` servers are busy. -/
def erlangB (c : ℕ) (a : ℝ) : ℝ :=
  erlangLaw c a c

variable {c n : ℕ} {a : ℝ}

/-- Erlang's loss formula is the mass of the full state `c` under the truncated Poisson law. -/
theorem erlangB_eq_erlangLaw (c : ℕ) (a : ℝ) : erlangB c a = erlangLaw c a c :=
  (rfl)

/-- On the states `n ≤ c` the truncated Poisson law is `(a ^ n / n !)` over the normalizing sum. -/
theorem erlangLaw_of_le (h : n ≤ c) :
    erlangLaw c a n = (a ^ n / n !) / ∑ k ∈ range (c + 1), a ^ k / k ! := by
  simp [erlangLaw, h]

/-- The truncated Poisson law vanishes beyond the largest state `c`. -/
@[simp]
theorem erlangLaw_eq_zero_of_lt (h : c < n) : erlangLaw c a n = 0 := by
  simp [erlangLaw, h.not_ge]

/-- Erlang's loss formula in closed form, `B(c, a) = (a ^ c / c !) / ∑_(k ≤ c) a ^ k / k !`. -/
theorem erlangB_def (c : ℕ) (a : ℝ) :
    erlangB c a = (a ^ c / c !) / ∑ k ∈ range (c + 1), a ^ k / k ! :=
  erlangLaw_of_le le_rfl

/-- For `a ≥ 0` every mass of the truncated Poisson law is nonnegative. -/
theorem erlangLaw_nonneg (ha : 0 ≤ a) (c n : ℕ) : 0 ≤ erlangLaw c a n := by
  unfold erlangLaw
  split_ifs
  · exact div_nonneg (by positivity) (sum_range_succ_pow_div_factorial_pos ha c).le
  · exact le_rfl

/-- For `a > 0` every state `n ≤ c` has positive mass. -/
theorem erlangLaw_pos (ha : 0 < a) (h : n ≤ c) : 0 < erlangLaw c a n := by
  rw [erlangLaw_of_le h]
  exact div_pos (by positivity) (sum_range_succ_pow_div_factorial_pos ha.le c)

/-- For `a ≥ 0` the truncated Poisson law is a probability vector on `{0, …, c}`. -/
theorem sum_erlangLaw (ha : 0 ≤ a) (c : ℕ) : ∑ n ∈ range (c + 1), erlangLaw c a n = 1 := by
  rw [sum_congr rfl fun n hn => erlangLaw_of_le (Nat.lt_succ_iff.1 (mem_range.1 hn)),
    ← sum_div, div_self (sum_range_succ_pow_div_factorial_pos ha c).ne']

/-- For `a ≥ 0` every mass of the truncated Poisson law is at most `1`. -/
theorem erlangLaw_le_one (ha : 0 ≤ a) (c n : ℕ) : erlangLaw c a n ≤ 1 := by
  rcases le_or_gt n c with h | h
  · rw [← sum_erlangLaw ha c]
    exact single_le_sum (fun k _ => erlangLaw_nonneg ha c k) (mem_range.2 (Nat.lt_succ_of_le h))
  · rw [erlangLaw_eq_zero_of_lt h]
    exact zero_le_one

/-- For `a ≥ 0`, `0 ≤ B(c, a)`. -/
theorem erlangB_nonneg (ha : 0 ≤ a) (c : ℕ) : 0 ≤ erlangB c a :=
  erlangLaw_nonneg ha c c

/-- For `a > 0`, `0 < B(c, a)`: some arrivals are lost. -/
theorem erlangB_pos (ha : 0 < a) (c : ℕ) : 0 < erlangB c a :=
  erlangLaw_pos ha le_rfl

/-- For `a ≥ 0`, `B(c, a) ≤ 1`. -/
theorem erlangB_le_one (ha : 0 ≤ a) (c : ℕ) : erlangB c a ≤ 1 :=
  erlangLaw_le_one ha c c

/-- With no server every arrival is lost: `B(0, a) = 1` for every load. -/
@[simp]
theorem erlangB_zero_left (a : ℝ) : erlangB 0 a = 1 := by
  simp [erlangB_def]

/-- With at least one server and no load nothing is lost: `B(c, 0) = 0`. -/
@[simp]
theorem erlangB_zero_right (hc : c ≠ 0) : erlangB c 0 = 0 := by
  simp [erlangB_def, hc]

/-- For a load `a ≥ 0`, the truncated Poisson law is **the Poisson law conditioned on
`{0, …, c}`**: its mass at `n` is the Poisson mass of `{n} ∩ {0, …, c}` divided by the Poisson
mass of `{0, …, c}`. -/
theorem erlangLaw_eq_cond_poissonMeasure_real (a : ℝ≥0) (c n : ℕ) :
    erlangLaw c a n = (poissonMeasure a)[|Set.Iic c].real {n} := by
  rw [cond_real_apply .of_discrete, TauCeti.Probability.poissonMeasure_real_Iic,
    ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton]
  rcases le_or_gt n c with h | h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h), erlangLaw_of_le h]
    simp_rw [poissonMeasure_real_singleton, mul_div_assoc, ← mul_sum]
    field_simp
  · rw [erlangLaw_eq_zero_of_lt h, Set.inter_singleton_eq_empty.2 (by simpa using h),
      measureReal_empty, zero_div]

/-- **The Erlang recursion**: for `a ≥ 0`, `B(c + 1, a) = a B(c, a) / (c + 1 + a B(c, a))`. -/
theorem erlangB_succ (ha : 0 ≤ a) (c : ℕ) :
    erlangB (c + 1) a = a * erlangB c a / (c + 1 + a * erlangB c a) := by
  have hS := (sum_range_succ_pow_div_factorial_pos ha c).ne'
  rw [erlangB_def, erlangB_def, sum_range_succ _ (c + 1), Nat.factorial_succ, Nat.cast_mul,
    pow_succ]
  field_simp
  push_cast
  ring

/-- **The reciprocal of Erlang's formula as a finite sum**: for `a ≠ 0`,
`1 / B(c, a) = ∑_(j ≤ c) c (c - 1) ⋯ (c - j + 1) / aʲ`. -/
theorem inv_erlangB_eq_sum (c : ℕ) (ha : a ≠ 0) :
    (erlangB c a)⁻¹ = ∑ j ∈ range (c + 1), (c.descFactorial j : ℝ) / a ^ j := by
  have hterm : ∀ j ∈ range (c + 1), (c.descFactorial j : ℝ) / a ^ j =
      c ! / a ^ c * (a ^ (c - j) / (c - j)!) := by
    intro j hj
    have hjc := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hfac : ((c - j)! : ℝ) * c.descFactorial j = c ! := by
      exact_mod_cast Nat.factorial_mul_descFactorial hjc
    have hpow : a ^ c = a ^ (c - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hjc]
    rw [← hfac, hpow]
    field_simp
  have hreflect := sum_range_reflect (fun k => a ^ k / k !) (c + 1)
  rw [Nat.add_sub_cancel] at hreflect
  rw [sum_congr rfl hterm, ← mul_sum, hreflect, erlangB_def, inv_div]
  field_simp

/-- **Jagerman's integral** for Erlang's loss formula: for `a > 0`,
`1 / B(c, a) = a ∫_(y > 0) e^(-a y) (1 + y)^c dy`. -/
theorem inv_erlangB_eq_integral (c : ℕ) (ha : 0 < a) :
    (erlangB c a)⁻¹ = a * ∫ y in Ioi (0 : ℝ), exp (-(a * y)) * (1 + y) ^ c := by
  have hbinom : ∀ y : ℝ, exp (-(a * y)) * (1 + y) ^ c =
      ∑ j ∈ range (c + 1), (c.choose j : ℝ) * (y ^ j * exp (-(a * y))) := by
    intro y
    rw [add_comm, add_pow, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ j ∈ range (c + 1), IntegrableOn
      (fun y : ℝ => (c.choose j : ℝ) * (y ^ j * exp (-(a * y)))) (Ioi 0) :=
    fun j _ => (integrableOn_pow_mul_exp_neg_mul_Ioi j ha).const_mul _
  simp_rw [hbinom]
  rw [integral_finsetSum _ hint, mul_sum, inv_erlangB_eq_sum c ha.ne']
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi j ha,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_succ]
  field_simp

/-- **The carried load**: for `a ≥ 0` the mean number of busy servers under the truncated Poisson
law is `a (1 - B(c, a))`, the offered load times the probability of acceptance. -/
theorem sum_mul_erlangLaw (ha : 0 ≤ a) (c : ℕ) :
    ∑ n ∈ range (c + 1), n * erlangLaw c a n = a * (1 - erlangB c a) := by
  have hS := (sum_range_succ_pow_div_factorial_pos ha c).ne'
  have hnum : ∑ n ∈ range (c + 1), (n : ℝ) * (a ^ n / n !) =
      a * ∑ k ∈ range c, a ^ k / k ! := by
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  calc ∑ n ∈ range (c + 1), (n : ℝ) * erlangLaw c a n
      = (∑ n ∈ range (c + 1), (n : ℝ) * (a ^ n / n !)) / ∑ k ∈ range (c + 1), a ^ k / k ! := by
        rw [sum_div]
        refine sum_congr rfl fun n hn => ?_
        rw [erlangLaw_of_le (Nat.lt_succ_iff.1 (mem_range.1 hn)), mul_div_assoc]
    _ = a * (1 - erlangB c a) := by
        rw [hnum, erlangB_def]
        rw [sum_range_succ _ c] at hS ⊢
        rw [one_sub_div hS]
        ring

/-- For `a ≥ 0` the carried load is at most the number of servers. -/
theorem mul_one_sub_erlangB_le (ha : 0 ≤ a) (c : ℕ) : a * (1 - erlangB c a) ≤ c := by
  rw [← sum_mul_erlangLaw ha c]
  calc ∑ n ∈ range (c + 1), (n : ℝ) * erlangLaw c a n
      ≤ ∑ n ∈ range (c + 1), (c : ℝ) * erlangLaw c a n := by
        refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (erlangLaw_nonneg ha c n)
        exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    _ = c := by rw [← mul_sum, sum_erlangLaw ha c, mul_one]

/-- For `a > 0` an extra server strictly lowers the loss probability: `B(c + 1, a) < B(c, a)`. -/
theorem erlangB_succ_lt (ha : 0 < a) (c : ℕ) : erlangB (c + 1) a < erlangB c a := by
  have hB := erlangB_pos ha c
  have hload := mul_one_sub_erlangB_le ha.le c
  rw [erlangB_succ ha.le, div_lt_iff₀ (by positivity)]
  nlinarith

/-- With at least one server, **Erlang's loss formula strictly increases in the load** on
`[0, ∞)`. -/
theorem erlangB_strictMonoOn (hc : 1 ≤ c) : StrictMonoOn (erlangB c) (Ici 0) := by
  intro a ha b _ hab
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha'
  · rw [erlangB_zero_right (by omega)]
    exact erlangB_pos hab c
  have hb' := ha'.trans hab
  rw [← inv_lt_inv₀ (erlangB_pos hb' c) (erlangB_pos ha' c), inv_erlangB_eq_sum c ha'.ne',
    inv_erlangB_eq_sum c hb'.ne']
  refine sum_lt_sum (fun j _ => ?_) ⟨1, mem_range.2 (by omega), ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ ha'.le hab.le j)
  · simp only [Nat.descFactorial_one, pow_one]
    exact div_lt_div_of_pos_left (by exact_mod_cast hc) ha' hab

/-- **Many servers at a fixed load**: for every real load `a` and every state `n`, the truncated
Poisson law at `n` tends, as the number of servers grows, to the Poisson mass `e^(-a) aⁿ / n!`,
which for `a ≥ 0` is the mass of `poissonMeasure a` at `n`
(`Real.poissonMass_eq_poissonMeasure_real_singleton`). -/
theorem tendsto_erlangLaw_poissonMass (a : ℝ) (n : ℕ) :
    Tendsto (fun c => erlangLaw c a n) atTop (𝓝 (poissonMass a n)) := by
  have hS : Tendsto (fun c : ℕ => ∑ k ∈ range (c + 1), a ^ k / k !) atTop (𝓝 (exp a)) := by
    rw [exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp a).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq : poissonMass a n = a ^ n / n ! / exp a := by
    rw [poissonMass_def, exp_neg]
    field_simp
  rw [heq]
  refine (tendsto_const_nhds.div hS (exp_pos a).ne').congr' ?_
  filter_upwards [eventually_ge_atTop n] with c hc
  exact (erlangLaw_of_le hc).symm

/-- **Many servers at a heavy load per server**: for a load `a > 1` per server, `B(c, a c)` tends
to `1 - 1 / a` as the number of servers `c` grows. -/
theorem tendsto_erlangB_mul_of_one_lt (ha : 1 < a) :
    Tendsto (fun c : ℕ => erlangB c (a * c)) atTop (𝓝 (1 - a⁻¹)) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hr0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha0.le
  have hr1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  -- `1 / B(c, a c)` is a series whose terms increase to those of the geometric series of `a⁻¹`.
  have hinv : ∀ c : ℕ, 1 ≤ c → (erlangB c (a * c))⁻¹ =
      ∑' j, (c.descFactorial j : ℝ) / (c : ℝ) ^ j * a⁻¹ ^ j := by
    intro c hc
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    rw [inv_erlangB_eq_sum c (mul_ne_zero ha0.ne' hc0), tsum_eq_sum (s := range (c + 1))]
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, inv_pow]
      field_simp
    · intro j hj
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa [Nat.lt_succ_iff] using hj)]
      simp
  have hlim : Tendsto (fun c : ℕ => ∑' j, (c.descFactorial j : ℝ) / (c : ℝ) ^ j * a⁻¹ ^ j)
      atTop (𝓝 (∑' j : ℕ, a⁻¹ ^ j)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hr0 hr1)
      (fun j => ?_) (.of_forall fun c j => ?_)
    · have hy : Tendsto (fun c : ℕ => (c : ℝ) / c) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun c hc =>
          (div_self (by positivity)).symm
      simpa using (tendsto_natCast_atTop_atTop.natCast_descFactorial_sub_div_pow
        (p := fun c => c) hy 0 j).mul_const (a⁻¹ ^ j)
    · rw [norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact Probability.descFactorial_div_pow_le_one j c
  rw [tsum_geometric_of_lt_one hr0 hr1] at hlim
  have h := hlim.inv₀ (inv_ne_zero (sub_pos.2 hr1).ne')
  rw [inv_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with c hc
  rw [← hinv c hc, inv_inv]

/-- **Many servers at a light load per server**: for a load `0 ≤ a ≤ 1` per server, `B(c, a c)`
tends to `0` as the number of servers `c` grows. -/
theorem tendsto_erlangB_mul_of_le_one (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun c : ℕ => erlangB c (a * c)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => .of_forall fun c =>
    hx.trans_le (erlangB_nonneg (by positivity) c), fun ε hε => ?_⟩
  -- Compare with the heavier load `1 + ε` per server, whose limit `ε / (1 + ε)` is below `ε`.
  have hb : 1 < 1 + ε := by linarith
  have hlt : 1 - (1 + ε)⁻¹ < ε := by
    have h1 : 0 < 1 + ε := by linarith
    rw [inv_eq_one_div, one_sub_div h1.ne', div_lt_iff₀ h1]
    nlinarith
  filter_upwards [(tendsto_erlangB_mul_of_one_lt hb).eventually (gt_mem_nhds hlt),
    eventually_ge_atTop 1] with c hc hc1
  refine lt_of_le_of_lt ?_ hc
  exact (erlangB_strictMonoOn hc1).monotoneOn (mem_Ici.2 (by positivity))
    (mem_Ici.2 (by positivity)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg c))

/-- **Many servers at a fixed load per server**: for a load `a ≥ 0` per server, `B(c, a c)` tends
to `0` if `a ≤ 1` and to `1 - 1 / a` if `a > 1` as the number of servers `c` grows. -/
theorem tendsto_erlangB_mul (ha : 0 ≤ a) :
    Tendsto (fun c : ℕ => erlangB c (a * c)) atTop (𝓝 (if a ≤ 1 then 0 else 1 - a⁻¹)) := by
  split_ifs with h
  · exact tendsto_erlangB_mul_of_le_one ha h
  · exact tendsto_erlangB_mul_of_one_lt (not_le.1 h)

/-! ### Examples

The truncated Poisson law with two servers and unit load is `(2/5, 2/5, 1/5)`; one more server
lowers the loss probability from `1/5` to `1/16`, which the recursion reproduces. With one server
`B(1, a) = a / (1 + a)` for every real `a`, the junk value `0` of both sides included. -/

example : erlangLaw 2 1 0 = 2 / 5 ∧ erlangLaw 2 1 1 = 2 / 5 ∧ erlangB 2 1 = 1 / 5 := by
  norm_num [erlangLaw, erlangB, sum_range_succ, Nat.factorial]

example : erlangB 3 1 = 1 / 16 ∧ erlangB 3 2 = 4 / 19 := by
  norm_num [erlangB_def, sum_range_succ, Nat.factorial]

example : erlangB 3 1 = erlangB 2 1 / (3 + erlangB 2 1) := by
  rw [erlangB_succ zero_le_one]
  norm_num

example (a : ℝ) : erlangB 1 a = a / (1 + a) := by
  simp [erlangB_def, sum_range_succ]

end TauCeti
