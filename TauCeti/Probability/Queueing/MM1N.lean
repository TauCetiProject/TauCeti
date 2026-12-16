/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.LinearAlgebra.Matrix.BirthDeath
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.BigOperators.Intervals

/-!
# The single-server queue with a finite waiting room

The M/M/1/N queue has one exponential server of rate `μ`, Poisson arrivals of rate `a` and room
for `N` customers in the system; an arrival that finds the system full is lost. The number of
customers is a birth–death chain on `{0, …, N}` with constant birth rate `a` and constant death
rate `μ`. Its stationary law depends only on the traffic intensity `ρ = a / μ`: it is the
truncated geometric law

`mm1nLaw N ρ n = ρ ^ n / ∑_(k ≤ N) ρ ^ k` for `n ≤ N`, and `0` for `n > N`.

## Main results

* `TauCeti.stationary_iff_eq_mm1nLaw`: for `a ≥ 0` and `μ > 0`, a vector on `Fin (N + 1)` is a
  stationary probability vector of the birth–death generator with rates `a` and `μ` if and only
  if it is `mm1nLaw N (a / μ)`.
* `TauCeti.mm1nLaw_of_ne_one`, `TauCeti.mm1nLaw_one`: the closed forms
  `(1 - ρ) ρ ^ n / (1 - ρ ^ (N + 1))` for `ρ ≠ 1` and `1 / (N + 1)` for `ρ = 1`.
* `TauCeti.sum_mul_mm1nLaw`: for `ρ ≥ 0`, `ρ ≠ 1`, the mean number in the system is
  `ρ / (1 - ρ) - (N + 1) ρ ^ (N + 1) / (1 - ρ ^ (N + 1))`.
* `TauCeti.tendsto_mm1nLaw_geometric`: for a success probability `p ≠ 0` and `ρ = 1 - p`, as
  `N → ∞` each mass tends to the mass `(1 - p) ^ n p` of the geometric law and the mean tends to
  its mean `(1 - p) / p`.
* `TauCeti.tendsto_mm1nLaw_of_one_le`, `TauCeti.tendsto_sum_mul_mm1nLaw_of_one_le`: for `ρ ≥ 1`
  every mass tends to `0` and the mean tends to `+∞`.
* `TauCeti.tendsto_mm1nLaw_self_of_le_one`, `TauCeti.tendsto_mm1nLaw_self_of_one_le`: the
  probability of a full system tends to `0` for `0 ≤ ρ ≤ 1` and to `1 - 1 / ρ` for `ρ ≥ 1`.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, §12.3, equations (416)–(422), and Homework 12.1–12.3.
* I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology,
  §4.2.1, equation (4.6), and §4.3.
-/

public noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped unitInterval

namespace TauCeti

/-- The **truncated geometric law** of the M/M/1/N queue with traffic intensity `ρ`:
`ρ ^ n / ∑_(k ≤ N) ρ ^ k` for `n ≤ N`, and `0` for `n > N`. For `ρ ≥ 0` it is the stationary law
of the number of customers in the system. -/
def mm1nLaw (N : ℕ) (ρ : ℝ) (n : ℕ) : ℝ :=
  if n ≤ N then ρ ^ n / ∑ k ∈ range (N + 1), ρ ^ k else 0

variable {N n : ℕ} {ρ : ℝ}

/-- The definition of the truncated geometric law. -/
theorem mm1nLaw_def (N : ℕ) (ρ : ℝ) (n : ℕ) :
    mm1nLaw N ρ n = if n ≤ N then ρ ^ n / ∑ k ∈ range (N + 1), ρ ^ k else 0 :=
  (rfl)

/-- On the states `n ≤ N` the truncated geometric law is `ρ ^ n` over the normalizing sum. -/
theorem mm1nLaw_of_le (h : n ≤ N) : mm1nLaw N ρ n = ρ ^ n / ∑ k ∈ range (N + 1), ρ ^ k := by
  simp [mm1nLaw, h]

/-- The truncated geometric law vanishes beyond the largest state `N`. -/
@[simp]
theorem mm1nLaw_eq_zero_of_lt (h : N < n) : mm1nLaw N ρ n = 0 := by
  simp [mm1nLaw, h.not_ge]

/-- For `ρ ≥ 0` every mass of the truncated geometric law is nonnegative. -/
theorem mm1nLaw_nonneg (hρ : 0 ≤ ρ) (N n : ℕ) : 0 ≤ mm1nLaw N ρ n := by
  unfold mm1nLaw
  split_ifs
  · exact div_nonneg (pow_nonneg hρ n) (geom_sum_pos hρ N.succ_ne_zero).le
  · exact le_rfl

/-- For `ρ ≥ 0` the truncated geometric law is a probability vector on `{0, …, N}`. -/
theorem sum_mm1nLaw (hρ : 0 ≤ ρ) (N : ℕ) : ∑ n ∈ range (N + 1), mm1nLaw N ρ n = 1 := by
  rw [sum_congr rfl fun n hn => mm1nLaw_of_le (Nat.lt_succ_iff.1 (mem_range.1 hn)),
    ← sum_div, div_self (geom_sum_pos hρ N.succ_ne_zero).ne']

/-- The truncated geometric law in closed form for `ρ ≠ 1`:
`(1 - ρ) ρ ^ n / (1 - ρ ^ (N + 1))` on the states `n ≤ N`. -/
theorem mm1nLaw_of_ne_one (hρ : ρ ≠ 1) (h : n ≤ N) :
    mm1nLaw N ρ n = (1 - ρ) * ρ ^ n / (1 - ρ ^ (N + 1)) := by
  rw [mm1nLaw_of_le h, geom_sum_eq hρ, div_div_eq_mul_div,
    show ρ ^ (N + 1) - 1 = -(1 - ρ ^ (N + 1)) by ring,
    show ρ ^ n * (ρ - 1) = -((1 - ρ) * ρ ^ n) by ring, neg_div_neg_eq]

/-- For `ρ = 1` the truncated geometric law is uniform on `{0, …, N}`. -/
theorem mm1nLaw_one (h : n ≤ N) : mm1nLaw N 1 n = ((N : ℝ) + 1)⁻¹ := by
  simp [mm1nLaw_of_le h]

/-- The birth–death law with constant birth rate `a` and constant death rate `μ` is the
truncated geometric law with traffic intensity `a / μ`, for all real rates. -/
theorem birthDeathLaw_const (a μ : ℝ) :
    birthDeathLaw N (fun _ => a) (fun _ => μ) = fun n : Fin (N + 1) => mm1nLaw N (a / μ) n := by
  ext n
  simp only [birthDeathLaw_apply, productWeight_def, prod_const, card_range,
    Fin.sum_univ_eq_sum_range (fun m => (a / μ) ^ m), mm1nLaw_of_le (Nat.lt_succ_iff.1 n.isLt)]

/-- **Stationary law of the M/M/1/N queue.** For an arrival rate `a ≥ 0` and a service rate
`μ > 0`, a vector on `Fin (N + 1)` is a stationary probability vector of the birth–death
generator with birth rate `a` and death rate `μ` if and only if it is the truncated geometric law
with traffic intensity `a / μ`. -/
theorem stationary_iff_eq_mm1nLaw {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ) (π : Fin (N + 1) → ℝ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        π ᵥ* birthDeathGenerator N (fun _ => a) (fun _ => μ) = 0) ↔
      π = fun n : Fin (N + 1) => mm1nLaw N (a / μ) n := by
  rw [stationary_iff_eq_birthDeathLaw (fun _ _ => ha) (fun _ _ _ => hμ), birthDeathLaw_const]

/-- **Mean number in the M/M/1/N system.** For `ρ ≥ 0` with `ρ ≠ 1`,
`∑_(n ≤ N) n · mm1nLaw N ρ n = ρ / (1 - ρ) - (N + 1) ρ ^ (N + 1) / (1 - ρ ^ (N + 1))`. Both
hypotheses are needed: at `ρ = 1` the mean is `N / 2`, and at `ρ = -1`, `N = 1` the law is `0`. -/
theorem sum_mul_mm1nLaw (hρ : 0 ≤ ρ) (hρ1 : ρ ≠ 1) (N : ℕ) :
    ∑ n ∈ range (N + 1), (n : ℝ) * mm1nLaw N ρ n =
      ρ / (1 - ρ) - (N + 1) * ρ ^ (N + 1) / (1 - ρ ^ (N + 1)) := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ1)
  have h2 : 1 - ρ ^ (N + 1) ≠ 0 :=
    sub_ne_zero.2 fun h => hρ1 ((pow_eq_one_iff_of_nonneg hρ N.succ_ne_zero).1 h.symm)
  have hsum : ∑ n ∈ range (N + 1), (n : ℝ) * mm1nLaw N ρ n =
      (1 - ρ) * (∑ n ∈ range (N + 1), (n : ℝ) * ρ ^ n) / (1 - ρ ^ (N + 1)) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun n hn => ?_
    rw [mm1nLaw_of_ne_one hρ1 (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    ring
  -- Mathlib's weighted geometric sum, with the sum over `Icc 1 (N + 1)` shifted to `range`
  have key : (1 - ρ) * ∑ n ∈ range (N + 1), (n : ℝ) * ρ ^ n + (N + 1) * ρ ^ (N + 1) =
      ρ * ∑ k ∈ range (N + 1), ρ ^ k := by
    have hI : ∑ k ∈ Icc 1 (N + 1), ρ ^ k = ρ * ∑ k ∈ range (N + 1), ρ ^ k := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [← hI, ← sum_range_mul_geometric_add, mul_sum, Nat.cast_add_one]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [hsum]
  field_simp
  linear_combination (1 - ρ) * key + ρ * mul_neg_geom_sum ρ (N + 1)

/-- **Infinite waiting room, stable case.** For a success probability `p ≠ 0` and the traffic
intensity `ρ = 1 - p < 1`, as `N → ∞` the truncated geometric law converges at every state to the
geometric law of parameter `p`, and its mean converges to the geometric mean `(1 - p) / p`. The
hypothesis `p ≠ 0` is needed: at `ρ = 1` every mass tends to `0`. -/
theorem tendsto_mm1nLaw_geometric (p : I) (hp : p ≠ 0) :
    (∀ n : ℕ, Tendsto (fun N => mm1nLaw N (1 - p) n) atTop
        (𝓝 ((geometricMeasure p).real {n}))) ∧
      Tendsto (fun N => ∑ n ∈ range (N + 1), (n : ℝ) * mm1nLaw N (1 - p) n) atTop
        (𝓝 ((1 - p) / p)) := by
  have hp0 : (p : ℝ) ≠ 0 := fun h => hp (Subtype.ext h)
  have hρ0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 (unitInterval.le_one p)
  have hρ1 : 1 - (p : ℝ) < 1 := by
    have := lt_of_le_of_ne (unitInterval.nonneg p) (Ne.symm hp0)
    linarith
  have hpow : Tendsto (fun N : ℕ => (1 - (p : ℝ)) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
  have hden : Tendsto (fun N : ℕ => 1 - (1 - (p : ℝ)) ^ (N + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  refine ⟨fun n => ?_, ?_⟩
  · rw [geometricMeasure_real_singleton hp]
    have hlim : Tendsto (fun N : ℕ => (1 - (1 - (p : ℝ))) * (1 - p) ^ n / (1 - (1 - p) ^ (N + 1)))
        atTop (𝓝 ((1 - (1 - (p : ℝ))) * (1 - p) ^ n / 1)) := tendsto_const_nhds.div hden one_ne_zero
    rw [show (1 - (1 - (p : ℝ))) * (1 - p) ^ n / 1 = (1 - p) ^ n * p by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [mm1nLaw_of_ne_one hρ1.ne hN]
  · have hlin : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (1 - (p : ℝ)) ^ (N + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1)
    have hlim : Tendsto (fun N : ℕ => (1 - (p : ℝ)) / (1 - (1 - p)) -
        ((N : ℝ) + 1) * (1 - p) ^ (N + 1) / (1 - (1 - p) ^ (N + 1))) atTop
        (𝓝 ((1 - (p : ℝ)) / (1 - (1 - p)) - 0 / 1)) :=
      tendsto_const_nhds.sub (hlin.div hden one_ne_zero)
    rw [show (1 - (p : ℝ)) / (1 - (1 - p)) - 0 / 1 = (1 - p) / p by ring] at hlim
    exact hlim.congr fun N => (sum_mul_mm1nLaw hρ0 hρ1.ne N).symm

/-- For `ρ ≥ 1` and `n ≤ N`, every mass of the truncated geometric law is at most
`ρ ^ n / (N + 1)`, since every term of the normalizing sum is at least `1`. -/
theorem mm1nLaw_le_pow_div (hρ : 1 ≤ ρ) (N n : ℕ) : mm1nLaw N ρ n ≤ ρ ^ n / ((N : ℝ) + 1) := by
  rcases le_or_gt n N with h | h
  · rw [mm1nLaw_of_le h]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    simpa using card_nsmul_le_sum (range (N + 1)) (fun k => ρ ^ k) 1 fun k _ => one_le_pow₀ hρ
  · rw [mm1nLaw_eq_zero_of_lt h]
    positivity

/-- **Infinite waiting room, unstable case.** For `ρ ≥ 1` every mass of the truncated geometric
law tends to `0` as `N → ∞`. -/
theorem tendsto_mm1nLaw_of_one_le (hρ : 1 ≤ ρ) (n : ℕ) :
    Tendsto (fun N => mm1nLaw N ρ n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => ρ ^ n / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun N => mm1nLaw_nonneg (zero_le_one.trans hρ) N n)
    (fun N => mm1nLaw_le_pow_div hρ N n) hlim

/-- For `ρ = 1` the mean of the truncated geometric law is `N / 2`. -/
theorem sum_mul_mm1nLaw_one (N : ℕ) :
    ∑ n ∈ range (N + 1), (n : ℝ) * mm1nLaw N 1 n = N / 2 := by
  rw [sum_congr rfl fun n hn => by rw [mm1nLaw_one (Nat.lt_succ_iff.1 (mem_range.1 hn))],
    ← sum_mul]
  have h' := sum_range_natCast_mul_two (R := ℝ) (N + 1)
  push_cast at h'
  field_simp
  linear_combination h'

/-- **Infinite waiting room, unstable case.** For `ρ ≥ 1` the mean of the truncated geometric
law tends to `+∞` as `N → ∞`. -/
theorem tendsto_sum_mul_mm1nLaw_of_one_le (hρ : 1 ≤ ρ) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), (n : ℝ) * mm1nLaw N ρ n) atTop atTop := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [sum_mul_mm1nLaw_one]
    exact tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  · -- For `ρ > 1` the mean is at least `N + 1 + ρ / (1 - ρ)`.
    refine tendsto_atTop_mono (fun N => ?_) (tendsto_atTop_add_const_right _ (ρ / (1 - ρ))
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    rw [sum_mul_mm1nLaw (by linarith) hρ.ne']
    have ht : 1 < ρ ^ (N + 1) := one_lt_pow₀ hρ N.succ_ne_zero
    have hle : (N : ℝ) + 1 ≤ -(((N : ℝ) + 1) * ρ ^ (N + 1) / (1 - ρ ^ (N + 1))) := by
      rw [show (1 : ℝ) - ρ ^ (N + 1) = -(ρ ^ (N + 1) - 1) by ring, div_neg, neg_neg,
        le_div_iff₀ (by linarith)]
      nlinarith
    linarith

/-- **Full system, light traffic.** For `0 ≤ ρ ≤ 1` the probability `mm1nLaw N ρ N` that the
system is full is at most `1 / (N + 1)`. -/
theorem mm1nLaw_self_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (N : ℕ) :
    mm1nLaw N ρ N ≤ ((N : ℝ) + 1)⁻¹ := by
  rw [mm1nLaw_of_le le_rfl, div_le_iff₀ (geom_sum_pos hρ0 N.succ_ne_zero), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  simpa [mul_comm] using card_nsmul_le_sum (range (N + 1)) (fun k => ρ ^ k) (ρ ^ N)
    fun k hk => pow_le_pow_of_le_one hρ0 hρ1 (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- **Full system, light traffic.** For `0 ≤ ρ ≤ 1` the probability that the system is full
tends to `0` as `N → ∞`. The hypothesis `0 ≤ ρ` is needed: at `ρ = -1` this probability
alternates between `1` and `0`. -/
theorem tendsto_mm1nLaw_self_of_le_one (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Tendsto (fun N => mm1nLaw N ρ N) atTop (𝓝 0) :=
  squeeze_zero (fun N => mm1nLaw_nonneg hρ0 N N) (mm1nLaw_self_le hρ0 hρ1)
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

/-- **Full system, heavy traffic.** For `ρ ≥ 1` the probability that the system is full tends to
`1 - 1 / ρ` as `N → ∞`; at `ρ = 1` the limit is `0`. -/
theorem tendsto_mm1nLaw_self_of_one_le (hρ : 1 ≤ ρ) :
    Tendsto (fun N => mm1nLaw N ρ N) atTop (𝓝 (1 - ρ⁻¹)) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simpa using tendsto_mm1nLaw_self_of_le_one zero_le_one le_rfl
  have hρ0 : ρ ≠ 0 := by positivity
  have hpow : Tendsto (fun N : ℕ => ρ⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)
  have hlim : Tendsto (fun N : ℕ => (1 - ρ) / (ρ⁻¹ ^ N - ρ)) atTop (𝓝 ((1 - ρ) / (0 - ρ))) :=
    tendsto_const_nhds.div (hpow.sub_const ρ) (by simpa using hρ0)
  rw [show (1 - ρ) / (0 - ρ) = 1 - ρ⁻¹ by field_simp; ring] at hlim
  refine hlim.congr fun N => ?_
  have h : (ρ ^ N)⁻¹ - ρ = (1 - ρ ^ (N + 1)) / ρ ^ N := by
    field_simp
    ring
  rw [mm1nLaw_of_ne_one hρ.ne' le_rfl, inv_pow, h, div_div_eq_mul_div]

end TauCeti
