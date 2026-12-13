/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.LinearAlgebra.Matrix.BirthDeath
import TauCeti.Probability.ConditionalProbability

/-!
# The Engset law

A finite-source loss system has `M` sources and `c` servers and no waiting room. Each idle
source calls at rate `λ`, a call that finds every server busy is lost, and each busy server
finishes at rate `μ`. With `n` busy servers, `M - n` sources are idle, so the number of busy
servers is a birth–death chain on `{0, …, c}` with birth rates `(M - n) λ` (truncated at `0`, so
`c` may exceed `M`) and death rates `n μ`. Its stationary law depends only on the load `r = λ / μ`
per idle source: it is the **Engset law**

`engsetLaw M c r n = (M choose n) rⁿ / ∑_(k ≤ c) (M choose k) rᵏ` for `n ≤ c`, and `0` for `n > c`.

For `r = p / (1 - p)` with `p ∈ [0, 1)` it is Mathlib's binomial law `binomial M p` conditioned on
`{0, …, c}`, and for `c ≥ M` it is the binomial law itself. Weighting the Engset law with `M`
sources by the calling rate `M - n` of each state gives the Engset law with `M - 1` sources.

## Main definitions

* `TauCeti.engsetLaw M c r`: the Engset law with `M` sources, `c` servers and load `r`.

## Main results

* `TauCeti.engsetLaw_nonneg`, `TauCeti.sum_engsetLaw`: for `r ≥ 0`, `engsetLaw M c r` is a
  probability vector on `{0, …, c}`.
* `TauCeti.stationary_iff_eq_engsetLaw`: for `λ ≥ 0` and `μ > 0`, the Engset law with load `λ / μ`
  is the unique stationary probability vector of the birth–death generator with birth rates
  `(M - n) λ` and death rates `n μ`.
* `TauCeti.engsetLaw_eq_cond_binomial_real`: for `p ∈ [0, 1)`, the Engset law with load
  `p / (1 - p)` is the binomial law conditioned on `{0, …, c}`.
* `TauCeti.engsetLaw_eq_binomial_real`, `TauCeti.engsetLaw_div_eq_binomial_real`: for `c ≥ M` it
  is the binomial law itself, with `p = λ / (λ + μ)` for the load `λ / μ`.
* `TauCeti.mul_engsetLaw_div_sum_eq_engsetLaw_pred`: for `M ≥ 1` and `r ≥ 0`, the Engset law
  weighted by the calling rates `M - n` is the Engset law with `M - 1` sources.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, §10.1, equations (387)–(391), pp. 184–185 (the Engset law), and §10.2,
  equations (392)–(393), pp. 185–186 (the law seen by the calling sources).
-/

public noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti

/-- The **Engset law** with `M` sources, `c` servers and load `r` per idle source:
`(M choose n) rⁿ / ∑_(k ≤ c) (M choose k) rᵏ` for `n ≤ c`, and `0` for `n > c`. For `r ≥ 0` it is
the stationary law of the number of busy servers of the finite-source loss system. -/
def engsetLaw (M c : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  if n ≤ c then (M.choose n * r ^ n) / ∑ k ∈ range (c + 1), (M.choose k : ℝ) * r ^ k else 0

variable {M c n : ℕ} {r : ℝ}

/-- The Engset law is `(M choose n) rⁿ` over the normalizing sum on `{0, …, c}` and `0` beyond. -/
theorem engsetLaw_def (M c : ℕ) (r : ℝ) (n : ℕ) :
    engsetLaw M c r n =
      if n ≤ c then (M.choose n * r ^ n) / ∑ k ∈ range (c + 1), (M.choose k : ℝ) * r ^ k
      else 0 := by
  rw [engsetLaw]

/-- On the states `n ≤ c` the Engset law is `(M choose n) rⁿ` over the normalizing sum. -/
theorem engsetLaw_of_le (h : n ≤ c) :
    engsetLaw M c r n = (M.choose n * r ^ n) / ∑ k ∈ range (c + 1), (M.choose k : ℝ) * r ^ k := by
  simp [engsetLaw, h]

/-- The Engset law vanishes beyond the largest state `c`. -/
@[simp]
theorem engsetLaw_eq_zero_of_lt (h : c < n) : engsetLaw M c r n = 0 := by
  simp [engsetLaw, h.not_ge]

/-- The Engset law vanishes on the states with more busy servers than sources. -/
theorem engsetLaw_eq_zero_of_sources_lt (h : M < n) : engsetLaw M c r n = 0 := by
  rcases le_or_gt n c with hn | hn
  · rw [engsetLaw_of_le hn, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_div]
  · exact engsetLaw_eq_zero_of_lt hn

/-- For `r ≥ 0` the truncated binomial sum `∑_(k ≤ c) (M choose k) rᵏ` is positive: its term
`k = 0` is `1`. -/
theorem sum_range_choose_mul_pow_pos (hr : 0 ≤ r) (M c : ℕ) :
    0 < ∑ k ∈ range (c + 1), (M.choose k : ℝ) * r ^ k := by
  rw [sum_range_succ']
  simpa using add_pos_of_nonneg_of_pos (sum_nonneg fun k _ ↦ by positivity) one_pos

/-- For `r ≥ 0` every mass of the Engset law is nonnegative. -/
theorem engsetLaw_nonneg (hr : 0 ≤ r) (M c n : ℕ) : 0 ≤ engsetLaw M c r n := by
  rcases le_or_gt n c with h | h
  · rw [engsetLaw_of_le h]
    exact div_nonneg (by positivity) (sum_range_choose_mul_pow_pos hr M c).le
  · rw [engsetLaw_eq_zero_of_lt h]

/-- For `r ≥ 0` the Engset law is a probability vector on `{0, …, c}`. -/
theorem sum_engsetLaw (hr : 0 ≤ r) (M c : ℕ) : ∑ n ∈ range (c + 1), engsetLaw M c r n = 1 := by
  rw [sum_congr rfl fun n hn ↦ engsetLaw_of_le (Nat.lt_succ_iff.1 (mem_range.1 hn)), ← sum_div,
    div_self (sum_range_choose_mul_pow_pos hr M c).ne']

/-- For `r ≥ 0` every mass of the Engset law is at most `1`. -/
theorem engsetLaw_le_one (hr : 0 ≤ r) (M c n : ℕ) : engsetLaw M c r n ≤ 1 := by
  rcases le_or_gt n c with h | h
  · rw [← sum_engsetLaw hr M c]
    exact single_le_sum (fun k _ ↦ engsetLaw_nonneg hr M c k) (mem_range.2 (Nat.lt_succ_of_le h))
  · rw [engsetLaw_eq_zero_of_lt h]
    exact zero_le_one

/-- At load `0` the Engset law is the point mass at the empty state `0`. -/
@[simp]
theorem engsetLaw_zero_load (M c n : ℕ) : engsetLaw M c 0 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [engsetLaw_of_le (Nat.zero_le c), sum_range_succ']
  · simp only [hn.ne', ↓reduceIte]
    rcases le_or_gt n c with h | h
    · rw [engsetLaw_of_le h, zero_pow hn.ne', mul_zero, zero_div]
    · exact engsetLaw_eq_zero_of_lt h

/-! ### Stationarity -/

/-- The product weights of the finite-source birth–death generator, with birth rates `(M - n) λ`
and death rates `n μ`, are `(M choose n) (λ / μ)ⁿ`; for `μ = 0` both sides vanish beyond the
state `0`. -/
theorem productWeight_engset (l μ : ℝ) (n : ℕ) :
    productWeight (fun k ↦ ((M - k : ℕ) : ℝ) * l) (fun k ↦ (k : ℝ) * μ) n =
      M.choose n * (l / μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [productWeight_succ]
    have hc : ((M.choose (n + 1) : ℕ) : ℝ) * (n + 1) = M.choose n * ((M - n : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq M n
    have hn : (n + 1 : ℝ) ≠ 0 := n.cast_add_one_ne_zero
    rw [productWeight_succ, ih, Nat.cast_add_one,
      show ((M.choose (n + 1) : ℕ) : ℝ) = M.choose n * ((M - n : ℕ) : ℝ) / (n + 1) by
        rw [eq_div_iff hn, hc], pow_succ]
    field_simp

/-- **Stationary law of the Engset system.** With `M` sources, each idle source calling at rate
`λ ≥ 0`, and `c` servers of rate `μ > 0`, the Engset law with load `λ / μ` is the unique
stationary probability vector of the birth–death generator on `{0, …, c}` with birth rates
`(M - n) λ` and death rates `n μ`. The number of idle sources `M - n` is truncated at `0`, so `c`
may exceed `M`; the states above `M` then get mass `0`. -/
theorem stationary_iff_eq_engsetLaw {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 < μ) (π : Fin (c + 1) → ℝ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        π ᵥ* birthDeathGenerator c (fun k ↦ ((M - k : ℕ) : ℝ) * l) (fun k ↦ (k : ℝ) * μ) = 0) ↔
      π = fun i : Fin (c + 1) ↦ engsetLaw M c (l / μ) i := by
  rw [stationary_iff_eq_birthDeathLaw (fun k _ ↦ by positivity)
    (fun k hk _ ↦ mul_pos (by exact_mod_cast hk) hμ)]
  refine Eq.congr_right (funext fun i ↦ ?_)
  rw [birthDeathLaw_apply, engsetLaw_of_le (Nat.lt_succ_iff.1 i.isLt), productWeight_engset,
    Fin.sum_univ_eq_sum_range (fun m ↦ productWeight (fun k ↦ ((M - k : ℕ) : ℝ) * l)
      (fun k ↦ (k : ℝ) * μ) m) (c + 1)]
  simp_rw [productWeight_engset]

/-! ### The binomial form -/

/-- **The Engset law as a conditioned binomial law.** For `p ∈ [0, 1)` and `r = p / (1 - p)`, the
Engset law with `M` sources and `c` servers is Mathlib's binomial law `binomial M p` conditioned
on `{0, …, c}`: its mass at `n` is the binomial mass of `{n} ∩ {0, …, c}` divided by the binomial
mass of `{0, …, c}`. -/
theorem engsetLaw_eq_cond_binomial_real {p : I} (hp : (p : ℝ) ≠ 1) (M c n : ℕ) :
    engsetLaw M c (p / (1 - p)) n = (binomial M p)[|Set.Iic c].real {n} := by
  have h1p : (1 - p : ℝ) ≠ 0 := sub_ne_zero.mpr hp.symm
  -- In odds form, the binomial mass is `(1 - p)^M (M choose k) (p / (1 - p))^k` for every `k`.
  have hodds : ∀ k, (binomial M p).real {k} =
      (1 - p : ℝ) ^ M * (M.choose k * (p / (1 - p) : ℝ) ^ k) := by
    intro k
    rw [binomial_real_singleton]
    rcases le_or_gt k M with hk | hk
    · rw [div_pow, ← pow_sub_mul_pow (1 - (p : ℝ)) hk]
      field_simp
    · simp [Nat.choose_eq_zero_of_lt hk]
  rw [cond_real_apply .of_discrete, ← Finset.coe_Iic, ← sum_measureReal_singleton,
    ← Nat.range_succ_eq_Iic]
  simp_rw [hodds, ← mul_sum]
  rcases le_or_gt n c with h | h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (by simpa using h)), hodds,
      engsetLaw_of_le h, mul_div_mul_left _ _ (pow_ne_zero _ h1p)]
  · rw [engsetLaw_eq_zero_of_lt h, Set.inter_singleton_eq_empty.2 (by simpa using h),
      measureReal_empty, zero_div]

/-- **Many servers.** For `c ≥ M` and `p ∈ [0, 1)`, the Engset law with load `p / (1 - p)` is the
binomial law `binomial M p` itself. With the rates of `stationary_iff_eq_engsetLaw`, the load
`λ / μ` is `p / (1 - p)` for `p = λ / (λ + μ)`. -/
theorem engsetLaw_eq_binomial_real {p : I} (hp : (p : ℝ) ≠ 1) (hc : M ≤ c) (n : ℕ) :
    engsetLaw M c (p / (1 - p)) n = (binomial M p).real {n} := by
  -- `binomial M p` is carried by `{0, …, M} ⊆ {0, …, c}`
  have hc' : binomial M p (Set.Iic c)ᶜ = 0 := by
    rw [← mem_ae_iff]
    filter_upwards [ae_le_of_hasLaw_binomial HasLaw.id] with k hk
    exact Set.mem_Iic.2 (hk.trans hc)
  rw [engsetLaw_eq_cond_binomial_real hp, cond_real_apply .of_discrete, Set.inter_comm]
  simp [measureReal_def, measure_inter_conull hc', (prob_compl_eq_zero_iff .of_discrete).1 hc']

/-- **Many servers, in the rates of the system.** For `c ≥ M`, an idle-source calling rate
`λ ≥ 0` and a service rate `μ > 0`, the Engset law with load `λ / μ` is the binomial law
`binomial M p` with `p = λ / (λ + μ)`. -/
theorem engsetLaw_div_eq_binomial_real {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 < μ) (hc : M ≤ c) (n : ℕ) :
    engsetLaw M c (l / μ) n = (binomial M ⟨l / (l + μ), div_nonneg hl (by positivity),
      div_le_one_of_le₀ (by linarith) (by positivity)⟩).real {n} := by
  have hlμ : 0 < l + μ := by positivity
  rw [← engsetLaw_eq_binomial_real (by simpa [div_eq_one_iff_eq hlμ.ne'] using hμ.ne') hc]
  congr 1
  rw [Subtype.coe_mk, one_sub_div hlμ.ne', add_sub_cancel_left, div_div_div_cancel_right₀ hlμ.ne']

/-! ### The law seen by the calling sources -/

/-- **The Engset law weighted by the calling rates.** For `M ≥ 1` sources and `r ≥ 0`, weighting
the Engset law with `M` sources by the calling rate `M - n` of each state and normalizing gives the
Engset law with `M - 1` sources. For `c < M` its mass at the full state `c` is Engset's call
congestion. -/
theorem mul_engsetLaw_div_sum_eq_engsetLaw_pred (hM : 1 ≤ M) (hr : 0 ≤ r) (n : ℕ) :
    ((M - n : ℕ) : ℝ) * engsetLaw M c r n /
        ∑ m ∈ range (c + 1), ((M - m : ℕ) : ℝ) * engsetLaw M c r m =
      engsetLaw (M - 1) c r n := by
  -- `(M - k) (M choose k) = M (M - 1 choose k)`.
  have hchoose : ∀ k, ((M - k : ℕ) : ℝ) * M.choose k = M * (M - 1).choose k := by
    intro k
    have := Nat.choose_mul_succ_eq (M - 1) k
    rw [Nat.sub_add_cancel hM] at this
    exact_mod_cast (by rw [mul_comm, ← this, mul_comm] :
      (M - k) * M.choose k = M * (M - 1).choose k)
  have hS := (sum_range_choose_mul_pow_pos hr M c).ne'
  have hS' := (sum_range_choose_mul_pow_pos hr (M - 1) c).ne'
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : ∑ m ∈ range (c + 1), ((M - m : ℕ) : ℝ) * engsetLaw M c r m =
      M * (∑ k ∈ range (c + 1), ((M - 1).choose k : ℝ) * r ^ k) /
        ∑ k ∈ range (c + 1), (M.choose k : ℝ) * r ^ k := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [engsetLaw_of_le (Nat.lt_succ_iff.1 (mem_range.1 hm)), ← mul_div_assoc, ← mul_assoc,
      hchoose, mul_assoc]
  rw [hsum]
  rcases le_or_gt n c with h | h
  · rw [engsetLaw_of_le h, engsetLaw_of_le h, ← mul_div_assoc, ← mul_assoc, hchoose]
    field_simp
  · rw [engsetLaw_eq_zero_of_lt h, engsetLaw_eq_zero_of_lt h, mul_zero, zero_div]

/-! ### Examples

With three sources and three servers at unit load the Engset law is the binomial law
`(1/8, 3/8, 3/8, 1/8)`; with one server it is `(1/4, 3/4)`, and weighted by the calling rates it
becomes the Engset law `(1/3, 2/3)` with two sources. -/

example : engsetLaw 3 3 1 0 = 1 / 8 ∧ engsetLaw 3 3 1 1 = 3 / 8 := by
  norm_num [engsetLaw, sum_range_succ, Nat.choose]

example : engsetLaw 3 1 1 0 = 1 / 4 ∧ engsetLaw 3 1 1 1 = 3 / 4 := by
  norm_num [engsetLaw, sum_range_succ, Nat.choose]

example : engsetLaw 2 1 1 1 = 2 / 3 := by
  norm_num [engsetLaw, sum_range_succ, Nat.choose]

end TauCeti
