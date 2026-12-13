/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Combinatorics.Enumerative.Stirling.Surjection
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Covering every bin: the coupon collector's limit

Throw `N` balls independently and uniformly into `n` bins; an outcome is a map
`ω : Fin N → Fin n`, under the uniform law on all `n ^ N` maps. Every bin receives a ball exactly
when `ω` is surjective, that is, when the coupon collector's waiting time `T_n` for collecting all
`n` coupons is at most `N`.

By inclusion–exclusion over the set of empty bins, the probability that every bin is hit is
`∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N` for `n ≥ 1` (`uniformOn_real_surjective`). If
`N(n) = n log n + x n + o(n)`, the `k`-th term tends to `(-1)^k e^(-k x) / k!`, and the terms are
dominated by `M^k / k!` for some `M`, so by Tannery's theorem the probability tends to
`exp(-e^(-x))` (`tendsto_uniformOn_real_surjective`): this is the limit law
`P(T_n ≤ n log n + x n + o(n)) → exp(-e^(-x))` of the coupon collector. The same limit stated
with the bin counts `#{i | ω i = j} ≥ 1` is `tendsto_uniformOn_real_forall_one_le_card`.

## Main results

* `uniformOn_real_surjective`: the probability that `N` balls hit each of `n ≥ 1` bins is
  `∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`.
* `tendsto_uniformOn_real_surjective`: for `N(n) = n log n + x n + o(n)`, the probability that
  `N(n)` balls hit each of `n` bins tends to `exp(-e^(-x))`.
* `tendsto_uniformOn_real_forall_one_le_card`: the same limit for the event that every bin `j`
  holds at least one ball, `1 ≤ #{i | ω i = j}`.

## References

* P. Erdős and A. Rényi, *On a classical problem of probability theory*, Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 6 (1961), 215–220, formula (2) with `m = 1`.
-/

public section

open Filter Finset Real MeasureTheory ProbabilityTheory
open scoped Topology Nat

namespace TauCeti.Probability

/-- **Inclusion–exclusion for covering every bin.** For `n ≥ 1` bins, the probability that `N`
uniformly thrown balls hit every bin is `∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`. -/
theorem uniformOn_real_surjective {N n : ℕ} (hn : n ≠ 0) :
    (uniformOn (Set.univ : Set (Fin N → Fin n))).real {ω | Function.Surjective ω} =
      ∑ k ∈ range (n + 1), (-1) ^ k * n.choose k * (1 - k / n : ℝ) ^ N := by
  classical
  have hcard := card_surjective_eq_sum_choose (Fin N) (Fin n)
  simp only [Fintype.card_fin] at hcard
  have hset : {ω : Fin N → Fin n | Function.Surjective ω} =
      ((univ.filter fun ω : Fin N → Fin n ↦ Function.Surjective ω : Finset _) : Set _) := by
    ext; simp
  have hfilter : ((univ.filter fun ω : Fin N → Fin n ↦ Function.Surjective ω).card : ℝ) =
      ((Nat.card {f : Fin N → Fin n // Function.Surjective f} : ℤ) : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Int.cast_natCast]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [hset, Finset.uniformOn_univ_real_finset, hfilter, hcard, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [Finset.sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_div hn', div_pow, mul_div_assoc]

/-- The binomial term `C(n, k) (1 - k/n)^m` is at most `(n e^(-m/n))^k / k!` in absolute
value. -/
private theorem abs_choose_mul_one_sub_div_pow_le (n m k : ℕ) :
    |(n.choose k : ℝ) * (1 - k / n) ^ m| ≤ (n * exp (-(m / n))) ^ k / k ! := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases k with _ | k <;> simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbound : 0 ≤ (n * exp (-(m / n))) ^ k / k ! := by positivity
  rcases le_or_gt k n with hk | hk
  · have hk' : (k : ℝ) / n ≤ 1 := (div_le_one hn').2 (Nat.cast_le.2 hk)
    have h0 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 hk'
    have hexp : (1 - (k : ℝ) / n) ^ m ≤ exp (-(m / n)) ^ k := by
      calc (1 - (k : ℝ) / n) ^ m ≤ exp (-(k / n)) ^ m :=
            pow_le_pow_left₀ h0 (one_sub_le_exp_neg _) m
        _ = exp (-(m / n)) ^ k := by
          rw [← exp_natCast_mul, ← exp_natCast_mul]
          ring_nf
    rw [abs_of_nonneg (by positivity), mul_pow, mul_div_right_comm]
    exact mul_le_mul (Nat.choose_le_pow_div k n) hexp (by positivity) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, abs_zero]
    exact hbound

/-- If `(N(n) - n log n - x n)/n → 0`, then `n e^(-N(n)/n) → e^(-x)`. -/
private theorem tendsto_natCast_mul_exp_neg_div {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ n * exp (-(N n / n : ℝ))) atTop (𝓝 (exp (-x))) := by
  have h := (continuous_exp.tendsto _).comp (hN.neg.sub (tendsto_const_nhds (x := x)))
  rw [neg_zero, zero_sub] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [Function.comp_apply, show -(((N n : ℝ) - n * log n - x * n) / n) - x =
    log n + -(N n / n) by field_simp; ring, exp_add, exp_log hn']

/-- If `(N(n) - n log n - x n)/n → 0`, then `N(n)/n² → 0`, since
`N(n)/n² = (N(n)/n - log n - x)/n + log n/n + x/n`. -/
private theorem tendsto_div_sq {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (N n : ℝ) / n ^ 2) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    refine ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat).congr fun n ↦ ?_
    simp
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnat
  have h := (hN.mul hinv).add (hlog.add (hinv.const_mul x))
  rw [mul_zero, zero_add, mul_zero, add_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

/-- If `(N(n) - n log n - x n)/n → 0`, then for each fixed `k`,
`C(n, k) (1 - k/n)^(N n) → e^(-k x) / k!`. -/
private theorem tendsto_choose_mul_one_sub_div_pow {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) * (1 - k / n) ^ N n) atTop
      (𝓝 (exp (-x) ^ k / k !)) := by
  have ha := tendsto_natCast_mul_exp_neg_div hN
  have hN2 := tendsto_div_sq hN
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 ^ k / k !)) :=
    tendsto_choose_div_pow_of_tendsto_div
      (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
        (div_self (Nat.cast_ne_zero.2 hn)).symm)) (tendsto_inv_atTop_zero.comp hnat) k
  -- The correction factor `((1 - k/n) e^(k/n))^N` lies between `1 - N (k/n)²` and `1`.
  have h₂ : Tendsto (fun n : ℕ ↦ ((1 - k / n) * exp (k / n)) ^ N n) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) ^ 2 * ((N n : ℝ) / n ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hN2.const_mul ((k : ℝ) ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    all_goals filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    all_goals
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have ht : (k : ℝ) / n ≤ 1 := (div_le_one hn').2 (Nat.cast_le.2 (by omega))
      have ht0 : 0 ≤ (k : ℝ) / n := by positivity
    · have hsq : 1 - ((k : ℝ) / n) ^ 2 ≤ (1 - k / n) * exp (k / n) := by
        nlinarith [add_one_le_exp ((k : ℝ) / n)]
      calc 1 - (k : ℝ) ^ 2 * ((N n : ℝ) / n ^ 2) = 1 + (N n : ℝ) * (-((k : ℝ) / n) ^ 2) := by
            field_simp
            ring
        _ ≤ (1 + (-((k : ℝ) / n) ^ 2)) ^ N n := one_add_mul_le_pow (by nlinarith) _
        _ ≤ ((1 - k / n) * exp (k / n)) ^ N n :=
          pow_le_pow_left₀ (by nlinarith) (by linarith) _
    · refine pow_le_one₀ (by have := exp_pos ((k : ℝ) / n); nlinarith) ?_
      calc (1 - (k : ℝ) / n) * exp (k / n) ≤ exp (-(k / n)) * exp (k / n) :=
            mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _) (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hlim := (h₁.mul (ha.pow k)).mul h₂
  rw [one_pow, mul_one, one_div_mul_eq_div] at hlim
  refine hlim.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  field_simp
  have h1 : exp (-(k * N n / n : ℝ)) * exp (k * N n / n) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination ((n.choose k : ℝ) * (((n : ℝ) - k) / n) ^ N n) * h1

/-- **The coupon collector's limit** (Erdős–Rényi, formula (2) with `m = 1`). If
`N(n) = n log n + x n + o(n)`, the probability that `N(n)` balls thrown uniformly into `n` bins
hit every bin tends to `exp(-e^(-x))`. -/
theorem tendsto_uniformOn_real_surjective (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | Function.Surjective ω}) atTop (𝓝 (exp (-exp (-x)))) := by
  have hev : ∀ᶠ n : ℕ in atTop, n * exp (-(N n / n : ℝ)) ≤ exp (-x) + 1 :=
    (tendsto_natCast_mul_exp_neg_div hN).eventually (eventually_le_nhds (lt_add_one _))
  -- Tannery's theorem for the inclusion–exclusion sums.
  have hterm (k : ℕ) : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ k * n.choose k * (1 - k / n) ^ N n)
      atTop (𝓝 ((-exp (-x)) ^ k / k !)) := by
    have h := (tendsto_choose_mul_one_sub_div_pow hN k).const_mul ((-1 : ℝ) ^ k)
    rw [neg_pow (exp (-x)), mul_div_assoc]
    simpa only [mul_assoc] using h
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖(-1 : ℝ) ^ k * n.choose k * (1 - k / n) ^ N n‖ ≤ (exp (-x) + 1) ^ k / k ! := by
    filter_upwards [hev] with n hle k
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (abs_choose_mul_one_sub_div_pow_le n _ k).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (by positivity))
  have htsum := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial _)
    hterm hbound
  have hexp : ∑' k, (-exp (-x)) ^ k / (k ! : ℝ) = exp (-exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  rw [hexp] at htsum
  refine htsum.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  dsimp only
  rw [uniformOn_real_surjective hn]
  exact tsum_eq_sum fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero, zero_mul]

/-- **The coupon collector's limit, with bin counts.** If `N(n) = n log n + x n + o(n)`, the
probability that every one of `n` bins receives at least one of `N(n)` uniformly thrown balls,
`1 ≤ #{i | ω i = j}` for all `j`, tends to `exp(-e^(-x))`. -/
theorem tendsto_uniformOn_real_forall_one_le_card (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j, 1 ≤ #{i | ω i = j}}) atTop (𝓝 (exp (-exp (-x)))) := by
  refine (tendsto_uniformOn_real_surjective x hN).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.one_le_card, Finset.filter_nonempty_iff, mem_univ,
    true_and, Function.Surjective]

end TauCeti.Probability
