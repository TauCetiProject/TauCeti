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
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.Enumerative.Stirling.Surjection
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Covering every bin: the coupon collector's limit

Throw `N` balls independently and uniformly into `n` bins; an outcome is a map
`ω : Fin N → Fin n`, under the uniform law on all `n ^ N` maps. Every bin receives a ball exactly
when `ω` is surjective, that is, when the coupon collector's waiting time `T_n` for collecting all
`n` coupons is at most `N`.

By inclusion–exclusion over the set of empty bins, the probability that every bin is hit is
`∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N` for `n ≥ 1` (`uniformOn_real_surjective`, for maps from
any `N`-element type to any nonempty `n`-element type). If
`N(n) = n log n + x n + o(n)`, the `k`-th term tends to `(-1)^k e^(-k x) / k!`, and the terms are
dominated by `M^k / k!` for some `M`, so by Tannery's theorem the probability tends to
`exp(-e^(-x))` (`Real.tendsto_uniformOn_real_surjective`): this is the limit law
`P(T_n ≤ n log n + x n + o(n)) → exp(-e^(-x))` of the coupon collector. The same limit stated
with the bin counts `#{i | ω i = j} ≥ 1` is `Real.tendsto_uniformOn_real_forall_one_le_card`.

## Main results

* `TauCeti.Probability.uniformOn_real_surjective`: the probability that a uniform map from an
  `N`-element type to a nonempty `n`-element type is surjective is
  `∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`.
* `Real.tendsto_uniformOn_real_surjective`: for `N(n) = n log n + x n + o(n)`, the probability that
  `N(n)` balls hit each of `n` bins tends to `exp(-e^(-x))`.
* `Real.tendsto_uniformOn_real_forall_one_le_card`: the same limit for the event that every bin `j`
  holds at least one ball, `1 ≤ #{i | ω i = j}`.

## References

* P. Erdős and A. Rényi, *On a classical problem of probability theory*, Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 6 (1961), 215–220, formula (2) with `m = 1`.
-/

public section

open Filter Finset Real MeasureTheory ProbabilityTheory
open scoped Topology Nat

namespace TauCeti.Probability

/-- **Inclusion–exclusion for covering every bin.** For a finite type `α` of `N` balls and a
nonempty finite type `β` of `n` bins, the probability that uniformly thrown balls hit every bin is
`∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`. -/
theorem uniformOn_real_surjective {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set (α → β))).real {ω | Function.Surjective ω} =
      ∑ k ∈ range (Fintype.card β + 1), (-1) ^ k * (Fintype.card β).choose k *
        (1 - k / Fintype.card β : ℝ) ^ Fintype.card α := by
  have hn' : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_fun,
    Nat.card_eq_fintype_card (α := α), Nat.card_eq_fintype_card (α := β)]
  simp only [Set.mem_ofPred_eq]
  rw [← Int.cast_natCast, card_surjective_eq_sum_choose]
  push_cast
  rw [Finset.sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_div hn', div_pow, mul_div_assoc]

/-- If `(N(n) - n log n - x n)/n → 0`, then `n e^(-N(n)/n) → e^(-x)`. -/
private theorem tendsto_natCast_mul_exp_neg_div {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ n * exp (-(N n / n : ℝ))) atTop (𝓝 (exp (-x))) := by
  have h := (continuous_exp.tendsto _).comp (hN.neg.sub (tendsto_const_nhds (x := x)))
  rw [neg_zero, zero_sub] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  -- The exponent of the composite limit is `log n - N(n)/n`, so its exponential is
  -- `n e^(-N(n)/n)`.
  have hexponent : -(((N n : ℝ) - n * log n - x * n) / n) - x = log n + -(N n / n) := by
    field_simp
    ring
  rw [Function.comp_apply, hexponent, exp_add, exp_log hn']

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
  have h₁ := ProbabilityTheory.tendsto_choose_mul_pow_atTop k (tendsto_natCast_mul_exp_neg_div hN)
  -- The correction factor `((1 - k/n) e^(k/n))^N` tends to `1`, since `N (k/n)² → 0`.
  have h₂ : Tendsto (fun n : ℕ ↦ ((1 - k / n) * exp (k / n)) ^ N n) atTop (𝓝 1) := by
    refine Tendsto.one_sub_mul_exp_pow ?_
    have h := (tendsto_div_sq hN).mul_const ((k : ℝ) ^ 2)
    rw [zero_mul] at h
    exact h.congr fun n ↦ by rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  have hlim := h₁.mul h₂
  rw [mul_one] at hlim
  refine hlim.congr fun n ↦ ?_
  have hexp : exp (-(N n / n : ℝ)) ^ k * exp (k / n) ^ N n = 1 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_eq_one_iff]
    ring
  rw [mul_pow]
  linear_combination ((n.choose k : ℝ) * (1 - k / n) ^ N n) * hexp

/-- **The coupon collector's limit** (Erdős–Rényi, formula (2) with `m = 1`). If
`N(n) = n log n + x n + o(n)`, the probability that `N(n)` balls thrown uniformly into `n` bins
hit every bin tends to `exp(-e^(-x))`. -/
theorem _root_.Real.tendsto_uniformOn_real_surjective (x : ℝ) {N : ℕ → ℕ}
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
    have hsign : ‖(-1 : ℝ) ^ k * n.choose k * (1 - k / n) ^ N n‖ =
        |(n.choose k : ℝ) * (1 - k / n) ^ N n| := by simp [abs_mul, mul_assoc]
    rw [hsign]
    exact (n.abs_choose_mul_one_sub_div_pow_le _ k).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (by positivity))
  have htsum := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial _)
    hterm hbound
  have hexp : ∑' k, (-exp (-x)) ^ k / (k ! : ℝ) = exp (-exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  rw [hexp] at htsum
  refine htsum.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have : NeZero n := ⟨hn⟩
  simp only [uniformOn_real_surjective, Fintype.card_fin]
  exact tsum_eq_sum fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero, zero_mul]

/-- **The coupon collector's limit, with bin counts.** If `N(n) = n log n + x n + o(n)`, the
probability that every one of `n` bins receives at least one of `N(n)` uniformly thrown balls,
`1 ≤ #{i | ω i = j}` for all `j`, tends to `exp(-e^(-x))`. -/
theorem _root_.Real.tendsto_uniformOn_real_forall_one_le_card (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j, 1 ≤ #{i | ω i = j}}) atTop (𝓝 (exp (-exp (-x)))) := by
  refine (x.tendsto_uniformOn_real_surjective hN).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.one_le_card, Finset.filter_nonempty_iff, mem_univ,
    true_and, Function.Surjective]

end TauCeti.Probability
