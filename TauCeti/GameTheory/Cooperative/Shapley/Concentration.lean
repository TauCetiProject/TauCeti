/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.PermutationSampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding

/-!
# Confidence bounds for Shapley permutation sampling

For a fixed player whose marginal contributions lie in `[a, b]`, draw `m` independent
uniform orders of the players. Each sample has the same weight, so the probability of
a deviation is the number of samples exhibiting it divided by `(n!) ^ m`, where `n` is
the number of players.

`TauCeti.card_filter_le_abs_permutationEstimator_sub_div_le` bounds the fraction with
absolute error at least `ε` by `2 * exp (-2 * m * ε ^ 2 / (b - a) ^ 2)`.
`TauCeti.card_filter_le_abs_permutationEstimator_sub_div_le_of_le` gives a sufficient
sample size for this fraction to be at most `δ`.

## References

* S. Maleki, L. Tran-Thanh, G. Hines, T. Rahwan and A. Rogers, *Bounding the estimation
  error of sampling-based Shapley value approximation*, arXiv:1306.4265 (2013), §§3.3, 4.2.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

/-- Upper-tail Hoeffding bound for the mean of independent uniform samples from a
nonempty finite type. -/
private theorem card_filter_le_sampleMean_sub_div_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (m : ℕ) {a b ε : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    (#{s : Fin m → Ω | ε ≤ (∑ k, f (s k)) / m -
      (∑ x, f x) / Fintype.card Ω} : ℝ) / (Fintype.card Ω : ℝ) ^ m ≤
      Real.exp (-2 * m * ε ^ 2 / (b - a) ^ 2) := by
  have h := Probability.ncard_setOf_sum_sub_mean_ge_le_card_mul_exp
    (Ω := fun _ : Fin m ↦ Ω) (fun _ ↦ f) (a := fun _ ↦ a) (b := fun _ ↦ b)
    (fun _ σ ↦ hf σ) (mul_nonneg (Nat.cast_nonneg m) hε)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    sum_const, card_univ, nsmul_eq_mul] at h
  have hcount :
      (#{s : Fin m → Ω | (m : ℝ) * ε ≤
        ∑ k, (f (s k) - (∑ x : Ω, f x) / Fintype.card Ω)} : ℝ) ≤
        (Fintype.card Ω : ℝ) ^ m *
          Real.exp (-2 * ((m : ℝ) * ε) ^ 2 / (m * (b - a) ^ 2)) := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    exact h
  -- Multiplying the deviation by m gives the centered sum, also for an empty sample.
  refine le_trans (b := (#{s : Fin m → Ω | (m : ℝ) * ε ≤
    ∑ k, (f (s k) - (∑ x : Ω, f x) / Fintype.card Ω)} : ℝ) / (Fintype.card Ω : ℝ) ^ m) ?_ ?_
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (monotone_filter_right _ ?_))) (by positivity)
    intro s _ hs
    have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)
    rw [mul_sub] at hm
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne m 0 with rfl | hm'
    · simp
    rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)] at hm
    exact hm
  · rw [div_le_iff₀ (by positivity)]
    refine hcount.trans_eq ?_
    have he : -2 * ((m : ℝ) * ε) ^ 2 / (m * (b - a) ^ 2) =
        -2 * m * ε ^ 2 / (b - a) ^ 2 := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rw [show -2 * ((m : ℝ) * ε) ^ 2 = m * (-2 * m * ε ^ 2) by ring,
        mul_div_mul_left _ _ (by positivity)]
    rw [he, mul_comm]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (v : Finset ι → ℝ) (m : ℕ) (i : ι) {a b ε δ : ℝ}

/-- **Upper tail of the Shapley estimator.** The fraction of samples for which the estimate
exceeds the Shapley value by at least `ε ≥ 0` satisfies Hoeffding's bound. -/
theorem card_filter_le_permutationEstimator_sub_div_le
    (hv : ∀ S, i ∉ S → v (insert i S) - v S ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    (#{s : Fin m → ι ≃ Fin (Fintype.card ι) |
      ε ≤ permutationEstimator v s i - shapleyValue v i} : ℝ) / ((Fintype.card ι)! : ℝ) ^ m ≤
      Real.exp (-2 * m * ε ^ 2 / (b - a) ^ 2) := by
  let Ω := ι ≃ Fin (Fintype.card ι)
  have : Nonempty Ω := ⟨Fintype.equivFin ι⟩
  have hcard : Fintype.card Ω = (Fintype.card ι)! := Fintype.card_equiv (Fintype.equivFin ι)
  let f (σ : Ω) := marginalVector v σ i
  have hf (σ : Ω) : f σ ∈ Set.Icc a b := by
    simp only [f, marginalVector_apply]
    exact hv _ (by simp)
  have hmean : (∑ σ : Ω, f σ) / (Fintype.card ι).factorial = shapleyValue v i := by
    simp only [f]
    exact (shapleyValue_eq_sum_marginalVector v i).symm
  have h := card_filter_le_sampleMean_sub_div_le f m hf hε
  rw [hcard, hmean] at h
  simpa only [f, permutationEstimator_def] using h

/-- **Lower tail of the Shapley estimator.** The fraction of samples for which the estimate
falls short of the Shapley value by at least `ε ≥ 0` satisfies the same bound. -/
theorem card_filter_le_shapleyValue_sub_permutationEstimator_div_le
    (hv : ∀ S, i ∉ S → v (insert i S) - v S ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    (#{s : Fin m → ι ≃ Fin (Fintype.card ι) |
      ε ≤ shapleyValue v i - permutationEstimator v s i} : ℝ) / ((Fintype.card ι)! : ℝ) ^ m ≤
      Real.exp (-2 * m * ε ^ 2 / (b - a) ^ 2) := by
  -- Negating the game interchanges the two tails and preserves the interval width.
  have hneg : ∀ S, i ∉ S → (-v) (insert i S) - (-v) S ∈ Set.Icc (-b) (-a) := by
    intro S hi
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub]
    exact ⟨neg_le_neg (hv S hi).2, neg_le_neg (hv S hi).1⟩
  simpa only [permutationEstimator_neg, shapleyValue_neg, Pi.neg_apply, neg_sub_neg] using
    card_filter_le_permutationEstimator_sub_div_le (-v) m i hneg hε

/-- **Two-sided Hoeffding bound for Shapley permutation sampling.** If the marginal
contributions of player `i` lie in `[a, b]`, the fraction of samples with absolute error at
least `ε ≥ 0` is at most twice the one-sided bound. This includes the empty sample and the
case `a = b`, where the right hand side is `2`. -/
theorem card_filter_le_abs_permutationEstimator_sub_div_le
    (hv : ∀ S, i ∉ S → v (insert i S) - v S ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    (#{s : Fin m → ι ≃ Fin (Fintype.card ι) |
      ε ≤ |permutationEstimator v s i - shapleyValue v i|} : ℝ) / ((Fintype.card ι)! : ℝ) ^ m ≤
      2 * Real.exp (-2 * m * ε ^ 2 / (b - a) ^ 2) := by
  classical
  simp_rw [le_abs, neg_sub]
  rw [filter_or, two_mul]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _))
    (by positivity)).trans ?_
  rw [Nat.cast_add, add_div]
  exact add_le_add (card_filter_le_permutationEstimator_sub_div_le v m i hv hε)
    (card_filter_le_shapleyValue_sub_permutationEstimator_div_le v m i hv hε)

/-- **Sample size for a prescribed error probability.** For positive `ε` and `δ` and
distinct endpoints, at least
`(b - a) ^ 2 * log (2 / δ) / (2 * ε ^ 2)` draws suffice to make the fraction of samples with
absolute error at least `ε` at most `δ`. -/
theorem card_filter_le_abs_permutationEstimator_sub_div_le_of_le
    (hv : ∀ S, i ∉ S → v (insert i S) - v S ∈ Set.Icc a b) (hab : a ≠ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hm : (b - a) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ m) :
    (#{s : Fin m → ι ≃ Fin (Fintype.card ι) |
      ε ≤ |permutationEstimator v s i - shapleyValue v i|} : ℝ) / ((Fintype.card ι)! : ℝ) ^ m ≤
      δ := by
  refine (card_filter_le_abs_permutationEstimator_sub_div_le v m i hv hε.le).trans ?_
  apply (Real.log_le_log_iff (by positivity) hδ).mp
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hscale : Real.log 2 - Real.log δ ≤ 2 * m * ε ^ 2 / (b - a) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm))).2
    rw [div_le_iff₀ (by positivity), Real.log_div (by norm_num) hδ.ne'] at hm
    convert hm using 1 <;> ring
  rw [show -2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2 =
      -(2 * m * ε ^ 2 / (b - a) ^ 2) by ring]
  linarith

end TauCeti
