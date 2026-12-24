/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Sqrt

/-!
# Cesàro means that tend to zero and sets of density one

The lemma of Koopman and von Neumann: for a bounded nonnegative sequence `a`, the
Cesàro means tend to `0` exactly when `a` tends to `0` along a set `J ⊆ ℕ` of density one, that is,
one with `#(J ∩ [0, N)) / N → 1`. For the implication from left to right, let `c N` be the supremum
of the Cesàro means from `N` on. Then `c` decreases to `0`, and `J = {n | a n ≤ √(c (n + 1))}`
works: if `n < N` is not in `J` then `a n > √(c N)`, so by Markov's inequality there are at most
`√(c N) N` such `n`.

## Main results

* `TauCeti.exists_density_one_of_tendsto_cesaro`: a nonnegative sequence that tends to `0` in
  Cesàro mean tends to `0` along a set of density one;
* `TauCeti.tendsto_cesaro_iff_exists_density_one`: the lemma of Koopman and von Neumann.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 1.20, for the statement of the lemma of Koopman and von Neumann; the proof here
  chooses the set of density one directly from the tails of the Cesàro means.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

/-- The density of the complement: `#(J ∩ [0, N)) / N` tends to `1` exactly when
`N⁻¹ ∑_{n < N} 1_{Jᶜ} n` tends to `0`. -/
private theorem tendsto_ncard_div_iff {J : Set ℕ} :
    Tendsto (fun N : ℕ ↦ ((J ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 1) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, Jᶜ.indicator (fun _ ↦ (1 : ℝ)) n)
        atTop (𝓝 0) := by
  classical
  have hcard (N : ℕ) : ((J ∩ Set.Iio N).ncard : ℝ) =
      N - ∑ n ∈ range N, Jᶜ.indicator (fun _ ↦ (1 : ℝ)) n := by
    have hset : J ∩ Set.Iio N = ((range N).filter (· ∈ J) : Finset ℕ) := by
      ext n
      simp [and_comm]
    have hsum : ∑ n ∈ range N, Jᶜ.indicator (fun _ ↦ (1 : ℝ)) n =
        ∑ n ∈ range N, (1 - if n ∈ J then (1 : ℝ) else 0) :=
      sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ J <;> simp [hn]
    rw [hset, Set.ncard_coe_finset, hsum, sum_sub_distrib, sum_boole]
    simp
  have heq : (fun N : ℕ ↦ 1 - ((J ∩ Set.Iio N).ncard : ℝ) / N) =ᶠ[atTop]
      fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, Jᶜ.indicator (fun _ ↦ (1 : ℝ)) n := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [hcard]
    field_simp
    ring
  rw [← tendsto_congr' heq]
  refine ⟨fun h ↦ by simpa using h.const_sub 1, fun h ↦ ?_⟩
  simpa using h.const_sub 1

/-- Markov's inequality: if `a n > r` for every `n < N` in `E`, and `a` has mean at most `r²` over
`n < N`, then at most `r N` of the numbers below `N` are in `E`. -/
private theorem inv_mul_sum_indicator_le {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    {N : ℕ} {E : Set ℕ} (hsum : ∑ n ∈ range N, a n ≤ N * r * r)
    (hE : ∀ n < N, n ∈ E → r < a n) :
    (N : ℝ)⁻¹ * ∑ n ∈ range N, E.indicator (fun _ ↦ (1 : ℝ)) n ≤ r := by
  refine inv_mul_le_of_le_mul₀ N.cast_nonneg hr ?_
  rcases hr.eq_or_lt with rfl | hpos
  · -- If `r = 0` then `a n = 0` for every `n < N`, so `E` has no element below `N`.
    rw [mul_zero] at hsum ⊢
    refine (sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (fun hnE ↦ ?_) _).le
    exact absurd ((hE n (mem_range.1 hn) hnE).trans_le (single_le_sum (fun m _ ↦ h0 m) hn))
      (not_lt.2 hsum)
  · refine le_of_mul_le_mul_right (le_trans ?_ hsum) hpos
    rw [sum_mul]
    refine sum_le_sum fun n hn ↦ ?_
    by_cases hnE : n ∈ E
    · simpa [hnE] using (hE n (mem_range.1 hn) hnE).le
    · simpa [hnE] using h0 n

/-- A nonnegative sequence that tends to `0` in Cesàro mean tends to `0` along a set of density
one. -/
theorem exists_density_one_of_tendsto_cesaro {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 0)) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ ↦ ((J ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 1) ∧
      Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0) := by
  set s : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n
  have hs0 (N : ℕ) : 0 ≤ s N := mul_nonneg (by positivity) (sum_nonneg fun n _ ↦ h0 n)
  have hbdd (N : ℕ) : BddAbove (Set.range fun k ↦ s (N + k)) :=
    h.bddAbove_range.mono (Set.range_subset_iff.2 fun k ↦ Set.mem_range_self _)
  -- `c N` is the supremum of the Cesàro means from `N` on.
  set c : ℕ → ℝ := fun N ↦ ⨆ k, s (N + k)
  have hsc {M N : ℕ} (hMN : M ≤ N) : s N ≤ c M := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
    exact le_ciSup (hbdd M) k
  have hc_anti {M N : ℕ} (hMN : M ≤ N) : c N ≤ c M :=
    ciSup_le fun k ↦ hsc (hMN.trans (Nat.le_add_right N k))
  have hclim : Tendsto (fun N ↦ √(c N)) atTop (𝓝 0) := by
    have : Tendsto c atTop (𝓝 0) := by
      refine (tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun N ↦ hε.trans_le ((hs0 N).trans
        (hsc le_rfl)), fun ε hε ↦ ?_⟩)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h.eventually_lt_const (half_pos hε))
      filter_upwards [eventually_ge_atTop N₀] with N hN
      exact (ciSup_le fun k ↦ (hN₀ _ (hN.trans (Nat.le_add_right N k))).le).trans_lt
        (half_lt_self hε)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp this
  refine ⟨{n | a n ≤ √(c (n + 1))}, tendsto_ncard_div_iff.2 ?_, ?_⟩
  · -- Markov's inequality for the numbers `n < N` with `a n > √(c N)`.
    refine squeeze_zero (fun N ↦ mul_nonneg (by positivity) (sum_nonneg fun n _ ↦
      Set.indicator_apply_nonneg fun _ ↦ zero_le_one)) (fun N ↦ ?_) hclim
    refine inv_mul_sum_indicator_le h0 (Real.sqrt_nonneg _) ?_ fun n hn hnJ ↦
      (Real.sqrt_le_sqrt (hc_anti hn)).trans_lt (not_le.1 hnJ)
    rw [mul_assoc, Real.mul_self_sqrt ((hs0 N).trans (hsc le_rfl))]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [← inv_mul_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))]
      exact hsc le_rfl
  · refine squeeze_zero' (.of_forall h0) (eventually_inf_principal.2 (.of_forall fun n hn ↦ hn)) ?_
    exact (hclim.comp (tendsto_add_atTop_nat 1)).mono_left inf_le_left

/-- **The lemma of Koopman and von Neumann.** For a bounded nonnegative sequence `a`, the Cesàro
means `N⁻¹ ∑_{n < N} a n` tend to `0` exactly when `a` tends to `0` along a set `J` of density one,
`#(J ∩ [0, N)) / N → 1`. -/
theorem tendsto_cesaro_iff_exists_density_one {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ n, a n ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 0) ↔
      ∃ J : Set ℕ, Tendsto (fun N : ℕ ↦ ((J ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 1) ∧
        Tendsto a (atTop ⊓ 𝓟 J) (𝓝 0) := by
  refine ⟨exists_density_one_of_tendsto_cesaro h0, fun ⟨J, hJ, ha⟩ ↦ ?_⟩
  -- The part of `a` on `J` tends to `0`, and the rest is bounded by `C` on a set of density `0`.
  have hin : Tendsto (J.indicator a) atTop (𝓝 0) := by
    refine (tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun n ↦
      hε.trans_le (Set.indicator_apply_nonneg fun _ ↦ h0 n), fun ε hε ↦ ?_⟩)
    filter_upwards [eventually_inf_principal.1 (ha.eventually_lt_const hε)] with n hn
    by_cases hnJ : n ∈ J
    · rw [Set.indicator_of_mem hnJ]
      exact hn hnJ
    · rwa [Set.indicator_of_notMem hnJ]
  have hlim := hin.cesaro.add ((tendsto_ncard_div_iff.1 hJ).const_mul C)
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun N ↦ mul_nonneg (by positivity) (sum_nonneg fun n _ ↦ h0 n))
    (fun N ↦ ?_) hlim
  rw [mul_left_comm C, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  by_cases hnJ : n ∈ J <;> simp [hnJ, hC n]

end TauCeti
