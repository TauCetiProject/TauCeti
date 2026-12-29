/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Compositions and the exponential series

The sum over all compositions `c = (c₁, …, c_k)`, of all numbers, of the weights
`w c₁ ⋯ w c_k / k!` is `exp (∑ i, w i)`, where `k` is the number of parts. This file proves the
inequality for the compositions of the numbers `j ≤ J` into at least two parts, which form a finite
sum. Such sums occur in recursions that come from the composition of formal flows, for example in
the modified equation of a numerical method.

## Main results

* `TauCeti.sum_composition_two_le_length_le_exp`: for weights `w ≥ 0` on `{1, …, J}` of sum `S`, the
  compositions of the numbers `1 ≤ j ≤ J` with at least two parts contribute at most
  `exp S - 1 - S`.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

/-- A sum over lists of length `k` with entries in `s` of the products of the weights of the entries
is at most the `k`-th power of the total weight of `s`. -/
private theorem sum_prod_map_le_pow {T : Finset (List ℕ)} {s : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hT : ∀ l ∈ T, l.length = k ∧ ∀ i ∈ l, i ∈ s) :
    ∑ l ∈ T, (l.map w).prod ≤ (∑ i ∈ s, w i) ^ k := by
  have hsub : T ⊆ (Fintype.piFinset fun _ : Fin k ↦ s).map ⟨List.ofFn, List.ofFn_injective⟩ := by
    intro l hl
    obtain ⟨rfl, hmem⟩ := hT l hl
    exact mem_map.2 ⟨l.get, by simpa using fun i ↦ hmem _ (l.get_mem i), List.ofFn_get l⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun l hl _ ↦ ?_).trans_eq ?_
  · obtain ⟨p, hp, rfl⟩ := mem_map.1 hl
    refine List.prod_nonneg fun a ha ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨n, rfl⟩ := (List.mem_ofFn' _ _).1 hi
    exact hw _ (Fintype.mem_piFinset.1 hp n)
  · simp [sum_pow', List.map_ofFn, List.prod_ofFn]

/-- **Compositions and the exponential series.** Let `w ≥ 0` be weights on `{1, …, J}`. The sum of
`w c₁ ⋯ w c_k / k!` over the compositions `c = (c₁, …, c_k)` of the numbers `1 ≤ j ≤ J` with `k ≥ 2`
parts is at most `exp S - 1 - S`, where `S = ∑ i, w i`. -/
theorem sum_composition_two_le_length_le_exp {w : ℕ → ℝ} {J : ℕ}
    (hw : ∀ i ∈ Icc 1 J, 0 ≤ w i) :
    ∑ j ∈ Icc 1 J, ∑ c : Composition j with 2 ≤ c.length,
        (c.length ! : ℝ)⁻¹ * (c.blocks.map w).prod ≤
      Real.exp (∑ i ∈ Icc 1 J, w i) - 1 - ∑ i ∈ Icc 1 J, w i := by
  set S := ∑ i ∈ Icc 1 J, w i
  have hS : 0 ≤ S := sum_nonneg hw
  -- Sort the compositions by their length `k`.
  have hfib : ∀ j ∈ Icc 1 J, ∑ c : Composition j with 2 ≤ c.length,
      (c.length ! : ℝ)⁻¹ * (c.blocks.map w).prod =
        ∑ k ∈ Ico 2 (J + 1), ∑ c : Composition j with c.length = k,
          (k ! : ℝ)⁻¹ * (c.blocks.map w).prod := fun j hj ↦ by
    rw [← sum_fiberwise_of_maps_to (g := Composition.length) (t := Ico 2 (J + 1))]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [filter_filter]
      refine sum_congr (filter_congr fun c _ ↦ ?_) fun c hc ↦ by rw [(mem_filter.1 hc).2]
      have := mem_Ico.1 hk
      lia
    · intro c hc
      have := c.length_le
      have := (mem_filter.1 hc).2
      have := mem_Icc.1 hj
      exact mem_Ico.2 (by lia)
  have hlen (k : ℕ) : ∑ j ∈ Icc 1 J, ∑ c : Composition j with c.length = k,
      (c.blocks.map w).prod ≤ S ^ k := by
    rw [sum_sigma']
    have hinj : Set.InjOn (fun p : Σ j, Composition j ↦ p.2.blocks) Set.univ := by
      rintro ⟨j, c⟩ - ⟨j', c'⟩ - h
      obtain rfl : j = j' := by rw [← c.blocks_sum, ← c'.blocks_sum]; exact congrArg _ h
      exact congrArg _ (Composition.ext h)
    rw [← sum_image (f := fun l : List ℕ ↦ (l.map w).prod) (hinj.mono (Set.subset_univ _))]
    refine sum_prod_map_le_pow hw fun l hl ↦ ?_
    obtain ⟨⟨j, c⟩, hc, rfl⟩ := mem_image.1 hl
    simp only [mem_sigma, mem_Icc, mem_filter, mem_univ, true_and] at hc
    refine ⟨hc.2, fun i hi ↦ mem_Icc.2 ⟨c.one_le_blocks hi, ?_⟩⟩
    exact (List.single_le_sum (by simp) i hi).trans (c.blocks_sum.trans_le hc.1.2)
  have hexp := Real.sum_le_exp_of_nonneg hS (J + 1 + 1)
  rw [sum_congr rfl hfib, sum_comm]
  calc _ ≤ ∑ k ∈ Ico 2 (J + 1), S ^ k / k ! := sum_le_sum fun k _ ↦ by
        simp_rw [← mul_sum]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hlen k) (by positivity)
    _ ≤ ∑ k ∈ Ico 2 (J + 1 + 1), S ^ k / k ! :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by lia)) fun _ _ _ ↦ by positivity
    _ ≤ Real.exp S - 1 - S := by
        rw [sum_Ico_eq_sub _ (by lia)]
        simp only [sum_range_succ, sum_range_zero] at hexp ⊢
        norm_num at hexp ⊢
        linarith

end TauCeti
