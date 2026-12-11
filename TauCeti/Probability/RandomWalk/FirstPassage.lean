/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.RandomWalk.Reflection
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# The first passage of the simple random walk to `1`

Let `S n = partialSum ξ n` be the position of a simple random walk and let
`τ = hittingAfter (partialSum ξ) {1} 0` be the first time at which the walk is at `1`.

* `IsSimpleRandomWalk.ae_hittingAfter_ne_top`: the walk reaches `1` almost surely.
* `IsSimpleRandomWalk.measure_hittingAfter_eq_of_even`: `τ` is odd almost surely, since
  `S n = 1` is impossible at an even time `n`.
* `IsSimpleRandomWalk.measure_hittingAfter_eq_one` and
  `IsSimpleRandomWalk.measure_hittingAfter_eq_three`: `P(τ = 1) = 1 / 2` and `P(τ = 3) = 1 / 8`.

The proof of almost-sure finiteness uses the law of the maximum. By the symmetry of the walk,
the maximum of `S 0, ..., S (2 * m)` is less than `1` with probability at most
`P(S (2 * m) = 0) = C(2m, m) / 4 ^ m`, and this tends to `0`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

omit [MeasurableSpace Ω] in
/-- A walk from `0` with steps at most `1` that reaches `[1, ∞)` by time `k` is at `1` at some
time `j ≤ k`. -/
private theorem exists_partialSum_eq_one {ω : Ω} (hξ : ∀ i, ξ i ω ≤ 1) :
    ∀ k, 1 ≤ partialSum ξ k ω → ∃ j ≤ k, partialSum ξ j ω = 1
  | 0, hk => by simp at hk
  | k + 1, hk => by
    by_cases h : 1 ≤ partialSum ξ k ω
    · obtain ⟨j, hj, hj'⟩ := exists_partialSum_eq_one hξ k h
      exact ⟨j, by omega, hj'⟩
    · rw [partialSum_succ] at hk
      exact ⟨k + 1, le_rfl, by rw [partialSum_succ]; linarith [hξ k]⟩

omit [MeasurableSpace Ω] in
/-- The walk first reaches `1` at time `n` if it is at `1` at time `n` and not before. -/
private theorem hittingAfter_partialSum_eq_iff (ω : Ω) (n : ℕ) :
    hittingAfter (partialSum ξ) {1} 0 ω = n ↔
      partialSum ξ n ω = 1 ∧ ∀ j < n, partialSum ξ j ω ≠ 1 := by
  rw [← WithTop.coe_natCast, Nat.cast_id, le_antisymm_iff, hittingAfter_le_iff, ← not_lt,
    hittingAfter_lt_iff]
  constructor
  · rintro ⟨⟨j, hj, hj1⟩, hlt⟩
    obtain rfl : j = n := by
      by_contra hne
      exact hlt ⟨j, ⟨hj.1, lt_of_le_of_ne hj.2 hne⟩, hj1⟩
    exact ⟨hj1, fun k hk hk1 ↦ hlt ⟨k, ⟨Nat.zero_le k, hk⟩, hk1⟩⟩
  · rintro ⟨hn, hlt⟩
    exact ⟨⟨n, ⟨Nat.zero_le n, le_rfl⟩, hn⟩, fun ⟨k, hk, hk1⟩ ↦ hlt k hk.2 hk1⟩

/-- The walk reaches `1` by time `2 * m` with probability at least `1 - C(2m, m) / 4 ^ m`. -/
private theorem IsSimpleRandomWalk.one_le_measure_exists_le_partialSum_add
    (h : IsSimpleRandomWalk P ξ) (m : ℕ) :
    1 ≤ P {ω | ∃ k ≤ 2 * m, 1 ≤ partialSum ξ k ω} + (m.centralBinom : ℝ≥0∞) / 4 ^ m := by
  have := (h.hasLaw 0).isProbabilityMeasure
  -- The walk is symmetric: `S > 1` and `S < -1` have the same probability.
  have hsymm : P {ω | 1 < partialSum ξ (2 * m) ω} = P {ω | partialSum ξ (2 * m) ω < -1} := by
    have h0 := h.measure_exists_le_partialSum_and_two_mul_sub (2 * m) 0 (1 < ·)
    have hr (ω : Ω) : ∃ k ≤ 2 * m, (0 : ℤ) ≤ partialSum ξ k ω := ⟨0, by simp⟩
    simp only [Nat.cast_zero, mul_zero, zero_sub, hr, true_and] at h0
    rw [h0]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  have hcover : (Set.univ : Set Ω) ⊆ ({ω | 1 ≤ partialSum ξ (2 * m) ω} ∪
      {ω | partialSum ξ (2 * m) ω < -1}) ∪
      ({ω | partialSum ξ (2 * m) ω = 0} ∪ {ω | partialSum ξ (2 * m) ω = -1}) := by
    intro ω _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hodd : P {ω | partialSum ξ (2 * m) ω = -1} = 0 := by
    rw [h.measure_partialSum_eq]
    exact ite_eq_right fun hx ↦ by
      obtain ⟨r, hr⟩ := hx.2
      omega
  calc
    1 = P Set.univ := measure_univ.symm
    _ ≤ _ := (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add (measure_union_le _ _) (measure_union_le _ _)
    _ = _ := by
      have hmax := h.measure_exists_le_partialSum (2 * m) 1
      simp only [Nat.cast_one] at hmax
      rw [← hsymm, ← hmax, hodd, add_zero,
        h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]

/-- The simple random walk reaches `1` almost surely. -/
theorem IsSimpleRandomWalk.ae_hittingAfter_ne_top (h : IsSimpleRandomWalk P ξ) :
    ∀ᵐ ω ∂P, hittingAfter (partialSum ξ) {1} 0 ω ≠ ⊤ := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hstep : ∀ᵐ ω ∂P, ∀ i, ξ i ω ≤ 1 := ae_all_iff.2 fun i ↦ by
    rw [ae_iff, (h.hasLaw i).measure_eq (p := fun x : ℤ ↦ ¬ x ≤ 1) MeasurableSet.of_discrete,
      signLaw_apply]
    simp
  have hS (k : ℕ) : AEMeasurable (partialSum ξ k) P :=
    (aestronglyMeasurable_partialSum fun i _ ↦
      (h.hasLaw i).aemeasurable.aestronglyMeasurable).aemeasurable
  -- Off a null set, the event that `1` is never reached lies in the complement of each
  -- event `max_{k ≤ 2m} S k ≥ 1`, whose probability is at most `C(2m, m) / 4 ^ m`.
  have hle (m : ℕ) : P {ω | hittingAfter (partialSum ξ) {1} 0 ω = ⊤} ≤
      (m.centralBinom : ℝ≥0∞) / 4 ^ m := by
    have hA : NullMeasurableSet {ω | ∃ k ≤ 2 * m, 1 ≤ partialSum ξ k ω} P := by
      rw [show {ω | ∃ k ≤ 2 * m, 1 ≤ partialSum ξ k ω} =
          ⋃ k, ⋃ (_ : k ≤ 2 * m), partialSum ξ k ⁻¹' Set.Ici 1 by ext; simp]
      exact .iUnion fun k ↦ .iUnion fun _ ↦
        (hS k).nullMeasurable (MeasurableSet.of_discrete (s := Set.Ici 1))
    calc
      _ ≤ P {ω | ∃ k ≤ 2 * m, 1 ≤ partialSum ξ k ω}ᶜ := by
        refine measure_mono_ae (hstep.mono fun ω hω hτ hA ↦ ?_)
        obtain ⟨k, -, hk⟩ := hA
        obtain ⟨j, -, hj⟩ := exists_partialSum_eq_one hω k hk
        exact (hittingAfter_eq_top_iff.1 hτ) j (Nat.zero_le j) hj
      _ = 1 - P {ω | ∃ k ≤ 2 * m, 1 ≤ partialSum ξ k ω} := prob_compl_eq_one_sub₀ hA
      _ ≤ _ := tsub_le_iff_left.2 (h.one_le_measure_exists_le_partialSum_add m)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have h0 : (P {ω | hittingAfter (partialSum ξ) {1} 0 ω = ⊤}).toReal ≤ 0 :=
    ge_of_tendsto' tendsto_centralBinom_div_four_pow fun m ↦ by
      simpa using ENNReal.toReal_mono (by simp) (hle m)
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

/-- The simple random walk is not at `1` at an even time, so it does not first reach `1` at an
even time. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_of_even (h : IsSimpleRandomWalk P ξ) {n : ℕ}
    (hn : Even n) : P {ω | hittingAfter (partialSum ξ) {1} 0 ω = n} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (t := {ω | partialSum ξ n ω = 1}) ?_
  · have hmem := hittingAfter_mem_set_of_ne_top (hω.symm ▸ WithTop.coe_ne_top :
      hittingAfter (partialSum ξ) {1} 0 ω ≠ ⊤)
    rw [show hittingAfter (partialSum ξ) {1} 0 ω = n from hω] at hmem
    exact hmem
  · rw [h.measure_partialSum_eq]
    exact ite_eq_right fun hx ↦ by
      obtain ⟨r, hr⟩ := hx.2
      obtain ⟨s, hs⟩ := hn
      omega

/-- The simple random walk first reaches `1` at time `1` with probability `1 / 2`. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_one (h : IsSimpleRandomWalk P ξ) :
    P {ω | hittingAfter (partialSum ξ) {1} 0 ω = 1} = 2⁻¹ := by
  have hset : {ω | hittingAfter (partialSum ξ) {1} 0 ω = 1} = {ω | partialSum ξ 1 ω = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, hittingAfter_partialSum_eq_iff]
    simp
  rw [hset, h.measure_partialSum_eq]
  norm_num

/-- The simple random walk first reaches `1` at time `3` with probability `1 / 8`. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_three (h : IsSimpleRandomWalk P ξ) :
    P {ω | hittingAfter (partialSum ξ) {1} 0 ω = 3} = 8⁻¹ := by
  classical
  have hset : {ω | hittingAfter (partialSum ξ) {1} 0 ω = 3} = {ω | (fun i : Fin 3 ↦ ξ i ω) ∈
      {v : Fin 3 → ℤ | v 0 ≠ 1 ∧ v 0 + v 1 ≠ 1 ∧ v 0 + v 1 + v 2 = 1}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [show (3 : WithTop ℕ) = ((3 : ℕ) : WithTop ℕ) from rfl, hittingAfter_partialSum_eq_iff]
    simp only [partialSum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    constructor
    · rintro ⟨h3, hlt⟩
      refine ⟨?_, ?_, h3⟩
      · simpa using hlt 1 (by norm_num)
      · simpa [Finset.sum_range_succ] using hlt 2 (by norm_num)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3, fun j hj ↦ ?_⟩
      interval_cases j <;> simp_all [Finset.sum_range_succ]
  rw [hset, h.measure_steps_mem_eq_card,
    show (Finset.univ.filter fun ε : Fin 3 → ℤˣ ↦ (fun i ↦ (ε i : ℤ)) ∈
      {v : Fin 3 → ℤ | v 0 ≠ 1 ∧ v 0 + v 1 ≠ 1 ∧ v 0 + v 1 + v 2 = 1}).card = 1 by decide]
  norm_num

end TauCeti.Probability
