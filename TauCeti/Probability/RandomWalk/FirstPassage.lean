/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.RandomWalk.Reflection
import TauCeti.Algebra.Order.BigOperators.Sum.SubSumBound
import TauCeti.Analysis.SpecificLimits.CentralBinomial
import TauCeti.Probability.Process.HittingTime

/-!
# The first passage of the simple random walk to `1`

Let `S n = partialSum ξ n` be the position of a simple random walk and let
`τ ω = Function.hittingAfter (partialSum ξ · ω) {1} 0` be the first time at which the walk is
at `1`.

* `IsSimpleRandomWalk.aemeasurable_hittingAfter`: the hitting times of the walk are almost
  everywhere measurable.
* `IsSimpleRandomWalk.ae_hittingAfter_ne_top`: the walk reaches `1` almost surely.
* `IsSimpleRandomWalk.measure_hittingAfter_eq_eq_zero_of_even`: `P(τ = n) = 0` at an even time
  `n`, since `S n = 1` is impossible there.
* `IsSimpleRandomWalk.ae_exists_odd_hittingAfter_eq`: `τ` is finite and odd almost surely.
* `IsSimpleRandomWalk.measure_hittingAfter_eq_one_eq_inv_two` and
  `IsSimpleRandomWalk.measure_hittingAfter_eq_three_eq_inv_eight`: `P(τ = 1) = 1 / 2` and
  `P(τ = 3) = 1 / 8`.

The proof of almost-sure finiteness applies `IsSimpleRandomWalk.measure_forall_nonneg_eq` to the
negated walk: `S 1, ..., S (2 * m)` are all less than `1` with probability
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

/-- The hitting times of the simple random walk are almost everywhere measurable. -/
theorem IsSimpleRandomWalk.aemeasurable_hittingAfter (h : IsSimpleRandomWalk P ξ) (s : Set ℤ)
    (n : ℕ) : AEMeasurable (fun ω ↦ Function.hittingAfter (partialSum ξ · ω) s n) P :=
  aemeasurable_hittingAfter_of_isClosed
    (fun k ↦ (h.aemeasurable_partialSum k).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ continuous_of_discreteTopology) (isClosed_discrete s) n

/-- The simple random walk reaches `1` almost surely. -/
theorem IsSimpleRandomWalk.ae_hittingAfter_ne_top (h : IsSimpleRandomWalk P ξ) :
    ∀ᵐ ω ∂P, Function.hittingAfter (partialSum ξ · ω) {1} 0 ≠ ⊤ := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hstep : ∀ᵐ ω ∂P, ∀ i, ξ i ω ≤ 1 := ae_all_iff.2 fun i ↦
    (h.hasLaw i).ae_eq_one_or_eq_neg_one_of_signLaw.mono fun ω hω ↦ by omega
  -- Off a null set, a walk that never reaches `1` stays nonpositive up to time `2 * m`, so the
  -- negated walk stays nonnegative; this has probability `C(2m, m) / 4 ^ m`.
  have hle (m : ℕ) : P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = ⊤} ≤
      (m.centralBinom : ℝ≥0∞) / 4 ^ m := by
    rw [← h.neg.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div m,
      ← h.neg.measure_forall_nonneg_eq m]
    refine measure_mono_ae (hstep.mono fun ω hω hτ j _ ↦ ?_)
    rw [partialSum_neg, Pi.neg_apply, Pi.neg_apply]
    by_contra! hj
    obtain ⟨k, -, hk⟩ := exists_sum_range_eq_of_exists_le (x := fun i ↦ ξ i ω) zero_le_one hω
      ⟨j, le_rfl, by rw [← partialSum_apply]; omega⟩
    exact (Function.hittingAfter_eq_top_iff.1 hτ) k (Nat.zero_le k) (by rwa [partialSum_apply])
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have h0 : (P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = ⊤}).toReal ≤ 0 :=
    ge_of_tendsto' tendsto_centralBinom_div_four_pow fun m ↦ by
      simpa using ENNReal.toReal_mono (by simp) (hle m)
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

/-- The simple random walk first reaches `1` at an even time `n` with probability `0`. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_eq_zero_of_even (h : IsSimpleRandomWalk P ξ)
    {n : ℕ} (hn : Even n) : P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = n} = 0 := by
  -- The walk is not at `1` at an even time.
  refine measure_mono_null (fun ω hω ↦ ?_) (t := {ω | partialSum ξ n ω = 1})
    (h.measure_partialSum_eq_eq_zero_of_odd_add ((Int.even_natCast n).2 hn).add_one)
  rw [Set.mem_ofPred_eq] at hω
  exact (hittingAfter_eq_natCast_iff.1 hω).2.1

/-- The first time at which the simple random walk reaches `1` is finite and odd almost
surely. -/
theorem IsSimpleRandomWalk.ae_exists_odd_hittingAfter_eq (h : IsSimpleRandomWalk P ξ) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, Odd n ∧ Function.hittingAfter (partialSum ξ · ω) {1} 0 = n := by
  have hev : ∀ᵐ ω ∂P, ∀ n : ℕ, Even n → Function.hittingAfter (partialSum ξ · ω) {1} 0 ≠ n :=
    ae_all_iff.2 fun n ↦ by
      by_cases hn : Even n
      · exact (ae_iff.2 (by simpa using h.measure_hittingAfter_eq_eq_zero_of_even hn)).mono
          fun _ hω _ ↦ hω
      · exact ae_of_all _ fun _ hn' ↦ absurd hn' hn
  filter_upwards [h.ae_hittingAfter_ne_top, hev] with ω htop hω
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
  exact ⟨n, Nat.not_even_iff_odd.1 fun he ↦ hω n he hn.symm, hn.symm⟩

/-- The simple random walk first reaches `1` at time `1` with probability `1 / 2`. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_one_eq_inv_two (h : IsSimpleRandomWalk P ξ) :
    P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = 1} = 2⁻¹ := by
  have hset : {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = 1} =
      {ω | partialSum ξ 1 ω = 1} := by
    ext ω
    simpa using hittingAfter_eq_natCast_iff (u := partialSum ξ) (s := {1}) (m := 0) (n := 1)
      (ω := ω)
  rw [hset, h.measure_partialSum_eq]
  norm_num

/-- The simple random walk first reaches `1` at time `3` with probability `1 / 8`. -/
theorem IsSimpleRandomWalk.measure_hittingAfter_eq_three_eq_inv_eight
    (h : IsSimpleRandomWalk P ξ) :
    P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = 3} = 8⁻¹ := by
  classical
  have hset : {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = 3} =
      {ω | (fun i : Fin 3 ↦ ξ i ω) ∈
        {v : Fin 3 → ℤ | v 0 ≠ 1 ∧ v 0 + v 1 ≠ 1 ∧ v 0 + v 1 + v 2 = 1}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hiff : Function.hittingAfter (partialSum ξ · ω) {1} 0 = 3 ↔
        0 ≤ 3 ∧ partialSum ξ 3 ω ∈ ({1} : Set ℤ) ∧
          ∀ i ∈ Set.Ico 0 3, partialSum ξ i ω ∉ ({1} : Set ℤ) :=
      mod_cast hittingAfter_eq_natCast_iff (n := 3)
    rw [hiff]
    simp only [Nat.zero_le, true_and, Set.mem_Ico, Set.mem_singleton_iff, partialSum_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    constructor
    · rintro ⟨h3, hlt⟩
      refine ⟨?_, ?_, h3⟩
      · simpa using hlt 1 (by norm_num)
      · simpa [Finset.sum_range_succ] using hlt 2 (by norm_num)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3, fun j hj ↦ ?_⟩
      interval_cases j <;> simp_all [Finset.sum_range_succ]
  have hcard : (Finset.univ.filter fun ε : Fin 3 → ℤˣ ↦ (fun i ↦ (ε i : ℤ)) ∈
      {v : Fin 3 → ℤ | v 0 ≠ 1 ∧ v 0 + v 1 ≠ 1 ∧ v 0 + v 1 + v 2 = 1}).card = 1 := by
    decide
  rw [hset, h.measure_steps_mem_eq_card, hcard]
  norm_num

end TauCeti.Probability
