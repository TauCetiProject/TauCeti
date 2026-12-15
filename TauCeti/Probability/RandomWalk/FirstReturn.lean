/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.RandomWalk.Ballot
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.RandomWalk.Reflection

/-!
# Nonnegative paths and first returns of the simple random walk

Write `S n = partialSum ξ n` and let `R` be the first visit to zero at or after time one,
with value `⊤` if there is none. Two path events have the same probability as `S (2 * n) = 0`:

* staying nonnegative through time `2 * n`, the extreme case of spending all the steps
  above the axis,
* having `2 * n < R`, the tail of the first excursion length.

Since a return at an odd time has probability zero, consecutive even tails determine the
mass at every positive even time.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Lemma 4.9.3, equation (4.9.2) and the proof of Theorem 4.9.6.
-/

public section

open Finset MeasureTheory

namespace TauCeti.Probability.IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- At an even horizon, staying nonnegative has the same probability as ending at zero. -/
theorem measure_forall_nonneg_eq (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω} =
      P {ω | partialSum ξ (2 * n) ω = 0} := by
  have := (h.hasLaw 0).isProbabilityMeasure
  -- Apply the law of the maximum to the negated walk, then reflect at zero.
  have hmax := h.neg.measure_exists_le_partialSum (2 * n) 1
  have hzero (ω : Ω) : ∃ k ≤ 2 * n, 0 ≤ partialSum (-ξ) k ω := ⟨0, by simp, by simp⟩
  have hsym := h.neg.measure_exists_le_partialSum_and_two_mul_sub (2 * n) 0 (1 < ·)
  simp only [Nat.cast_zero, hzero, true_and, mul_zero, zero_sub] at hsym
  rw [Nat.cast_one, hsym] at hmax
  simp only [partialSum_neg, Pi.neg_apply, neg_neg] at hmax
  have hbad : {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω}ᶜ =
      {ω | ∃ k ≤ 2 * n, 1 ≤ -partialSum ξ k ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop, mem_Icc]
    refine exists_congr fun k ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · omega
  have hS := h.aemeasurable_partialSum (2 * n)
  have hneg : NullMeasurableSet {ω | 1 ≤ -partialSum ξ (2 * n) ω} P :=
    hS.nullMeasurable (MeasurableSet.of_discrete (s := {x : ℤ | 1 ≤ -x}))
  have hdisj : Disjoint {ω | 1 ≤ -partialSum ξ (2 * n) ω}
      {ω | 1 < partialSum ξ (2 * n) ω} := by
    rw [Set.disjoint_left]
    simp only [Set.mem_ofPred_eq]
    intro ω
    omega
  -- The two tails miss only zero, since the endpoint is even.
  have htails : {ω | 1 ≤ -partialSum ξ (2 * n) ω} ∪ {ω | 1 < partialSum ξ (2 * n) ω} =ᵐ[P]
      {ω | partialSum ξ (2 * n) ω = 0}ᶜ := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul (2 * n)] with ω hω
    obtain ⟨j, -, hj⟩ := hω
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  have hn : NullMeasurableSet {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω} P := by
    simp only [Set.ofPred_forall]
    exact .biInter (Set.to_countable _) fun j _ ↦
      (h.aemeasurable_partialSum j).nullMeasurable (MeasurableSet.of_discrete (s := Set.Ici 0))
  have he : NullMeasurableSet {ω | partialSum ξ (2 * n) ω = 0} P :=
    hS.nullMeasurableSet_preimage (measurableSet_singleton 0)
  rw [← hbad, ← measure_union₀' hneg hdisj.aedisjoint, measure_congr htails] at hmax
  rw [← compl_compl {ω | ∀ j ∈ Icc 1 (2 * n), 0 ≤ partialSum ξ j ω},
    prob_compl_eq_one_sub₀ hn.compl, hmax, ← prob_compl_eq_one_sub₀ he.compl, compl_compl]

/-- The tail of the first return time at an even horizon is the return probability
at that horizon, including time zero. -/
theorem measure_lt_hittingAfter_zero (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | (↑(2 * n) : WithTop ℕ) < Function.hittingAfter (partialSum ξ · ω) {0} 1} =
      P {ω | partialSum ξ (2 * n) ω = 0} := by
  rw [← h.measure_forall_ne_zero_eq]
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, ← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff]
  simp

/-- The first return to zero has probability zero at every odd time. -/
@[simp] theorem measure_hittingAfter_zero_eq_two_mul_add_one
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | Function.hittingAfter (partialSum ξ · ω) {0} 1 = 2 * (n : WithTop ℕ) + 1} = 0 := by
  refine measure_mono_null ?_ (h.measure_partialSum_two_mul_add_one_eq_zero n)
  intro ω hω
  have hcast : (↑(2 * n + 1) : WithTop ℕ) = 2 * n + 1 := by simp
  rw [Set.mem_ofPred_eq, ← hcast] at hω
  rw [Set.mem_ofPred_eq]
  have hmem := Function.hittingAfter_mem_of_ne_top (hω.trans_ne WithTop.coe_ne_top)
  rw [hω, Nat.cast_withTop, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- The probability of a first return at time `2 * n` is the drop in the return probability
from time `2 * (n - 1)` to time `2 * n`. At `n = 0` both sides vanish by the positive starting
time and truncated subtraction. -/
theorem measure_hittingAfter_zero_eq_two_mul (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | Function.hittingAfter (partialSum ξ · ω) {0} 1 = ↑(2 * n)} =
      P {ω | partialSum ξ (2 * (n - 1)) ω = 0} - P {ω | partialSum ξ (2 * n) ω = 0} := by
  have := (h.hasLaw 0).isProbabilityMeasure
  let R (ω : Ω) := Function.hittingAfter (partialSum ξ · ω) {0} 1
  have hpath : AEMeasurable (fun ω j ↦ partialSum ξ j ω) P :=
    .of_eval h.aemeasurable_partialSum
  have hR : AEMeasurable R P :=
    (measurable_hittingAfter_coord (measurableSet_singleton 0) 1).comp_aemeasurable hpath
  have hsub : {ω | ↑(2 * n) < R ω} ⊆ {ω | ↑(2 * (n - 1)) < R ω} := by
    simp only [Set.subset_def, Set.mem_ofPred_eq]
    exact fun _ hω ↦ lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hω
  have hodd : ∀ᵐ ω ∂P, R ω ≠ ↑(2 * (n - 1) + 1) := by
    simpa only [ae_iff, ne_eq, not_not, R, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using
      h.measure_hittingAfter_zero_eq_two_mul_add_one (n - 1)
  rw [← h.measure_lt_hittingAfter_zero, ← h.measure_lt_hittingAfter_zero,
    ← measure_sdiff hsub (hR.nullMeasurable measurableSet_Ioi) (measure_ne_top _ _)]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hodd] with ω hω
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, R] at hω ⊢
  cases he : Function.hittingAfter (partialSum ξ · ω) {0} 1 with
  | top => simp only [Nat.cast_withTop, WithTop.coe_lt_top, not_true_eq_false,
      and_false, WithTop.top_ne_coe, iff_self]
  | coe k =>
    have hstart := Function.start_le_hittingAfter (partialSum ξ · ω) {0} 1
    rw [he, WithTop.coe_le_coe] at hstart
    rw [he] at hω
    simp only [ne_eq, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_inj] at hω ⊢
    omega

end TauCeti.Probability.IsSimpleRandomWalk
