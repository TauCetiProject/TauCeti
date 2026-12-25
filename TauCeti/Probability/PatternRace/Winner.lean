/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Race

/-!
# The winner of a race between patterns

In the race between the patterns `A i`, started from a history `h` and run along the letters
`X 0, X 1, …`, the event `firstWins A h X i` says that the race ends and that `A i` is a suffix of
the word seen when it ends. Some pattern wins exactly when the race ends. If no pattern is a
suffix of another one, two patterns cannot win at the same time.

The probabilities of these events are the unknowns of Li's linear system.

## Main definitions

* `TauCeti.Probability.PatternRace.firstWins`: the event that a given pattern wins the race.

## Main statements

* `TauCeti.Probability.PatternRace.mem_firstWins_iff`: `A i` wins iff it is a suffix of the word
  seen after some `n ≥ 1` draws, and no pattern is a suffix after `m` draws for `1 ≤ m < n`.
* `TauCeti.Probability.PatternRace.iUnion_firstWins`: some pattern wins iff the race ends.
* `TauCeti.Probability.PatternRace.pairwise_disjoint_firstWins`: the winner is unique if no
  pattern is a suffix of another one.
* `TauCeti.Probability.PatternRace.measureReal_firstWins_pos`: from the empty history, a pattern
  whose letters have positive probability and which has no other pattern as a factor wins with
  positive probability.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability.PatternRace

variable {α Ω ι : Type*} {A : ι → List α} {h : List α} {X : ℕ → Ω → α} {ω : Ω} {i : ι}

variable (A h X i) in
/-- The event that the pattern `A i` wins the race between the patterns `A`, started from the
history `h`: the race ends, and `A i` is a suffix of the word seen when it ends. -/
def firstWins : Set Ω :=
  {ω | raceTime A h X ω ≠ ⊤ ∧ A i <:+ observed h X ω (raceTime A h X ω).toNat}

/-- The pattern `A i` wins iff the race ends and `A i` is a suffix of the word seen when it
ends. -/
theorem mem_firstWins :
    ω ∈ firstWins A h X i ↔
      raceTime A h X ω ≠ ⊤ ∧ A i <:+ observed h X ω (raceTime A h X ω).toNat :=
  Iff.rfl

/-- The pattern `A i` wins iff it is a suffix of the word seen after some `n ≥ 1` draws, and no
pattern is a suffix of the word seen after `m` draws for any `1 ≤ m < n`. -/
theorem mem_firstWins_iff :
    ω ∈ firstWins A h X i ↔ ∃ n, 1 ≤ n ∧ A i <:+ observed h X ω n ∧
      ∀ m, 1 ≤ m → m < n → ∀ j, ¬ A j <:+ observed h X ω m := by
  rw [mem_firstWins]
  constructor
  · rintro ⟨hτ, hi⟩
    have hcoe := ENat.natCast_toNat hτ
    refine ⟨_, Nat.cast_le.1 (one_le_raceTime.trans_eq hcoe.symm), hi, fun m hm hmτ ↦ ?_⟩
    exact lt_raceTime_iff.1 ((Nat.cast_lt.2 hmτ).trans_eq hcoe) m hm le_rfl
  · rintro ⟨n, hn, hi, hlt⟩
    have hτ : raceTime A h X ω = n := by
      refine (raceTime_le hn hi).antisymm (not_lt.1 fun hτn ↦ ?_)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hτn.ne_top
      obtain ⟨m, hm, hmk, j, hj⟩ := raceTime_le_iff.1 hk.ge
      exact hlt m hm (hmk.trans_lt (Nat.cast_lt.1 (hk.trans_lt hτn))) j hj
    rw [hτ, ENat.toNat_natCast]
    exact ⟨ENat.natCast_ne_top n, hi⟩

/-- Some pattern wins the race iff the race ends. -/
@[simp]
theorem iUnion_firstWins : ⋃ i, firstWins A h X i = {ω | raceTime A h X ω ≠ ⊤} := by
  ext ω
  simp only [Set.mem_iUnion, mem_firstWins, exists_and_left, Set.mem_ofPred_eq,
    and_iff_left_iff_imp]
  exact exists_isSuffix_observed_raceTime

/-- If no pattern is a suffix of another one, at most one pattern wins the race. -/
theorem pairwise_disjoint_firstWins (hsuf : Pairwise fun i k ↦ ¬ A i <:+ A k) :
    Pairwise (Function.onFun Disjoint (firstWins A h X)) := by
  refine fun i k hik ↦ Set.disjoint_left.2 fun ω hi hk ↦ ?_
  exact (List.suffix_or_suffix_of_suffix (mem_firstWins.1 hi).2 (mem_firstWins.1 hk).2).elim
    (hsuf hik) (hsuf hik.symm)

variable [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]

/-- For a countable family of patterns and measurable letters, the event that `A i` wins the race
is measurable. -/
theorem measurableSet_firstWins [Countable ι] (hX : ∀ n, Measurable (X n)) (i : ι) :
    MeasurableSet (firstWins A h X i) := by
  have : firstWins A h X i =
      ⋃ n : ℕ, {ω | raceTime A h X ω = n} ∩ {ω | A i <:+ observed h X ω n} := by
    ext ω
    simp only [mem_firstWins, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun hω ↦ ⟨_, (ENat.natCast_toNat hω.1).symm, hω.2⟩
    · rintro ⟨n, hn, hi⟩
      rw [hn, ENat.toNat_natCast]
      exact ⟨ENat.natCast_ne_top n, hi⟩
  rw [this]
  exact .iUnion fun n ↦ (measurable_raceTime hX (measurableSet_singleton _)).inter
    (measurableSet_isSuffix_observed hX n (A i))

/-- In a race started from the empty history, a pattern whose letters have positive probability
and which has no other pattern as a factor wins with positive probability: it does so when the
first draws spell it. -/
theorem measureReal_firstWins_pos {P : Measure Ω} {μ : Measure α} (hX : IsIIDLetters P X μ)
    (hpos : ∀ a ∈ A i, 0 < μ.real {a}) (hfac : ∀ k ≠ i, ¬ A k <:+: A i) :
    0 < P.real (firstWins A [] X i) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne (A i) [] with hi | hi
  · have : firstWins A [] X i = Set.univ := Set.eq_univ_of_forall fun ω ↦
      mem_firstWins_iff.2 ⟨1, le_rfl, by simp [hi], fun m hm hm' ↦ by omega⟩
    simp [this]
  -- The event that the first draws spell `A i`.
  set E := ⋂ n ∈ Finset.range (A i).length, X n ⁻¹' {a | (A i)[n]? = some a} with hE
  have hword : ∀ ω ∈ E, ∀ m ≤ (A i).length, observed [] X ω m = (A i).take m := by
    intro ω hω m hm
    simp only [hE, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_ofPred_eq] at hω
    induction m with
    | zero => simp
    | succ m ih => rw [observed_succ, ih (by omega), List.take_add_one, hω m hm, Option.toList_some]
  have hsub : E ⊆ firstWins A [] X i := by
    refine fun ω hω ↦ mem_firstWins_iff.2
      ⟨(A i).length, List.length_pos_iff.2 hi, ?_, fun m _ hm k hk ↦ ?_⟩
    · rw [hword ω hω _ le_rfl, List.take_length]
    · rw [hword ω hω m hm.le] at hk
      rcases eq_or_ne k i with rfl | hki
      · have := hk.length_le
        rw [List.length_take] at this
        omega
      · exact hfac k hki (hk.isInfix.trans (List.take_prefix m _).isInfix)
  refine (ENNReal.toReal_pos ?_ (measure_ne_top P E)).trans_le (measureReal_mono hsub)
  have hset : ∀ n (hn : n < (A i).length), {a | (A i)[n]? = some a} = {(A i)[n]} := fun n hn ↦ by
    ext a
    simp [List.getElem?_eq_getElem hn, eq_comm]
  rw [hE, hX.indep.measure_inter_preimage_eq_mul _ fun n hn ↦ by
    rw [hset n (Finset.mem_range.1 hn)]; exact measurableSet_singleton _]
  refine Finset.prod_ne_zero_iff.2 fun n hn ↦ ?_
  rw [hset n (Finset.mem_range.1 hn), ← Measure.map_apply (hX.measurable n)
    (measurableSet_singleton _), hX.map_eq]
  exact (ENNReal.toReal_pos_iff.1 (hpos _ (List.getElem_mem _))).1.ne'

end TauCeti.Probability.PatternRace
