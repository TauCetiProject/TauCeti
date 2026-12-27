/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Race
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.Measure.ListProd
import TauCeti.Probability.PatternRace.Termination

/-!
# The winner of a race between patterns

In the race between the patterns `A i`, started from a history `h` and run along the letters
`X 0, X 1, …`, the event `firstWins A h X i` says that the race ends and that `A i` is a suffix of
the word seen when it ends. Some pattern wins exactly when the race ends. If no pattern is a
suffix of another one, two patterns cannot win at the same time.

The probabilities of these events, together with the mean length of the race, are the unknowns of
Li's linear system.

## Main definitions

* `TauCeti.Probability.PatternRace.firstWins`: the event that a given pattern wins the race.

## Main statements

* `TauCeti.Probability.PatternRace.mem_firstWins_iff_exists_isSuffix_observed`: `A i`
  wins iff it is a suffix of the word seen after some `n ≥ 1` draws, and no pattern is a suffix
  after `m` draws for `1 ≤ m < n`.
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
theorem mem_firstWins_iff_exists_isSuffix_observed :
    ω ∈ firstWins A h X i ↔ ∃ n, 1 ≤ n ∧ A i <:+ observed h X ω n ∧
      ∀ m, 1 ≤ m → m < n → ∀ j, ¬ A j <:+ observed h X ω m := by
  rw [mem_firstWins]
  constructor
  · rintro ⟨hτ, hi⟩
    obtain ⟨hn, -, hlt⟩ := raceTime_eq_iff.1 (ENat.natCast_toNat hτ).symm
    exact ⟨_, hn, hi, hlt⟩
  · rintro ⟨n, hn, hi, hlt⟩
    rw [raceTime_eq_iff.2 ⟨hn, ⟨i, hi⟩, hlt⟩, ENat.toNat_natCast]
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
  have hτ : Measurable (raceTime A h X) := measurable_raceTime hX
  have hsuf : Measurable fun ω n ↦ A i <:+ observed h X ω n :=
    Measurable.of_eval fun n ↦
      measurableSet_setOfPred.1 (measurableSet_isSuffix_observed hX n (A i))
  exact (hτ (measurableSet_singleton ⊤)).compl.inter (measurableSet_setOfPred.2
    (hsuf.eval_index ((Measurable.of_discrete (f := ENat.toNat)).comp hτ)))

/-- In a race started from the empty history, a pattern whose letters have positive probability
and which has no other pattern as a factor wins with positive probability: it does so when the
first draws spell it. -/
theorem measureReal_firstWins_pos {P : Measure Ω} {μ : Measure α} (hX : IsIIDLetters P X μ)
    (hpos : ∀ a ∈ A i, 0 < μ.real {a}) (hfac : ∀ k ≠ i, ¬ A k <:+: A i) :
    0 < P.real (firstWins A [] X i) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne (A i) [] with hi | hi
  · have : firstWins A [] X i = Set.univ := Set.eq_univ_of_forall fun ω ↦
      mem_firstWins_iff_exists_isSuffix_observed.2
        ⟨1, le_rfl, by simp [hi], fun m hm hm' ↦ by omega⟩
    simp [this]
  -- The pattern `A i` wins if the first `(A i).length` draws spell it.
  have hsub : blockSpells X (A i) 0 ⊆ firstWins A [] X i := by
    intro ω hω
    have hword : observed [] X ω (A i).length = A i := by
      simpa only [zero_mul, zero_add, observed_zero, List.nil_append] using
        observed_eq_append_of_mem_blockSpells [] hω
    refine mem_firstWins_iff_exists_isSuffix_observed.2
      ⟨(A i).length, List.length_pos_iff.2 hi, by simp only [hword, List.suffix_rfl],
        fun m _ hm k hk ↦ ?_⟩
    rcases eq_or_ne k i with rfl | hki
    · have := hk.length_le
      rw [length_observed, List.length_nil] at this
      omega
    · have hpre : observed [] X ω m <+: A i := by
        simpa only [hword] using observed_prefix_observed [] X ω hm.le
      exact hfac k hki (hk.isInfix.trans hpre.isInfix)
  refine (ENNReal.toReal_pos ?_ (measure_ne_top P _)).trans_le (measureReal_mono hsub)
  rw [measure_blockSpells hX]
  exact list_prod_measure_ne_zero_of_measureReal_pos hpos

end TauCeti.Probability.PatternRace
