/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.PatternRace.Correlation
import TauCeti.Data.List.DropRight
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The race between patterns and its fair-game identity

Letters `X 0, X 1, …` are drawn independently with law `μ` (`IsIIDLetters P X μ`), and the
word seen after `n` draws, started from a history `h`, is
`observed h X ω n = h ++ [X 0 ω, …, X (n - 1) ω]`. For a family of patterns `A : ι → List α`,
the race ends at the first `n ≥ 1` for which some `A i` is a suffix of the word seen;
`raceTime A h X ω : ℕ∞` is that time, and `⊤` if no pattern ever occurs.

The fair-game identity concerns a countable family of patterns and one pattern `A j` whose
letters have positive probability under `μ` and which is not a suffix of the history `h`. It says
that the gamblers betting at fair odds on the letters of `A j`, one gambler starting at each
draw, play a fair game until the race ends: the mean money they hold at the race stopped at `n`,
which is the correlation of the word seen with `A j`, equals their money `correlation μ h (A j)`
at the start plus the mean number of draws, each of which costs the team one unit. For a finite
family of patterns, none of which is a factor of another, letting `n → ∞` leads to Li's linear
system for the winning probabilities and the mean length of the race; that application is not
part of this file.

The identity is proved directly from independence, without an optional stopping theorem: with
`τ = raceTime A h X ω` and `o = observed h X ω`, the increment at draw `m` is
`1_{m < τ} · (c(o(m+1), A j) - c(o(m), A j))`, and the new letter `X m` is independent of the
event `{m < τ}` and of the word `o(m)` seen before it.

## Main definitions

* `TauCeti.Probability.PatternRace.IsIIDLetters`: the letters are measurable, independent and
  each has law `μ`.
* `TauCeti.Probability.PatternRace.observed`: the word seen after `n` draws.
* `TauCeti.Probability.PatternRace.raceTime`: the length of the race between the patterns.

## Main statements

* `TauCeti.Probability.PatternRace.singleton_isSuffix_observed_succ`: the word seen ends with the
  letter `b` iff the last draw is `b`.
* `TauCeti.Probability.PatternRace.IsIIDLetters.measureReal_preimage_singleton`: each draw is the
  letter `a` with probability `μ {a}`.
* `TauCeti.Probability.PatternRace.lt_raceTime_iff`: the race lasts more than `m` draws iff no
  pattern is a suffix of the word seen after `n` draws for any `1 ≤ n ≤ m`.
* `TauCeti.Probability.PatternRace.raceTime_eq_iff`: the race lasts exactly `n` draws iff `n ≥ 1`
  is the first such time at which some pattern is a suffix of the word seen.
* `TauCeti.Probability.PatternRace.exists_isSuffix_observed_raceTime`: a race that ends is won by
  some pattern at the time it ends.
* `TauCeti.Probability.PatternRace.measurableSet_lt_raceTime`: for a countable family, the
  events `{m < raceTime}` are measurable.
* `TauCeti.Probability.PatternRace.measurable_raceTime`: for a countable family, the length of
  the race is measurable.
* `TauCeti.Probability.PatternRace.integral_correlation_stopped`: the fair-game identity
  `E[c(o(min τ n), A j)] = c(h, A j) + E[min τ n]`, for a countable family and a pattern `A j`
  whose letters have positive probability and which is not a suffix of `h`.

## References

* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, Lemma 2.4 and its
  proof sketch; a presentation of S.-Y. R. Li, *A martingale approach to the study of
  occurrence of sequence patterns in repeated experiments*, Ann. Probab. 8 (1980), 1171-1176.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability.PatternRace

variable {α Ω ι : Type*}

section Observed

variable (h : List α) (X : ℕ → Ω → α) (ω : Ω) (n : ℕ)

/-- The word seen after `n` draws, started from the history `h`:
`h ++ [X 0 ω, …, X (n - 1) ω]`. -/
def observed : List α :=
  h ++ List.ofFn fun i : Fin n ↦ X i ω

/-- Unfolding lemma for `observed`. -/
theorem observed_def : observed h X ω n = h ++ List.ofFn fun i : Fin n ↦ X i ω :=
  (rfl)

/-- Before any draw, the word seen is the history. -/
@[simp]
theorem observed_zero : observed h X ω 0 = h := by
  rw [observed_def, List.ofFn_zero, List.append_nil]

/-- Each draw appends its letter to the word seen. -/
@[simp]
theorem observed_succ : observed h X ω (n + 1) = observed h X ω n ++ [X n ω] := by
  simp only [observed_def, List.ofFn_succ_last, List.append_assoc, Fin.val_castSucc, Fin.val_last]

variable {h X ω n} in
/-- The one-letter word `[b]` is a suffix of the word seen after `n + 1` draws iff the last draw is
`b`. -/
theorem singleton_isSuffix_observed_succ {b : α} : [b] <:+ observed h X ω (n + 1) ↔ X n ω = b := by
  rw [observed_succ, List.singleton_suffix_append_singleton_iff, eq_comm]

/-- The word seen after `n + m` draws is the word seen after `n` draws followed by the next `m`
letters `X n ω, …, X (n + m - 1) ω`. -/
theorem observed_add (m : ℕ) :
    observed h X ω (n + m) = observed h X ω n ++ List.ofFn fun k : Fin m ↦ X (n + k) ω := by
  simp only [observed_def, List.ofFn_add, List.append_assoc, Fin.val_castLE, Fin.val_natAdd]

/-- The word seen after `m` draws is a prefix of the word seen after `n` draws, for `m ≤ n`. -/
theorem observed_prefix_observed {m n : ℕ} (hmn : m ≤ n) :
    observed h X ω m <+: observed h X ω n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [observed_add]
  exact List.prefix_append _ _

/-- The word seen after `n` draws has length `h.length + n`. -/
@[simp]
theorem length_observed : (observed h X ω n).length = h.length + n := by
  rw [observed_def, List.length_append, List.length_ofFn]

end Observed

section RaceTime

variable {A : ι → List α} {h : List α} {X : ℕ → Ω → α} {ω : Ω}

variable (A h X ω) in
/-- The length of the race between the patterns `A i`, started from the history `h`: the least
`n ≥ 1` such that some `A i` is a suffix of the word seen after `n` draws, and `⊤` if there is
none. It is the hitting time after `1` of the words that end with a pattern, along the path
`n ↦ observed h X ω n`. A pattern that is a suffix of the history does not end the race before
the first draw. -/
def raceTime : ℕ∞ :=
  Function.hittingAfter (observed h X ω) {w | ∃ i, A i <:+ w} 1

variable (A h X ω) in
/-- Unfolding lemma for `raceTime`. -/
theorem raceTime_def :
    raceTime A h X ω = Function.hittingAfter (observed h X ω) {w | ∃ i, A i <:+ w} 1 :=
  (rfl)

/-- The race lasts at most `m` draws iff some pattern is a suffix of the word seen after `n` draws
for some `1 ≤ n ≤ m`. -/
theorem raceTime_le_iff {m : ℕ} :
    raceTime A h X ω ≤ m ↔ ∃ n, 1 ≤ n ∧ n ≤ m ∧ ∃ i, A i <:+ observed h X ω n := by
  -- `ℕ∞` is `WithTop ℕ`, whose coercion `WithTop.some` is `Nat.cast` (`ENat.some_eq_natCast`).
  have := Function.hittingAfter_le_iff (f := observed h X ω) (A := {w | ∃ i, A i <:+ w})
    (t₀ := 1) (t := m)
  simp only [Set.mem_Icc, Set.mem_ofPred_eq, and_assoc] at this
  exact this

/-- The race lasts more than `m` draws iff no pattern is a suffix of the word seen after `n` draws
for any `1 ≤ n ≤ m`. -/
theorem lt_raceTime_iff {m : ℕ} :
    (m : ℕ∞) < raceTime A h X ω ↔ ∀ n, 1 ≤ n → n ≤ m → ∀ i, ¬ A i <:+ observed h X ω n := by
  rw [← not_le, raceTime_le_iff]
  simp only [not_exists, not_and]

/-- The race lasts exactly `n` draws iff `n ≥ 1`, some pattern is a suffix of the word seen after
`n` draws, and no pattern is a suffix of the word seen after `m` draws for any `1 ≤ m < n`. -/
theorem raceTime_eq_iff {n : ℕ} :
    raceTime A h X ω = n ↔ 1 ≤ n ∧ (∃ i, A i <:+ observed h X ω n) ∧
      ∀ m, 1 ≤ m → m < n → ∀ i, ¬ A i <:+ observed h X ω m := by
  -- `ℕ∞` is `WithTop ℕ`, whose coercion `WithTop.some` is `Nat.cast` (`ENat.some_eq_natCast`).
  have := Function.hittingAfter_eq_iff (f := observed h X ω) (A := {w | ∃ i, A i <:+ w})
    (t₀ := 1) (t := n)
  simp only [Set.mem_Ico, Set.mem_ofPred_eq, not_exists, and_imp] at this
  exact this

/-- If some pattern is a suffix of the word seen after `n ≥ 1` draws, the race lasts at most `n`
draws. -/
theorem raceTime_le {n : ℕ} (hn : 1 ≤ n) {i : ι} (hi : A i <:+ observed h X ω n) :
    raceTime A h X ω ≤ n :=
  Function.hittingAfter_le_of_mem hn ⟨i, hi⟩

/-- The race lasts at least one draw. -/
theorem one_le_raceTime : 1 ≤ raceTime A h X ω :=
  Function.start_le_hittingAfter (observed h X ω) {w | ∃ i, A i <:+ w} 1

/-- A race that ends is won by some pattern at the time it ends: some pattern is a suffix of the
word seen at the end of the race. -/
theorem exists_isSuffix_observed_raceTime (hτ : raceTime A h X ω ≠ ⊤) :
    ∃ i, A i <:+ observed h X ω (raceTime A h X ω).toNat :=
  (raceTime_eq_iff.1 (ENat.natCast_toNat hτ).symm).2.1

end RaceTime

section IIDLetters

variable [MeasurableSpace α] [MeasurableSpace Ω]

/-- The letters `X 0, X 1, …` are measurable, independent under `P`, and each has law `μ`. -/
structure IsIIDLetters (P : Measure Ω) (X : ℕ → Ω → α) (μ : Measure α) : Prop where
  /-- Each letter is measurable. -/
  measurable : ∀ n, Measurable (X n)
  /-- The letters are independent. -/
  indep : iIndepFun X P
  /-- Each letter has law `μ`. -/
  map_eq : ∀ n, P.map (X n) = μ

namespace IsIIDLetters

variable {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α}

/-- Independent letters live on a probability space. -/
theorem isProbabilityMeasure (hX : IsIIDLetters P X μ) : IsProbabilityMeasure P :=
  hX.indep.isProbabilityMeasure

/-- Each letter has law `μ`. -/
theorem hasLaw (hX : IsIIDLetters P X μ) (n : ℕ) : HasLaw (X n) μ P :=
  ⟨(hX.measurable n).aemeasurable, hX.map_eq n⟩

/-- Each draw is the letter `a` with probability `μ {a}`. -/
theorem measureReal_preimage_singleton [MeasurableSingletonClass α] (hX : IsIIDLetters P X μ)
    (n : ℕ) (a : α) : P.real (X n ⁻¹' {a}) = μ.real {a} :=
  (hX.hasLaw n).measureReal_eq (p := (· ∈ ({a} : Set α))) (measurableSet_singleton a)

/-- The probability that the consecutive draws starting at index `n` spell `w` is the product
of the probabilities of its letters. -/
theorem measureReal_block_eq [MeasurableSingletonClass α] (hX : IsIIDLetters P X μ) (n : ℕ)
    (w : List α) :
    P.real {ω | (fun k : Fin w.length ↦ X (n + k) ω) = w.get} =
      (w.map fun a ↦ μ.real {a}).prod := by
  have : IsProbabilityMeasure μ := (hX.hasLaw 0).isProbabilityMeasure_iff.mp hX.isProbabilityMeasure
  have hind := hX.indep.precomp (g := fun k : Fin w.length ↦ n + k)
    (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h))
  have hlaw := hind.hasLaw_pi (μ := fun _ : Fin w.length ↦ μ) (fun k ↦ hX.hasLaw (n + k))
  rw [hlaw.measureReal_eq (p := (· = w.get)) (measurableSet_singleton _)]
  simp only [Set.ofPred_eq_eq_singleton, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod, List.get_eq_getElem]
  exact Fin.prod_univ_fun_getElem w (fun a ↦ (μ {a}).toReal)

end IsIIDLetters

/-- The coordinates of the product measure `Measure.infinitePi fun _ ↦ μ` on `ℕ → α` are letters
drawn independently with law `μ`. -/
theorem isIIDLetters_infinitePi (μ : Measure α) [IsProbabilityMeasure μ] :
    IsIIDLetters (Measure.infinitePi fun _ : ℕ ↦ μ) (fun n ω ↦ ω n) μ where
  measurable n := measurable_pi_apply n
  indep := iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  map_eq n := Measure.infinitePi_map_eval _ n

end IIDLetters

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α] {A : ι → List α} {h : List α}
  {X : ℕ → Ω → α}

/-- The last `k` letters of the word seen after `m` draws are determined by the first `m`
draws. -/
private theorem measurableSet_rtake_observed_eq (m k : ℕ) (u : List α) :
    MeasurableSet[blockSigma X (Set.Iio m)] {ω | (observed h X ω m).rtake k = u} := by
  induction m generalizing k u with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [observed_succ, List.rtake_concat_succ]
      rcases List.eq_nil_or_concat' u with rfl | ⟨u, b, rfl⟩
      · simp
      · simp only [List.append_singleton_inj, Set.ofPred_and]
        exact (blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ m)) _ (ih k u)).inter
          (measurable_blockSigma_of_mem (Z := X) (Set.mem_Iio.2 (Nat.lt_succ_self m))
            (measurableSet_singleton b))

/-- Whether a word is a suffix of the word seen after `m` draws is determined by the first `m`
draws. -/
private theorem measurableSet_blockSigma_isSuffix_observed (m : ℕ) (u : List α) :
    MeasurableSet[blockSigma X (Set.Iio m)] {ω | u <:+ observed h X ω m} := by
  simp_rw [List.suffix_iff_eq_drop, ← List.rtake_eq_drop, eq_comm (a := u)]
  exact measurableSet_rtake_observed_eq m _ u

/-- For a countable family of patterns, whether the race lasts more than `m` draws is determined
by the first `m` draws. -/
private theorem measurableSet_blockSigma_lt_raceTime [Countable ι] (m : ℕ) :
    MeasurableSet[blockSigma X (Set.Iio m)] {ω | (m : ℕ∞) < raceTime A h X ω} := by
  simp_rw [lt_raceTime_iff, Set.ofPred_forall]
  exact .iInter fun n ↦ .iInter fun _ ↦ .iInter fun hn ↦ .iInter fun i ↦
    (blockSigma_mono (Set.Iio_subset_Iio hn)
      _ (measurableSet_blockSigma_isSuffix_observed n (A i))).compl

/-- The correlation with `v` of the word seen after `m` draws is determined by the first `m`
draws. -/
private theorem measurable_blockSigma_correlation_observed [DecidableEq α] (μ : Measure α)
    (v : List α) (m : ℕ) :
    Measurable[blockSigma X (Set.Iio m)] fun ω ↦ correlation μ (observed h X ω m) v := by
  simp_rw [correlation_def, length_observed]
  exact Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (measurableSet_rtake_observed_eq m k _) measurable_const measurable_const

variable [MeasurableSpace Ω]

/-- For measurable letters, the event that a word is a suffix of the word seen after `m` draws is
measurable. -/
theorem measurableSet_isSuffix_observed (hX : ∀ n, Measurable (X n)) (m : ℕ) (u : List α) :
    MeasurableSet {ω | u <:+ observed h X ω m} :=
  blockSigma_le _ (fun i _ ↦ hX i) _ (measurableSet_blockSigma_isSuffix_observed m u)

/-- For measurable letters, the correlation with `v` of the word seen after `m` draws is
measurable. -/
theorem measurable_correlation_observed [DecidableEq α] (hX : ∀ n, Measurable (X n))
    (μ : Measure α) (v : List α) (m : ℕ) :
    Measurable fun ω ↦ correlation μ (observed h X ω m) v :=
  (measurable_blockSigma_correlation_observed μ v m).mono
    (blockSigma_le _ fun i _ ↦ hX i) le_rfl

/-- For measurable letters and a finite measure, the correlation with `v` of the word seen after
`m` draws is integrable. -/
theorem integrable_correlation_observed [DecidableEq α] {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ n, Measurable (X n)) (μ : Measure α) (v : List α) (m : ℕ) :
    Integrable (fun ω ↦ correlation μ (observed h X ω m) v) P := by
  refine Integrable.of_bound (measurable_correlation_observed hX μ v m).aestronglyMeasurable
    (∑ k ∈ Finset.range v.length, chainPayoff μ (v.take (k + 1)))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (correlation_nonneg μ _ _)]
  exact correlation_le_sum_chainPayoff_take μ _ v

/-- For a countable family of patterns and measurable letters, the event that the race lasts more
than `m` draws is measurable. -/
theorem measurableSet_lt_raceTime [Countable ι] (hX : ∀ n, Measurable (X n)) (m : ℕ) :
    MeasurableSet {ω | (m : ℕ∞) < raceTime A h X ω} :=
  blockSigma_le _ (fun i _ ↦ hX i) _ (measurableSet_blockSigma_lt_raceTime m)

/-- For a countable family of patterns and measurable letters, the length of the race is
measurable. -/
theorem measurable_raceTime [Countable ι] (hX : ∀ n, Measurable (X n)) :
    Measurable (raceTime A h X) := by
  refine measurable_of_Ioi fun a ↦ ?_
  induction a using ENat.recTopCoe with
  | top => simp
  | coe m => exact measurableSet_lt_raceTime hX m

end Measurability

section FairGame

variable [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] [MeasurableSpace Ω]
  {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α} {A : ι → List α} {h : List α}

omit [MeasurableSingletonClass α] [DecidableEq α] in
/-- The new letter `X m` is independent of every event determined by the first `m` draws. -/
private theorem measureReal_inter_preimage (hX : IsIIDLetters P X μ) {m : ℕ} {B : Set Ω}
    (hB : MeasurableSet[blockSigma X (Set.Iio m)] B) {T : Set α} (hT : MeasurableSet T) :
    P.real (B ∩ X m ⁻¹' T) = P.real B * μ.real T := by
  have hlaw : P.real (X m ⁻¹' T) = μ.real T := (hX.hasLaw m).measureReal_eq (p := (· ∈ T)) hT
  have hind := indep_blockSigma_of_disjoint hX.indep hX.measurable (S := Set.Iio m) (T := {m})
    (by simp)
  simp only [← hlaw, measureReal_def,
    (Indep_iff _ _ _).1 hind _ _ hB (measurable_blockSigma_of_mem (Set.mem_singleton m) hT),
    ENNReal.toReal_mul]

omit [MeasurableSingletonClass α] [MeasurableSpace Ω] in
/-- On an event `S`, the correlation with `v` after `m + 1` draws is the sum, over the gamblers
who started `k` draws before draw `m`, of the payoff of those who are present on `S`, have won
their first `k` bets, and win their bet on the new letter `X m`. -/
private theorem indicator_correlation_observed_succ (S : Set Ω) (v : List α) (m : ℕ) (ω : Ω) :
    S.indicator (fun ω ↦ correlation μ (observed h X ω (m + 1)) v) ω =
      ∑ k ∈ Finset.range (min (h.length + m + 1) v.length),
        (S ∩ {ω | (observed h X ω m).rtake k = v.take k} ∩ X m ⁻¹' {x | v[k]? = some x}).indicator
          (fun _ ↦ chainPayoff μ (v.take (k + 1))) ω := by
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω, observed_succ, correlation_append_singleton, length_observed]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    classical
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hω,
      true_and]
  · simp [hω]

omit [MeasurableSingletonClass α] [MeasurableSpace Ω] in
/-- On an event `S` on which `v` is not a suffix of the word seen after `m` draws, the
correlation with `v` plus one is the sum, over the gamblers who started `k` draws before draw `m`
(including the one starting at draw `m`), of the money of those who have won their first `k`
bets. -/
private theorem indicator_correlation_observed_add_one {S : Set Ω} {v : List α} {m : ℕ}
    (hS : ∀ ω ∈ S, ¬ v <:+ observed h X ω m) (ω : Ω) :
    S.indicator (fun ω ↦ correlation μ (observed h X ω m) v + 1) ω =
      ∑ k ∈ Finset.range (min (h.length + m + 1) v.length),
        (S ∩ {ω | (observed h X ω m).rtake k = v.take k}).indicator
          (fun _ ↦ chainPayoff μ (v.take k)) ω := by
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω, add_comm, one_add_correlation_eq_sum_range μ (hS ω hω),
      length_observed]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    classical
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hω, true_and]
  · simp [hω]

/-- One draw of the fair game: on the event that the race lasts more than `m` draws, the mean
correlation with `A j` after one more letter is the correlation before it plus one. -/
private theorem integral_indicator_correlation_observed_succ [Countable ι]
    (hX : IsIIDLetters P X μ) {j : ι} (hpos : ∀ a ∈ A j, 0 < μ.real {a}) (hj : ¬ A j <:+ h)
    (m : ℕ) :
    ∫ ω, {ω | (m : ℕ∞) < raceTime A h X ω}.indicator
        (fun ω ↦ correlation μ (observed h X ω (m + 1)) (A j)) ω ∂P =
      ∫ ω, {ω | (m : ℕ∞) < raceTime A h X ω}.indicator
        (fun ω ↦ correlation μ (observed h X ω m) (A j) + 1) ω ∂P := by
  have := hX.isProbabilityMeasure
  -- On the event that the race goes on, `A j` is not a suffix of the word seen.
  have hsuf : ∀ ω ∈ {ω | (m : ℕ∞) < raceTime A h X ω}, ¬ A j <:+ observed h X ω m :=
    fun ω hω ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rwa [observed_zero]
      · exact (lt_raceTime_iff.1 hω) m hm le_rfl j
  have hB : ∀ k, MeasurableSet[blockSigma X (Set.Iio m)]
      ({ω | (m : ℕ∞) < raceTime A h X ω} ∩ {ω | (observed h X ω m).rtake k = (A j).take k}) :=
    fun k ↦
    (measurableSet_blockSigma_lt_raceTime m).inter (measurableSet_rtake_observed_eq m k _)
  have hT : ∀ k : ℕ, MeasurableSet {x | (A j)[k]? = some x} := fun k ↦
    Set.Subsingleton.measurableSet fun x hx y hy ↦ Option.some_inj.1 (hx.symm.trans hy)
  have hB' : ∀ k, MeasurableSet ({ω | (m : ℕ∞) < raceTime A h X ω} ∩
      {ω | (observed h X ω m).rtake k = (A j).take k}) := fun k ↦
    blockSigma_le _ (fun i _ ↦ hX.measurable i) _ (hB k)
  have hBT : ∀ k : ℕ, MeasurableSet ({ω | (m : ℕ∞) < raceTime A h X ω} ∩
      {ω | (observed h X ω m).rtake k = (A j).take k} ∩ X m ⁻¹' {x | (A j)[k]? = some x}) :=
    fun k ↦ (hB' k).inter (hX.measurable m (hT k))
  simp_rw [indicator_correlation_observed_succ, indicator_correlation_observed_add_one hsuf]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator (hBT k),
    integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator (hB' k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k < (A j).length := by
    rw [Finset.mem_range] at hk
    omega
  have hTk : {x | (A j)[k]? = some x} = {(A j)[k]} := by
    ext x
    simp [List.getElem?_eq_getElem hk, eq_comm]
  have hpk : μ.real {(A j)[k]} ≠ 0 := (hpos _ (List.getElem_mem hk)).ne'
  rw [integral_indicator_const _ (hBT k), integral_indicator_const _ (hB' k),
    measureReal_inter_preimage hX (hB k) (hT k), hTk]
  -- The probability `μ.real {(A j)[k]}` of the new letter cancels the factor it contributes to
  -- the payoff `chainPayoff μ ((A j).take (k + 1))`.
  simp only [smul_eq_mul, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    chainPayoff_append, chainPayoff_singleton]
  field_simp

/-- **The fair-game identity.** Let the letters be drawn independently with law `μ`, let `A` be a
countable family of patterns, and let `A j` be a pattern whose letters have positive probability
and which is not a suffix of the history `h`. Then for every `n`, the mean correlation with `A j`
of the word seen when the race is stopped at `n` is the correlation of the history with `A j`
plus the mean length of the race stopped at `n`. -/
theorem integral_correlation_stopped [Countable ι] (hX : IsIIDLetters P X μ) (A : ι → List α)
    (h : List α) {j : ι} (hpos : ∀ a ∈ A j, 0 < μ.real {a}) (hj : ¬ A j <:+ h) (n : ℕ) :
    ∫ ω, correlation μ (observed h X ω (min (raceTime A h X ω) n).toNat) (A j) ∂P =
      correlation μ h (A j) + ∫ ω, ((min (raceTime A h X ω) n).toNat : ℝ) ∂P := by
  have := hX.isProbabilityMeasure
  set S : ℕ → Set Ω := fun m ↦ {ω | (m : ℕ∞) < raceTime A h X ω}
  set f : ℕ → Ω → ℝ := fun m ω ↦ correlation μ (observed h X ω m) (A j) with hf
  have hSm : ∀ m, MeasurableSet (S m) := measurableSet_lt_raceTime hX.measurable
  have hfi : ∀ m, Integrable (f m) P := integrable_correlation_observed hX.measurable μ (A j)
  have hc := apply_toNat_min_eq_add_sum_indicator (raceTime A h X) f n
  have hl := apply_toNat_min_eq_add_sum_indicator (raceTime A h X) (fun m _ ↦ (m : ℝ)) n
  simp only [hf, observed_zero, Nat.cast_zero, zero_add, Nat.cast_succ, add_sub_cancel_left]
    at hc hl
  have hint : ∀ m, Integrable (fun ω ↦ (S m).indicator (fun ω ↦ f (m + 1) ω - f m ω) ω) P :=
    fun m ↦ ((hfi _).sub (hfi _)).indicator (hSm m)
  rw [integral_congr_ae (ae_of_all _ hc), integral_congr_ae (ae_of_all _ hl),
    integral_add (integrable_const _) (integrable_finsetSum _ fun m _ ↦ hint m),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun m _ ↦ hint m,
    integral_finsetSum _ fun m _ ↦ (integrable_const 1).indicator (hSm m)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  -- One draw of the fair game, `integral_indicator_correlation_observed_succ`.
  rw [Set.indicator_sub, integral_sub ((hfi _).indicator (hSm m)) ((hfi _).indicator (hSm m)),
    integral_indicator_correlation_observed_succ hX hpos hj m, Set.indicator_add,
    integral_add ((hfi m).indicator (hSm m)) ((integrable_const 1).indicator (hSm m)),
    add_sub_cancel_left]

end FairGame

end TauCeti.Probability.PatternRace
