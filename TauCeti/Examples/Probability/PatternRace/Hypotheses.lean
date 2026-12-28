/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.PatternRace.ConwayReply
public import TauCeti.Probability.PatternRace.Winner
import TauCeti.Probability.PatternRace.Termination
import TauCeti.Probability.PatternRace.TwoPatterns

/-!
# Examples: the hypotheses of the theorems on pattern races are needed

Letters `X 0, X 1, …` are drawn independently with law `μ`, and patterns race from a history. The
theorems on such races assume that the letters of the patterns have positive probability, that no
pattern is a factor of another one, that no pattern is a suffix of the history, and, for Penney's
game, that the coin is fair. Each example below drops one hypothesis, and the conclusion fails.

* `TauCeti.Probability.PatternRace.correlation_eq_of_isSuffix` replaces a word by its suffix `u`
  in the correlation with `v`, if `u` is not a factor of a longer `v`. For `u = H` and `v = TH` the
  two correlations differ.
* `TauCeti.Probability.PatternRace.integral_correlation_stopped`, the fair-game identity, fails for
  a pattern that is a suffix of the history, and for a pattern with a letter of probability zero.
* `TauCeti.Probability.PatternRace.measure_lt_raceTime_le_pow`, the geometric tail of the race,
  fails for the empty pattern.
* `TauCeti.Probability.PatternRace.sum_measureReal_firstWins_eq_one` fails for `T` and `HT`, of
  which the first is a suffix of the second: the winning probabilities are `1` and `P(H)`.
* `TauCeti.Probability.PatternRace.one_add_correlation_le_correlation_self` fails for the words
  `u = TH` and `w = H`: their correlations with `w` are equal.
* For a coin that shows heads with probability `p`, Conway's reply `THH` to `HHH` comes first with
  probability `1 - p ^ 3`. This is greater than `1/2` for the fair coin, and is `271/1000` for
  `p = 9/10`. So the advantage of the second player in Penney's game needs an assumption on the
  coin.

In the examples with a coin, `true` is read as heads `H` and `false` as tails `T`.

## References

* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, Section 4.2 and Figure 2a (biased coins).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability.PatternRace

namespace TauCeti.Examples.PatternRace

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Correlations -/

/-- If `u` is a factor of a longer word `v`, a word that ends with `u` can have a larger correlation
with `v` than `u` does. For `u = H` and `s = v = TH`, `correlation μ u v = 0`, but
`correlation μ s v` is the fair payoff of `v`. -/
theorem correlation_H_TH_eq_zero_and_correlation_TH_TH_eq (μ : Measure Bool) :
    correlation μ [true] [false, true] = 0 ∧
      correlation μ [false, true] [false, true] = (μ.real {false})⁻¹ * (μ.real {true})⁻¹ := by
  simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake]

/-- If `w` is a suffix of `u`, the correlation of `w` with itself need not exceed the correlation of
`u` with `w`: they are equal for `w = H` and `u = TH`. -/
example (μ : Measure Bool) :
    correlation μ [false, true] [true] = correlation μ [true] [true] := by
  simp [correlation_singleton_right]

/-! ### The fair-game identity -/

/-- Each draw is the letter `a` with probability `μ {a}`. -/
private theorem measureReal_preimage_singleton [MeasurableSingletonClass α] {X : ℕ → Ω → α}
    {μ : Measure α} (hX : IsIIDLetters P X μ) (n : ℕ) (a : α) :
    P.real (X n ⁻¹' {a}) = μ.real {a} :=
  (hX.hasLaw n).measureReal_eq (p := (· ∈ ({a} : Set α))) (measurableSet_singleton a)

/-- The one-letter word `[b]` is a suffix of the word seen after `n + 1` draws iff the last draw is
`b`. -/
private theorem singleton_isSuffix_observed_succ {α Ω : Type*} {h : List α} {X : ℕ → Ω → α}
    {ω : Ω} {n : ℕ} {b : α} : [b] <:+ observed h X ω (n + 1) ↔ X n ω = b := by
  rw [observed_succ, List.singleton_suffix_append_singleton_iff, eq_comm]

/-- **The fair-game identity for a pattern that is a suffix of the history.** The pattern `a` races
alone from the history `a`, and the race is stopped at `n = 1`. The mean correlation of the word
seen with the pattern is `1`, while the correlation of the history plus the mean length of the
stopped race is `1 / μ {a} + 1`. -/
theorem integral_correlation_stopped_of_isSuffix [MeasurableSingletonClass α] [DecidableEq α]
    {X : ℕ → Ω → α} {μ : Measure α} (hX : IsIIDLetters P X μ) {a : α} (ha : 0 < μ.real {a}) :
    ∫ ω, correlation μ (observed [a] X ω
        (min (raceTime (fun _ : Unit ↦ [a]) [a] X ω) (1 : ℕ)).toNat) [a] ∂P = 1 ∧
      correlation μ [a] [a] +
          ∫ ω, ((min (raceTime (fun _ : Unit ↦ [a]) [a] X ω) (1 : ℕ)).toNat : ℝ) ∂P =
        (μ.real {a})⁻¹ + 1 := by
  have := hX.isProbabilityMeasure
  have hmin (ω : Ω) : min (raceTime (fun _ : Unit ↦ [a]) [a] X ω) (1 : ℕ) = (1 : ℕ) :=
    min_eq_right (by simpa using one_le_raceTime)
  simp only [hmin, ENat.toNat_natCast]
  refine ⟨?_, by simp [correlation_singleton_right]⟩
  have hcor (ω : Ω) : correlation μ (observed [a] X ω 1) [a] =
      (X 0 ⁻¹' {a}).indicator (fun _ ↦ (μ.real {a})⁻¹) ω := by
    classical
    rw [observed_succ, correlation_singleton_right, List.getLast?_concat, Set.indicator_apply]
    simp only [Option.some_inj, Set.mem_preimage, Set.mem_singleton_iff]
  simp_rw [hcor]
  rw [integral_indicator_const _ (hX.measurable 0 (measurableSet_singleton a)),
    measureReal_preimage_singleton hX, smul_eq_mul, mul_inv_cancel₀ ha.ne']

/-- **The fair-game identity for a pattern with a letter of probability zero.** If `μ {b} = 0`, the
pattern `b` almost surely never occurs. The correlations of the word seen and of the history with
the pattern vanish, while the mean length of the race stopped at `n` is `n`. -/
theorem integral_correlation_stopped_of_measureReal_eq_zero [MeasurableSingletonClass α]
    [DecidableEq α] {X : ℕ → Ω → α} {μ : Measure α} (hX : IsIIDLetters P X μ) {b : α}
    (hb : μ.real {b} = 0) (h : List α) (n : ℕ) :
    ∫ ω, correlation μ (observed h X ω
        (min (raceTime (fun _ : Unit ↦ [b]) h X ω) n).toNat) [b] ∂P = 0 ∧
      correlation μ h [b] +
          ∫ ω, ((min (raceTime (fun _ : Unit ↦ [b]) h X ω) n).toNat : ℝ) ∂P = n := by
  have := hX.isProbabilityMeasure
  have hcor (u : List α) : correlation μ u [b] = 0 := by simp [correlation_singleton_right, hb]
  have hne : ∀ᵐ ω ∂P, ∀ k, X k ω ≠ b := by
    refine ae_all_iff.2 fun k ↦ ?_
    have hk := (measureReal_preimage_singleton hX k b).trans hb
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (by finiteness)).1 hk)
  have hlen : ∀ᵐ ω ∂P,
      ((min (raceTime (fun _ : Unit ↦ [b]) h X ω) n).toNat : ℝ) = n := by
    filter_upwards [hne] with ω hω
    have hlt : (n : ℕ∞) < raceTime (fun _ : Unit ↦ [b]) h X ω := by
      refine lt_raceTime_iff.2 fun m hm _ _ hs ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact hω k (singleton_isSuffix_observed_succ.1 hs)
    rw [min_eq_right hlt.le, ENat.toNat_natCast]
  exact ⟨by simp [hcor], by simp [hcor, integral_congr_ae hlen]⟩

/-! ### The geometric tail -/

/-- **The geometric tail for the empty pattern.** The race always lasts more than `0` draws, so for
the empty pattern and `j = 1` the bound `P(τ > j * 0) ≤ (1 - 1) ^ j` fails. -/
theorem not_measure_lt_raceTime_le_pow_nil [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (μ : Measure α) (h : List α) :
    ¬ P {ω | ((1 * ([] : List α).length : ℕ) : ℕ∞) <
        raceTime (fun _ : Unit ↦ ([] : List α)) h X ω} ≤
      (1 - (([] : List α).map fun a ↦ μ {a}).prod) ^ 1 := by
  have huniv : {ω | ((1 * ([] : List α).length : ℕ) : ℕ∞) <
      raceTime (fun _ : Unit ↦ ([] : List α)) h X ω} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ by
      simpa using zero_lt_one.trans_le
        (one_le_raceTime (A := fun _ : Unit ↦ ([] : List α)) (h := h) (X := X) (ω := ω))
  rw [huniv]
  simp

/-! ### A pattern that is a suffix of another one -/

variable {X : ℕ → Ω → Bool} {μ : Measure Bool}

omit [MeasurableSpace Ω] in
/-- When the race between `T` and `HT` ends, the pattern `T` is a suffix of the word seen, so `T`
wins every race that ends. -/
private theorem firstWins_zero_eq :
    firstWins ![[false], [true, false]] [] X 0 =
      {ω | raceTime ![[false], [true, false]] [] X ω ≠ ⊤} := by
  ext ω
  refine ⟨fun hω ↦ (mem_firstWins.1 hω).1, fun hω ↦ mem_firstWins.2 ⟨hω, ?_⟩⟩
  obtain ⟨i, hi⟩ := exists_isSuffix_observed_raceTime hω
  fin_cases i
  · exact hi
  · exact (List.suffix_cons true [false]).trans hi

omit [MeasurableSpace Ω] in
/-- In a race between `T` and `HT` that ends, `HT` wins iff the first letter is `H`. -/
private theorem mem_firstWins_one_iff {ω : Ω}
    (hω : raceTime ![[false], [true, false]] [] X ω ≠ ⊤) :
    ω ∈ firstWins ![[false], [true, false]] [] X 1 ↔ X 0 ω = true := by
  rw [mem_firstWins_iff_exists_isSuffix_observed]
  constructor
  · rintro ⟨n, -, hs, hlt⟩
    have hn2 : 2 ≤ n := by simpa using hs.length_le
    -- The race goes on after the first draw, so that draw is not `T`.
    simpa using mt singleton_isSuffix_observed_succ.2 (hlt 1 le_rfl (by omega) 0)
  · intro h0
    obtain ⟨hn, -, hlt⟩ := raceTime_eq_iff.1 (ENat.natCast_toNat hω).symm
    have hT : ω ∈ firstWins ![[false], [true, false]] [] X 0 := firstWins_zero_eq ▸ hω
    have hs := (mem_firstWins.1 hT).2
    generalize (raceTime ![[false], [true, false]] [] X ω).toNat = n at hn hlt hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk : X k ω = false := singleton_isSuffix_observed_succ.1 hs
    cases k with
    | zero => simp [h0] at hk
    | succ k =>
      -- The race goes on after the last draw but one, so that draw is not `T`.
      have hk' : X k ω = true := by
        simpa using mt singleton_isSuffix_observed_succ.2 (hlt (k + 1) (by omega) (by omega) 0)
      exact ⟨k + 2, by omega, ⟨observed [] X ω k, by simp [hk, hk']⟩, hlt⟩

/-- **Winning probabilities of nested patterns.** The pattern `T` is a suffix of `HT`. In the race
between them, `T` wins almost surely, and `HT` wins at the same time as `T` iff the first letter is
`H`. So the winning probabilities sum to `1 + μ {H}`. -/
theorem measureReal_firstWins_nested (hX : IsIIDLetters P X μ) (hT : 0 < μ.real {false}) :
    P.real (firstWins ![[false], [true, false]] [] X 0) = 1 ∧
      P.real (firstWins ![[false], [true, false]] [] X 1) = μ.real {true} := by
  have := hX.isProbabilityMeasure
  have hae := ae_raceTime_ne_top hX ![[false], [true, false]] [] (i := 0) (by simpa using hT)
  constructor
  · rw [firstWins_zero_eq, ← probReal_univ (μ := P)]
    exact measureReal_congr (eventuallyEqSet_univ.2 hae)
  · rw [← measureReal_preimage_singleton hX 0 true]
    exact measureReal_congr (hae.mono fun ω hω ↦ mem_firstWins_one_iff hω)

/-! ### Penney's game with a biased coin -/

/-- **Penney's game with a biased coin.** For a coin that shows heads with probability `p`, where
`0 < p < 1`, Conway's reply `THH` comes before `HHH` with probability `1 - p ^ 3`: almost surely, it
does so unless the first three draws are heads. -/
theorem measureReal_firstWins_conwayReply_HHH (hX : IsIIDLetters P X μ) (hH : 0 < μ.real {true})
    (hT : 0 < μ.real {false}) :
    P.real (firstWins ![[true, true, true], conwayReply [true, true, true]] [] X 1) =
      1 - μ.real {true} ^ 3 := by
  have := (hX.hasLaw 0).isProbabilityMeasure_iff.1 hX.isProbabilityMeasure
  have hsum : μ.real {false} = 1 - μ.real {true} := by
    simpa using probReal_compl_eq_one_sub (μ := μ) (measurableSet_singleton true)
  have hpos (w : List Bool) : ∀ a ∈ w, 0 < μ.real {a} := fun a _ ↦ by cases a <;> assumption
  have hreply : conwayReply [true, true, true] = [false, true, true] := by simp
  -- The four correlations of the words `HHH` and `THH`.
  have hAA : correlation μ [true, true, true] [true, true, true] = (μ.real {true})⁻¹ +
      (μ.real {true})⁻¹ ^ 2 + (μ.real {true})⁻¹ ^ 3 := by
    simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake]
    ring
  have hAB : correlation μ [true, true, true] [false, true, true] = 0 := by
    simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake]
  have hBA : correlation μ [false, true, true] [true, true, true] =
      (μ.real {true})⁻¹ + (μ.real {true})⁻¹ ^ 2 := by
    simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake]
    ring
  have hBB : correlation μ [false, true, true] [false, true, true] =
      (μ.real {false})⁻¹ * (μ.real {true})⁻¹ ^ 2 := by
    simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake, sq]
  rw [hreply, measureReal_firstWins_pair_one hX (by decide) (by decide) (hpos _) (hpos _)
    (by decide) (by decide), hAA, hAB, hBA, hBB, correlation_nil_left, correlation_nil_left]
  rw [hsum] at hT ⊢
  field_simp
  ring

/-- **The advantage of the second player needs an assumption on the coin.** For a coin that shows
heads with probability `9/10`, Conway's reply to `HHH` comes first with probability `271/1000`,
which is less than `1/2`. -/
theorem measureReal_firstWins_conwayReply_HHH_bernoulliMeasure
    (hX : IsIIDLetters P X (bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩)) :
    P.real (firstWins ![[true, true, true], conwayReply [true, true, true]] [] X 1) =
      271 / 1000 := by
  rw [measureReal_firstWins_conwayReply_HHH hX (by simp) (by simp; norm_num)]
  simp
  norm_num

end TauCeti.Examples.PatternRace
