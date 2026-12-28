/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Winner
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.PatternRace.TwoPatterns

/-!
# Examples: winning probabilities and mean lengths of pattern races

A coin is tossed until one of finitely many patterns appears, with `true` read as heads `H` and
`false` as tails `T`. This file evaluates Li's linear system and Conway's formulas on small races.

* One pattern and a fair coin: `HH` takes `6` tosses on average, both from the empty history and
  from the history `T`, and `HTH` takes `6` tosses from the history `HT`.
* `HH` against `TH`, for a coin that shows heads with probability `p`: `HH` comes first with
  probability `p ^ 2` from the empty history and `p` from the history `H`, and the mean lengths of
  the race are `(1 + p) / p` and `1 / p`.
* `HHT` against `THH`, and `HTH` against `HHT`, for a fair coin: the mean lengths are `13 / 2` and
  `6`.
* Three patterns and a fair coin: `HHH`, `THT` and `HTT` win with probabilities `9 / 28`, `11 / 28`
  and `2 / 7`, and the mean length is `9 / 2`. Here Li's system has four unknowns, and Conway's
  formulas do not apply.

## References

* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, Theorem 3.1.
* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, Section 3 and Section 4.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability TauCeti.Probability.PatternRace
open scoped ENNReal

namespace TauCeti.Examples.PatternRace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}

/-- Each face of a fair coin has positive probability. -/
private theorem uniformOn_univ_real_singleton_pos (a : Bool) :
    0 < (uniformOn (Set.univ : Set Bool)).real {a} := by
  rw [uniformOn_univ_real_singleton]
  simp

/-! ### One pattern -/

/-- A fair coin shows `HH` for the first time after `6` tosses on average, both from the empty
history and from the history `T`. -/
theorem toReal_lintegral_raceTime_HH (hX : IsIIDLetters P X (uniformOn Set.univ)) :
    (∫⁻ ω, (raceTime (fun _ : Unit ↦ [true, true]) [] X ω : ℝ≥0∞) ∂P).toReal = 6 ∧
      (∫⁻ ω, (raceTime (fun _ : Unit ↦ [true, true]) [false] X ω : ℝ≥0∞) ∂P).toReal = 6 := by
  have hpos : ∀ a ∈ [true, true], 0 < (uniformOn (Set.univ : Set Bool)).real {a} :=
    fun a _ ↦ uniformOn_univ_real_singleton_pos a
  rw [toReal_lintegral_raceTime_single hX hpos (by decide),
    toReal_lintegral_raceTime_single hX hpos (by decide)]
  norm_num [correlation_def, Finset.sum_Icc_succ_top, List.rtake, -Bool.univ_eq]

/-- A fair coin shows `HTH` for the first time after `10` tosses on average from the empty history,
and after `6` tosses from the history `HT`. -/
theorem toReal_lintegral_raceTime_HTH (hX : IsIIDLetters P X (uniformOn Set.univ)) :
    (∫⁻ ω, (raceTime (fun _ : Unit ↦ [true, false, true]) [] X ω : ℝ≥0∞) ∂P).toReal = 10 ∧
      (∫⁻ ω, (raceTime (fun _ : Unit ↦ [true, false, true]) [true, false] X ω : ℝ≥0∞) ∂P).toReal =
        6 := by
  have hpos : ∀ a ∈ [true, false, true], 0 < (uniformOn (Set.univ : Set Bool)).real {a} :=
    fun a _ ↦ uniformOn_univ_real_singleton_pos a
  rw [toReal_lintegral_raceTime_single hX hpos (by decide),
    toReal_lintegral_raceTime_single hX hpos (by decide)]
  norm_num [correlation_def, Finset.sum_Icc_succ_top, List.rtake, -Bool.univ_eq]

/-! ### Two patterns -/

/-- The correlations of `HH` and `TH` with each other and with the history `H`. -/
private theorem correlation_HH_TH (μ : Measure Bool) :
    correlation μ [true, true] [true, true] = (μ.real {true})⁻¹ + (μ.real {true})⁻¹ ^ 2 ∧
      correlation μ [true, true] [false, true] = 0 ∧
      correlation μ [false, true] [true, true] = (μ.real {true})⁻¹ ∧
      correlation μ [false, true] [false, true] = (μ.real {false})⁻¹ * (μ.real {true})⁻¹ ∧
      correlation μ [true] [true, true] = (μ.real {true})⁻¹ ∧
      correlation μ [true] [false, true] = 0 := by
  simp [correlation_def, Finset.sum_Icc_succ_top, List.rtake, sq]

/-- A coin shows tails with probability `1 - p` if it shows heads with probability `p`. -/
private theorem measureReal_singleton_false {μ : Measure Bool} (hX : IsIIDLetters P X μ) :
    μ.real {false} = 1 - μ.real {true} := by
  have := (hX.hasLaw 0).isProbabilityMeasure_iff.1 hX.isProbabilityMeasure
  simpa using probReal_compl_eq_one_sub (μ := μ) (measurableSet_singleton true)

/-- **`HH` against `TH`.** For a coin that shows heads with probability `p`, where `0 < p < 1`, `HH`
comes before `TH` with probability `p ^ 2`, the probability that the first two tosses are heads,
and the mean length of the race is `(1 + p) / p`. -/
theorem race_HH_TH {μ : Measure Bool} (hX : IsIIDLetters P X μ) (hH : 0 < μ.real {true})
    (hT : 0 < μ.real {false}) :
    P.real (firstWins ![[true, true], [false, true]] [] X 0) = μ.real {true} ^ 2 ∧
      (∫⁻ ω, (raceTime ![[true, true], [false, true]] [] X ω : ℝ≥0∞) ∂P).toReal =
        (1 + μ.real {true}) / μ.real {true} := by
  have hpos (w : List Bool) : ∀ a ∈ w, 0 < μ.real {a} := fun a _ ↦ by cases a <;> assumption
  obtain ⟨hAA, hAB, hBA, hBB, -, -⟩ := correlation_HH_TH μ
  rw [measureReal_firstWins_pair_zero hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide),
    toReal_lintegral_raceTime_pair hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide), hAA, hAB, hBA, hBB, correlation_nil_left, correlation_nil_left]
  rw [measureReal_singleton_false hX] at hT ⊢
  constructor <;> field_simp <;> ring

/-- **`HH` against `TH` from the history `H`.** For a coin that shows heads with probability `p`,
where `0 < p < 1`, `HH` comes before `TH` with probability `p`, the probability that the first toss
is heads, and the mean length of the race is `1 / p`. -/
theorem race_HH_TH_of_history {μ : Measure Bool} (hX : IsIIDLetters P X μ)
    (hH : 0 < μ.real {true}) (hT : 0 < μ.real {false}) :
    P.real (firstWins ![[true, true], [false, true]] [true] X 0) = μ.real {true} ∧
      (∫⁻ ω, (raceTime ![[true, true], [false, true]] [true] X ω : ℝ≥0∞) ∂P).toReal =
        1 / μ.real {true} := by
  have hpos (w : List Bool) : ∀ a ∈ w, 0 < μ.real {a} := fun a _ ↦ by cases a <;> assumption
  obtain ⟨hAA, hAB, hBA, hBB, hhA, hhB⟩ := correlation_HH_TH μ
  rw [measureReal_firstWins_pair_zero hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide),
    toReal_lintegral_raceTime_pair hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide), hAA, hAB, hBA, hBB, hhA, hhB]
  rw [measureReal_singleton_false hX] at hT ⊢
  constructor <;> field_simp <;> ring

/-- For a fair coin, the race between `HHT` and `THH` takes `13 / 2` tosses on average, and the race
between `HTH` and `HHT` takes `6`. -/
theorem toReal_lintegral_raceTime_length_three (hX : IsIIDLetters P X (uniformOn Set.univ)) :
    (∫⁻ ω, (raceTime ![[true, true, false], [false, true, true]] [] X ω : ℝ≥0∞) ∂P).toReal =
        13 / 2 ∧
      (∫⁻ ω, (raceTime ![[true, false, true], [true, true, false]] [] X ω : ℝ≥0∞) ∂P).toReal =
        6 := by
  have hpos (w : List Bool) : ∀ a ∈ w, 0 < (uniformOn (Set.univ : Set Bool)).real {a} :=
    fun a _ ↦ uniformOn_univ_real_singleton_pos a
  rw [toReal_lintegral_raceTime_pair hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide),
    toReal_lintegral_raceTime_pair hX (by decide) (by decide) (hpos _) (hpos _) (by decide)
      (by decide)]
  norm_num [correlation_def, Finset.sum_Icc_succ_top, List.rtake, -Bool.univ_eq]

/-! ### Three patterns -/

/-- **A race between three patterns.** For a fair coin, `HHH`, `THT` and `HTT` come first with
probabilities `9 / 28`, `11 / 28` and `2 / 7`, and the race takes `9 / 2` tosses on average. -/
theorem race_HHH_THT_HTT (hX : IsIIDLetters P X (uniformOn Set.univ)) :
    let A : Fin 3 → List Bool := ![[true, true, true], [false, true, false], [true, false, false]]
    P.real (firstWins A [] X 0) = 9 / 28 ∧ P.real (firstWins A [] X 1) = 11 / 28 ∧
      P.real (firstWins A [] X 2) = 2 / 7 ∧
      (∫⁻ ω, (raceTime A [] X ω : ℝ≥0∞) ∂P).toReal = 9 / 2 := by
  intro A
  obtain ⟨hsum, hlen⟩ := li_race_system (A := A) (h := []) hX
    (fun _ a _ ↦ uniformOn_univ_real_singleton_pos a) (by decide) (by unfold Pairwise; decide)
  have h0 := hlen 0
  have h1 := hlen 1
  have h2 := hlen 2
  -- The matrix of correlations, with rows `A i` and columns `A j`, evaluated by `norm_num`.
  norm_num [A, Fin.sum_univ_three, correlation_def, Finset.sum_Icc_succ_top, List.rtake,
    -Bool.univ_eq] at hsum h0 h1 h2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end TauCeti.Examples.PatternRace
