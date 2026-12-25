/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Probability.PatternRace.LiSystem

/-!
# Conway's formulas for a race between two patterns

Two patterns `A` and `B`, neither of which is a factor of the other and all of whose letters have
positive probability, race along letters drawn independently with law `μ`. Write `AA`, `AB`, `BA`
and `BB` for the correlations `correlation μ A A`, `correlation μ A B`, and so on, `hA` and `hB`
for the correlations of the history `h` with `A` and with `B`, and `D = AA + BB - AB - BA`. If
neither pattern is a suffix of `h`, then `D > 0`,

* `A` comes first with probability `(BB - BA + hA - hB) / D`,
* `B` comes first with probability `(AA - AB + hB - hA) / D`,
* the mean length of the race is `(AA * BB - AB * BA - hA * (BB - AB) - hB * (AA - BA)) / D`.

From the empty history, `hA = hB = 0`, and the odds that `B` comes first are `AA - AB` to
`BB - BA`, which is Conway's formula. These formulas solve Li's linear system for two patterns.

The race is run by the family `![A, B] : Fin 2 → List α`, in which `A` has index `0` and `B` has
index `1`.

## Main statements

* `TauCeti.Probability.PatternRace.correlation_lt_correlation_self`: Conway's brackets `AA - AB`
  and `BB - BA` are positive.
* `TauCeti.Probability.PatternRace.correlation_add_correlation_lt`: `D` is positive.
* `TauCeti.Probability.PatternRace.measureReal_firstWins_pair_zero` and
  `TauCeti.Probability.PatternRace.measureReal_firstWins_pair_one`: the winning probabilities.
* `TauCeti.Probability.PatternRace.toReal_lintegral_raceTime_pair`: the mean length of the race.
* `TauCeti.Probability.PatternRace.measureReal_firstWins_pair_mul_eq`: Conway's formula for the
  odds from the empty history.

## References

* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, Section 3, eqs. (4)-(5) (the odds) and Section 4.1,
  eqs. (8)-(10) (the mean length of the race), for the empty history.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability.PatternRace

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
  [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α} {A B h : List α}

/-- For two words, neither a suffix of the other, whose letters have positive probability, the sum
of the two mixed correlations is less than the sum of the correlations of the words with
themselves. -/
theorem correlation_add_correlation_lt [IsProbabilityMeasure μ] (hAB : ¬ A <:+ B)
    (hBA : ¬ B <:+ A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a}) :
    correlation μ A B + correlation μ B A < correlation μ A A + correlation μ B B := by
  linarith [one_add_correlation_le_correlation_self hA hAB,
    one_add_correlation_le_correlation_self hB hBA]

/-- Li's linear system for two patterns. -/
private theorem pair_system (hX : IsIIDLetters P X μ) (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A)
    (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a}) (hAh : ¬ A <:+ h)
    (hBh : ¬ B <:+ h) :
    P.real (firstWins ![A, B] h X 0) + P.real (firstWins ![A, B] h X 1) = 1 ∧
      (∫⁻ ω, (raceTime ![A, B] h X ω : ℝ≥0∞) ∂P).toReal =
        P.real (firstWins ![A, B] h X 0) * correlation μ A A +
          P.real (firstWins ![A, B] h X 1) * correlation μ B A - correlation μ h A ∧
      (∫⁻ ω, (raceTime ![A, B] h X ω : ℝ≥0∞) ∂P).toReal =
        P.real (firstWins ![A, B] h X 0) * correlation μ A B +
          P.real (firstWins ![A, B] h X 1) * correlation μ B B - correlation μ h B := by
  have hsuf : Pairwise fun i k ↦ ¬ ![A, B] i <:+ ![A, B] k := by
    simp only [Pairwise, Fin.forall_fin_two]
    simpa using ⟨fun h ↦ hAB h.isInfix, fun h ↦ hBA h.isInfix⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using sum_measureReal_firstWins_eq_one (A := ![A, B]) (j := 0) hX hA hAh hsuf
  · simpa using li_race_system (A := ![A, B]) (j := 0) hX hA hAh
      (by simpa [Fin.forall_fin_two] using hBA) hsuf
  · simpa using li_race_system (A := ![A, B]) (j := 1) hX hB hBh
      (by simpa [Fin.forall_fin_two] using hAB) hsuf

/-- The probability that `A` comes before `B`, from a history `h`. -/
theorem measureReal_firstWins_pair_zero (hX : IsIIDLetters P X μ) (hAB : ¬ A <:+: B)
    (hBA : ¬ B <:+: A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a})
    (hAh : ¬ A <:+ h) (hBh : ¬ B <:+ h) :
    P.real (firstWins ![A, B] h X 0) =
      (correlation μ B B - correlation μ B A + correlation μ h A - correlation μ h B) /
        (correlation μ A A + correlation μ B B - correlation μ A B - correlation μ B A) := by
  have := (hX.hasLaw 0).isProbabilityMeasure_iff.1 hX.isProbabilityMeasure
  have hD := correlation_add_correlation_lt (fun h ↦ hAB h.isInfix) (fun h ↦ hBA h.isInfix) hA hB
  obtain ⟨hsum, h0, h1⟩ := pair_system hX hAB hBA hA hB hAh hBh
  rw [eq_div_iff (by linarith)]
  linear_combination h1 - h0 + (correlation μ B B - correlation μ B A) * hsum

/-- The probability that `B` comes before `A`, from a history `h`. -/
theorem measureReal_firstWins_pair_one (hX : IsIIDLetters P X μ) (hAB : ¬ A <:+: B)
    (hBA : ¬ B <:+: A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a})
    (hAh : ¬ A <:+ h) (hBh : ¬ B <:+ h) :
    P.real (firstWins ![A, B] h X 1) =
      (correlation μ A A - correlation μ A B + correlation μ h B - correlation μ h A) /
        (correlation μ A A + correlation μ B B - correlation μ A B - correlation μ B A) := by
  have := (hX.hasLaw 0).isProbabilityMeasure_iff.1 hX.isProbabilityMeasure
  have hD := correlation_add_correlation_lt (fun h ↦ hAB h.isInfix) (fun h ↦ hBA h.isInfix) hA hB
  obtain ⟨hsum, h0, h1⟩ := pair_system hX hAB hBA hA hB hAh hBh
  rw [eq_div_iff (by linarith)]
  linear_combination h0 - h1 + (correlation μ A A - correlation μ A B) * hsum

/-- The mean length of the race between `A` and `B`, from a history `h`. -/
theorem toReal_lintegral_raceTime_pair (hX : IsIIDLetters P X μ) (hAB : ¬ A <:+: B)
    (hBA : ¬ B <:+: A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a})
    (hAh : ¬ A <:+ h) (hBh : ¬ B <:+ h) :
    (∫⁻ ω, (raceTime ![A, B] h X ω : ℝ≥0∞) ∂P).toReal =
      (correlation μ A A * correlation μ B B - correlation μ A B * correlation μ B A -
          correlation μ h A * (correlation μ B B - correlation μ A B) -
          correlation μ h B * (correlation μ A A - correlation μ B A)) /
        (correlation μ A A + correlation μ B B - correlation μ A B - correlation μ B A) := by
  have := (hX.hasLaw 0).isProbabilityMeasure_iff.1 hX.isProbabilityMeasure
  have hD := correlation_add_correlation_lt (fun h ↦ hAB h.isInfix) (fun h ↦ hBA h.isInfix) hA hB
  obtain ⟨hsum, h0, h1⟩ := pair_system hX hAB hBA hA hB hAh hBh
  rw [eq_div_iff (by linarith)]
  linear_combination (correlation μ B B - correlation μ A B) * h0 +
    (correlation μ A A - correlation μ B A) * h1 +
    (correlation μ A A * correlation μ B B - correlation μ A B * correlation μ B A) * hsum

/-- **Conway's formula for the odds.** From the empty history, the odds that `B` comes before `A`
are `correlation μ A A - correlation μ A B` to `correlation μ B B - correlation μ B A`. -/
theorem measureReal_firstWins_pair_mul_eq (hX : IsIIDLetters P X μ) (hAB : ¬ A <:+: B)
    (hBA : ¬ B <:+: A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a}) :
    P.real (firstWins ![A, B] [] X 1) * (correlation μ B B - correlation μ B A) =
      P.real (firstWins ![A, B] [] X 0) * (correlation μ A A - correlation μ A B) := by
  obtain ⟨-, h0, h1⟩ := pair_system hX hAB hBA hA hB (fun h ↦ hAB (h.isInfix.trans List.nil_infix))
    (fun h ↦ hBA (h.isInfix.trans List.nil_infix))
  rw [correlation_nil_left] at h0 h1
  linear_combination h0 - h1

/-- **Conway's brackets are positive.** For two words, neither a factor of the other, whose letters
have positive probability, the correlation of `A` with `B` is less than the correlation of `A` with
itself. -/
theorem correlation_lt_correlation_self [IsProbabilityMeasure μ] (hAB : ¬ A <:+: B)
    (hBA : ¬ B <:+: A) (hA : ∀ a ∈ A, 0 < μ.real {a}) (hB : ∀ a ∈ B, 0 < μ.real {a}) :
    correlation μ A B < correlation μ A A := by
  have hX := isIIDLetters_infinitePi μ
  have hD := correlation_add_correlation_lt (fun h ↦ hAB h.isInfix) (fun h ↦ hBA h.isInfix) hA hB
  have hwin := measureReal_firstWins_pos (A := ![A, B]) (i := 1) hX hB
    (by simpa [Fin.forall_fin_two] using hAB)
  rw [measureReal_firstWins_pair_one hX hAB hBA hA hB
    (fun h ↦ hAB (h.isInfix.trans List.nil_infix))
    (fun h ↦ hBA (h.isInfix.trans List.nil_infix)), div_pos_iff_of_pos_right (by linarith)] at hwin
  simpa using hwin

end TauCeti.Probability.PatternRace
