/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Winner
import TauCeti.Data.ENat.ENNReal
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.PatternRace.Termination

/-!
# Li's linear system for a race between patterns

Letters are drawn independently with law `μ`, and finitely many patterns `A i` race from a
history `h`. Let `q i` be the probability that `A i` wins, `E τ` the mean length of the race and
`c = correlation μ`. If the letters of `A j` have positive probability, `A j` is not a suffix of
`h`, no other pattern is a factor of `A j`, and no pattern is a suffix of another one, then

`E τ = ∑ i, q i * c (A i) (A j) - c h (A j)`,

and the winning probabilities sum to one. When the hypotheses hold for every `j`, these are one
more equation than there are patterns, for equally many unknowns: the winning probabilities and the
mean length.

The equation for `A j` is the limit of the fair-game identity `integral_correlation_stopped` for the
race stopped at `n`. The race ends almost surely and has finite mean length, and the correlations
with `A j` are bounded by the sum of the fair payoffs of the nonempty prefixes of `A j`, so
dominated convergence applies to both sides. When the race ends with the pattern `A i`, the word
seen has the same correlation with `A j` as `A i`. The winning probabilities sum to one because the
race ends almost surely and has only one winner.

## Main statements

* `TauCeti.Probability.PatternRace.integral_correlation_raceTime`: the fair-game identity at the
  end of the race.
* `TauCeti.Probability.PatternRace.sum_measureReal_firstWins_eq_one`: the winning probabilities
  sum to one.
* `TauCeti.Probability.PatternRace.toReal_lintegral_raceTime_eq_sum_measureReal_firstWins_mul`:
  the equation of the system for one pattern `A j`.
* `TauCeti.Probability.PatternRace.li_race_system`: Li's linear system, that is, the winning
  probabilities sum to one and the equation holds for every `j`.
* `TauCeti.Probability.PatternRace.toReal_lintegral_raceTime_single`: the mean time until a single
  pattern `w` occurs, from a history `h` of which it is not a suffix, is `c w w - c h w`.
* `TauCeti.Probability.PatternRace.one_add_correlation_le_correlation_self`: `1 + c u w ≤ c w w`
  if the letters of `w` have positive probability and `w` is not a suffix of `u`.

## References

* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, Theorem 3.1, equation
  (3.1); a presentation of S.-Y. R. Li, *A martingale approach to the study of occurrence of
  sequence patterns in repeated experiments*, Ann. Probab. 8 (1980), 1171-1176.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti.Probability.PatternRace

variable {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
  [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α} {A : ι → List α}
  {h : List α} {j : ι}

/-- **The fair-game identity at the end of the race.** For countably many patterns, if the letters
of `A j` have positive probability and `A j` is not a suffix of the history, then the mean
correlation with `A j` of the word seen at the end of the race is the correlation of the history
with `A j` plus the mean length of the race. -/
theorem integral_correlation_raceTime [Countable ι] (hX : IsIIDLetters P X μ)
    (hpos : ∀ a ∈ A j, 0 < μ.real {a}) (hj : ¬ A j <:+ h) :
    ∫ ω, correlation μ (observed h X ω (raceTime A h X ω).toNat) (A j) ∂P =
      correlation μ h (A j) + (∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P).toReal := by
  have := hX.isProbabilityMeasure
  have hτ : Measurable (raceTime A h X) := measurable_raceTime hX.measurable
  have hτ' : Measurable fun ω ↦ (raceTime A h X ω : ℝ≥0∞) := measurable_from_top.comp hτ
  have hT (n : ℕ) : Measurable fun ω ↦ min (raceTime A h X ω) n :=
    (Measurable.of_discrete (f := fun t : ℕ∞ ↦ min t n)).comp hτ
  have hfin := (lintegral_raceTime_lt_top hX A h hpos).ne
  have hae := ae_raceTime_ne_top hX A h hpos
  -- On a race that ends, the stopped race is eventually the whole race.
  have hev {ω : Ω} (hω : raceTime A h X ω ≠ ⊤) :
      ∀ᶠ n : ℕ in atTop, min (raceTime A h X ω) n = raceTime A h X ω := by
    filter_upwards [eventually_ge_atTop (raceTime A h X ω).toNat] with n hn
    exact min_eq_left ((ENat.natCast_toNat hω).symm.trans_le (Nat.cast_le.2 hn))
  have hint : Integrable (fun ω ↦ ((raceTime A h X ω).toNat : ℝ)) P := by
    simpa only [ENat.toReal_toENNReal] using
      integrable_toReal_of_lintegral_ne_top hτ'.aemeasurable hfin
  have hlen : (∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P).toReal =
      ∫ ω, ((raceTime A h X ω).toNat : ℝ) ∂P := by
    simp only [← integral_toReal hτ'.aemeasurable (ae_lt_top hτ' hfin),
      ENat.toReal_toENNReal]
  rw [hlen]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (F := fun (n : ℕ) ω ↦
      correlation μ (observed h X ω (min (raceTime A h X ω) n).toNat) (A j))
    (fun n ↦ ((Measurable.of_eval (measurable_correlation_observed hX.measurable μ
      (A j))).eval_index ((Measurable.of_discrete (f := ENat.toNat)).comp
        (hT n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦
      (Real.norm_of_nonneg (correlation_nonneg μ _ _)).trans_le
        (correlation_le_sum_chainPayoff_take μ _ _))
    (hae.mono fun ω hω ↦ tendsto_nhds_of_eventually_eq
      ((hev hω).mono fun n hn ↦ by rw [hn]))) ?_
  simp_rw [integral_correlation_stopped hX A h hpos hj]
  refine (tendsto_integral_of_dominated_convergence _
    (F := fun (n : ℕ) ω ↦ ((min (raceTime A h X ω) n).toNat : ℝ))
    (fun n ↦ ((Measurable.of_discrete (f := fun t : ℕ∞ ↦ (t.toNat : ℝ))).comp
      (hT n)).aestronglyMeasurable) hint
    (fun n ↦ hae.mono fun ω hω ↦ ?_)
    (hae.mono fun ω hω ↦ tendsto_nhds_of_eventually_eq
      ((hev hω).mono fun n hn ↦ by rw [hn]))).const_add _
  rw [Real.norm_natCast]
  exact Nat.cast_le.2 (ENat.toNat_le_toNat (min_le_left _ _) hω)

omit [DecidableEq α] in
/-- **The winning probabilities sum to one**, for finitely many patterns, none of which is a suffix
of another one, if the letters of some pattern have positive probability. -/
theorem sum_measureReal_firstWins_eq_one [Fintype ι] (hX : IsIIDLetters P X μ)
    (hpos : ∀ a ∈ A j, 0 < μ.real {a}) (hsuf : Pairwise fun i k ↦ ¬ A i <:+ A k) :
    ∑ i, P.real (firstWins A h X i) = 1 := by
  have := hX.isProbabilityMeasure
  rw [← measureReal_iUnion_fintype (pairwise_disjoint_firstWins hsuf)
    (measurableSet_firstWins hX.measurable), iUnion_firstWins, ← probReal_univ (μ := P)]
  exact measureReal_congr (eventuallyEqSet_univ.2 (ae_raceTime_ne_top hX A h hpos))

/-- **The equation of Li's linear system for one pattern.** Finitely many patterns, none of which is
a suffix of another one, race from a history `h`. If the letters of `A j` have positive
probability, `A j` is not a suffix of `h`, and no other pattern is a factor of `A j`, then the mean
length of the race is the mean of the correlation with `A j` of the winning pattern, minus the
correlation of `h` with `A j`. -/
theorem toReal_lintegral_raceTime_eq_sum_measureReal_firstWins_mul [Fintype ι]
    (hX : IsIIDLetters P X μ) (hpos : ∀ a ∈ A j, 0 < μ.real {a}) (hj : ¬ A j <:+ h)
    (hfac : ∀ i ≠ j, ¬ A i <:+: A j) (hsuf : Pairwise fun i k ↦ ¬ A i <:+ A k) :
    (∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P).toReal =
      ∑ i, P.real (firstWins A h X i) * correlation μ (A i) (A j) - correlation μ h (A j) := by
  have := hX.isProbabilityMeasure
  have hmeas := measurableSet_firstWins (A := A) (h := h) hX.measurable
  rw [eq_sub_iff_add_eq', ← integral_correlation_raceTime hX hpos hj]
  have hae : (fun ω ↦ correlation μ (observed h X ω (raceTime A h X ω).toNat) (A j)) =ᵐ[P]
      fun ω ↦ ∑ i, (firstWins A h X i).indicator (fun _ ↦ correlation μ (A i) (A j)) ω := by
    filter_upwards [ae_raceTime_ne_top hX A h hpos] with ω hω
    obtain ⟨i, hi⟩ := exists_isSuffix_observed_raceTime hω
    have hwin : ω ∈ firstWins A h X i := mem_firstWins.2 ⟨hω, hi⟩
    rw [Finset.sum_eq_single i (fun k _ hk ↦ Set.indicator_of_notMem
      (Set.disjoint_right.1 (pairwise_disjoint_firstWins hsuf hk) hwin) _) (by simp),
      Set.indicator_of_mem hwin]
    refine correlation_eq_of_isSuffix μ hi ?_
    rcases eq_or_ne i j with rfl | hij
    exacts [.inl le_rfl, .inr (hfac i hij)]
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hmeas i)]
  simp_rw [integral_indicator_const _ (hmeas _), smul_eq_mul]

/-- **Li's linear system.** Finitely many patterns, at least one, race from a history `h`. If every
letter of every pattern has positive probability, no pattern is a suffix of `h`, and no pattern is
a factor of another one, then the winning probabilities sum to one, and for every `j` the mean
length of the race is the mean of the correlation with `A j` of the winning pattern, minus the
correlation of `h` with `A j`. -/
theorem li_race_system [Fintype ι] [Nonempty ι] (hX : IsIIDLetters P X μ)
    (hpos : ∀ j, ∀ a ∈ A j, 0 < μ.real {a}) (hh : ∀ j, ¬ A j <:+ h)
    (hfac : Pairwise fun i j ↦ ¬ A i <:+: A j) :
    ∑ i, P.real (firstWins A h X i) = 1 ∧ ∀ j,
      (∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P).toReal =
        ∑ i, P.real (firstWins A h X i) * correlation μ (A i) (A j) - correlation μ h (A j) := by
  have hsuf : Pairwise fun i j ↦ ¬ A i <:+ A j := hfac.mono fun _ _ hij hs ↦ hij hs.isInfix
  obtain ⟨k⟩ := ‹Nonempty ι›
  exact ⟨sum_measureReal_firstWins_eq_one hX (hpos k) hsuf, fun j ↦
    toReal_lintegral_raceTime_eq_sum_measureReal_firstWins_mul hX (hpos j) (hh j)
      (fun _ hij ↦ hfac hij) hsuf⟩

/-- The mean time until a single pattern `w` occurs, from a history `h` of which it is not a
suffix, is `correlation μ w w - correlation μ h w`, if the letters of `w` have positive
probability. From the empty history it is `correlation μ w w`. -/
theorem toReal_lintegral_raceTime_single [Unique ι] (hX : IsIIDLetters P X μ) {w : List α}
    (hpos : ∀ a ∈ w, 0 < μ.real {a}) (hw : ¬ w <:+ h) :
    (∫⁻ ω, (raceTime (fun _ : ι ↦ w) h X ω : ℝ≥0∞) ∂P).toReal =
      correlation μ w w - correlation μ h w := by
  obtain ⟨hsum, hlen⟩ := li_race_system (A := fun _ : ι ↦ w) (h := h) hX (fun _ ↦ hpos)
    (fun _ ↦ hw) Subsingleton.pairwise
  rw [hlen default, ← Finset.sum_mul, hsum, one_mul]

/-- If the letters of `w` have positive probability and `w` is not a suffix of `u`, then the
correlation of `w` with itself exceeds the correlation of `u` with `w` by at least one: the
difference is the mean time until `w` occurs from the history `u`, and at least one letter has to
be drawn. -/
theorem one_add_correlation_le_correlation_self [IsProbabilityMeasure μ] {u w : List α}
    (hpos : ∀ a ∈ w, 0 < μ.real {a}) (hw : ¬ w <:+ u) :
    1 + correlation μ u w ≤ correlation μ w w := by
  have hX := isIIDLetters_infinitePi μ
  rw [← le_sub_iff_add_le, ← toReal_lintegral_raceTime_single (ι := Unit) hX hpos hw]
  refine ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono
    (lintegral_raceTime_lt_top hX (fun _ : Unit ↦ w) u (i := ()) hpos).ne ?_)
  refine (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(Measure.infinitePi fun _ : ℕ ↦ μ)).trans_le
    (lintegral_mono fun ω ↦ ?_)
  simpa using ENat.toENNReal_mono (one_le_raceTime (A := fun _ : Unit ↦ w) (h := u) (ω := ω))

end TauCeti.Probability.PatternRace
