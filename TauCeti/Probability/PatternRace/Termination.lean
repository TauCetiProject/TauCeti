/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.Race
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Measure.ListProd
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Termination of the race between patterns

Letters `X 0, X 1, …` are drawn independently with law `μ`, and the patterns `A i` race from a
history `h` (see `TauCeti.Probability.PatternRace.raceTime`). Fix one nonempty pattern `A i` of
length `L`, and let `p = Π_{a ∈ A i} μ {a}` be the probability that `L` given draws spell it.
This file shows that the race ends quickly, whatever the other patterns and the history are:

* `P(τ > j L) ≤ (1 - p) ^ j` for every `j`;
* `E τ ≤ L / p`;
* if every letter of `A i` has positive probability, then `τ < ∞` almost surely and `E τ < ∞`.

The argument cuts the draws into consecutive blocks of `L` draws. If the `r`-th block spells
`A i`, then `A i` is a suffix of the word seen after `(r + 1) L` draws, so the race is over by
then. The blocks are independent and each spells `A i` with probability `p`, so the probability
that none of the first `j` blocks does is `(1 - p) ^ j`. The mean of `τ` is bounded by `L` times
the mean number of blocks up to the first success, a geometric series.

No measurability of the race time is needed: the bounds hold for every family of patterns,
countable or not, because they compare the race time with a measurable function of the blocks.
The finiteness of `E τ` is what lets Li's linear system be obtained from the fair-game identity
`TauCeti.Probability.PatternRace.integral_correlation_stopped` by letting the horizon tend to
infinity.

## Main definitions

* `TauCeti.Probability.PatternRace.blockSpells`: the event that the `r`-th block of `w.length` draws
  spells the word `w`.

## Main statements

* `TauCeti.Probability.PatternRace.observed_eq_append_of_mem_blockSpells`: if the `r`-th block
  spells `w`, then the word seen at the end of that block is the word seen before it followed by
  `w`.
* `TauCeti.Probability.PatternRace.measure_blockSpells`: a block spells `w` with probability
  `Π_{a ∈ w} μ {a}`.
* `TauCeti.Probability.PatternRace.measure_lt_raceTime_le_pow`: the geometric tail bound
  `P(τ > j L) ≤ (1 - p) ^ j`, and `TauCeti.Probability.PatternRace.measureReal_lt_raceTime_le_pow`
  its real-valued form.
* `TauCeti.Probability.PatternRace.lintegral_raceTime_le`: `E τ ≤ L / p`, and
  `TauCeti.Probability.PatternRace.lintegral_raceTime_le_ofReal_mul_chainPayoff` its form in terms
  of the fair payoff `1 / p` of the pattern, when `p > 0`.
* `TauCeti.Probability.PatternRace.ae_raceTime_ne_top`: the race ends almost surely when the
  letters of one pattern have positive probability.
* `TauCeti.Probability.PatternRace.lintegral_raceTime_lt_top`: the race then has finite mean.

## References

* D. H. Kang, *A martingale approach to the study of occurrence of sequence patterns in repeated
  experiments*, notes for MATH 833, University of Wisconsin-Madison, Fall 2012,
  https://people.math.wisc.edu/~roch/teaching_files/833.f12/DaeHanKang.pdf, proof of Lemma 2.4,
  step 1 (the geometric domination of the waiting time).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability.PatternRace

variable {α Ω ι : Type*}

section Blocks

variable {X : ℕ → Ω → α}

/-- The event that the `r`-th block of `w.length` draws, `X (r * |w|), …, X (r * |w| + |w| - 1)`,
spells the word `w`. -/
def blockSpells (X : ℕ → Ω → α) (w : List α) (r : ℕ) : Set Ω :=
  ⋂ k : Fin w.length, X (r * w.length + k) ⁻¹' {w[(k : ℕ)]}

/-- The `r`-th block spells `w` iff its `k`-th letter is the `k`-th letter of `w` for every `k`. -/
theorem mem_blockSpells {w : List α} {r : ℕ} {ω : Ω} :
    ω ∈ blockSpells X w r ↔ ∀ k : Fin w.length, X (r * w.length + k) ω = w[(k : ℕ)] := by
  simp only [blockSpells, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]

/-- The event that none of the first `r` blocks of `w.length` draws spells `w`. -/
private def noBlockSpells (X : ℕ → Ω → α) (w : List α) (r : ℕ) : Set Ω :=
  ⋂ r' ∈ Finset.range r, (blockSpells X w r')ᶜ

/-- If the `r`-th block spells `w`, then the word seen at the end of that block is the word seen
before the block followed by `w`. -/
theorem observed_eq_append_of_mem_blockSpells {w : List α} {r : ℕ} {ω : Ω} (h : List α)
    (hω : ω ∈ blockSpells X w r) :
    observed h X ω (r * w.length + w.length) = observed h X ω (r * w.length) ++ w := by
  rw [observed_add, funext (mem_blockSpells.1 hω), List.ofFn_getElem]

/-- If the `r`-th block spells `w`, then `w` is a suffix of the word seen at the end of that
block. -/
private theorem isSuffix_observed_of_mem_blockSpells {w : List α} {r : ℕ} {ω : Ω} (h : List α)
    (hω : ω ∈ blockSpells X w r) : w <:+ observed h X ω (r * w.length + w.length) :=
  ⟨_, (observed_eq_append_of_mem_blockSpells h hω).symm⟩

section Race

variable {A : ι → List α} {h : List α} {i : ι}

/-- If the `r`-th block spells the nonempty pattern `A i`, the race is over by the end of that
block. -/
private theorem raceTime_le_of_mem_blockSpells (hne : A i ≠ []) {r : ℕ} {ω : Ω}
    (hω : ω ∈ blockSpells X (A i) r) :
    raceTime A h X ω ≤ (r * (A i).length + (A i).length : ℕ) :=
  raceTime_le (Nat.le_add_left _ _ |>.trans' (List.length_pos_iff.2 hne))
    (isSuffix_observed_of_mem_blockSpells h hω)

/-- If the race lasts more than `j` blocks of `(A i).length` draws, none of the first `j` blocks
spells `A i`. -/
private theorem setOf_lt_raceTime_subset_noBlockSpells (hne : A i ≠ []) (j : ℕ) :
    {ω | ((j * (A i).length : ℕ) : ℕ∞) < raceTime A h X ω} ⊆ noBlockSpells X (A i) j := by
  intro ω hω
  simp only [noBlockSpells, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
  intro r hr hmem
  have hle : r * (A i).length + (A i).length ≤ j * (A i).length :=
    Nat.add_one_mul r _ ▸ Nat.mul_le_mul_right _ hr
  exact (raceTime_le_of_mem_blockSpells hne hmem).not_gt
    (lt_of_le_of_lt (Nat.cast_le.2 hle) hω)

/-- The race time is at most `(A i).length` times the number of blocks up to and including the
first one that spells `A i`. -/
private theorem raceTime_le_mul_tsum (hne : A i ≠ []) (ω : Ω) :
    (raceTime A h X ω : ℝ≥0∞) ≤
      (A i).length * ∑' r, (noBlockSpells X (A i) r).indicator 1 ω := by
  classical
  by_cases hω : ∃ r, ω ∈ blockSpells X (A i) r
  · -- The race is over by the end of the first block `r₀` that spells `A i`, and the first
    -- `r₀ + 1` terms of the series are all `1`.
    have hmem : ∀ r ∈ Finset.range (Nat.find hω + 1), ω ∈ noBlockSpells X (A i) r := by
      intro r hr
      simp only [noBlockSpells, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
      exact fun r' hr' ↦ Nat.find_min hω (by rw [Finset.mem_range] at hr; omega)
    calc (raceTime A h X ω : ℝ≥0∞)
        ≤ ((Nat.find hω * (A i).length + (A i).length : ℕ) : ℝ≥0∞) :=
          ENat.toENNReal_le_natCast.2 (raceTime_le_of_mem_blockSpells hne (Nat.find_spec hω))
      _ = (A i).length * ∑ r ∈ Finset.range (Nat.find hω + 1),
            (noBlockSpells X (A i) r).indicator 1 ω := by
          rw [Finset.sum_congr rfl fun r hr ↦ Set.indicator_of_mem (hmem r hr) _]
          simp only [Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast
          ring
      _ ≤ _ := by gcongr; exact sum_le_tsum _
  · -- No block spells `A i`, so the series diverges.
    simp only [not_exists] at hω
    have hmem : ∀ r, ω ∈ noBlockSpells X (A i) r := fun r ↦ by
      simp only [noBlockSpells, Set.mem_iInter, Set.mem_compl_iff]
      exact fun r' _ ↦ hω r'
    simp only [Set.indicator_of_mem (hmem _), Pi.one_apply,
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
      ENNReal.mul_top (Nat.cast_ne_zero.2 (List.length_pos_iff.2 hne).ne'), le_top]

end Race

section Measure

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Whether the `r`-th block spells `w` is determined by the draws of that block. -/
private theorem measurableSet_blockSigma_blockSpells (w : List α) (r : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma X
      (Set.Ico (r * w.length) (r * w.length + w.length))] (blockSpells X w r) :=
  .iInter fun k ↦ TauCeti.Probability.measurable_blockSigma_of_mem
    (Set.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt _⟩)
    (measurableSet_singleton _)

variable [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure α}

/-- For measurable letters, the event that a block spells `w` is measurable. -/
theorem measurableSet_blockSpells (hX : ∀ n, Measurable (X n)) (w : List α) (r : ℕ) :
    MeasurableSet (blockSpells X w r) :=
  TauCeti.Probability.blockSigma_le _ (fun n _ ↦ hX n) _
    (measurableSet_blockSigma_blockSpells w r)

/-- For measurable letters, the event that none of the first `r` blocks spells `w` is
measurable. -/
private theorem measurableSet_noBlockSpells (hX : ∀ n, Measurable (X n)) (w : List α) (r : ℕ) :
    MeasurableSet (noBlockSpells X w r) :=
  .biInter (Finset.range r).countable_toSet fun r' _ ↦ (measurableSet_blockSpells hX w r').compl

omit [MeasurableSingletonClass α] in
/-- The product of the real letter probabilities, as an extended nonnegative real. -/
private theorem ofReal_prod_measureReal_singleton [IsFiniteMeasure μ] (w : List α) :
    ENNReal.ofReal (w.map fun a ↦ μ.real {a}).prod = (w.map fun a ↦ μ {a}).prod := by
  induction w <;> simp [*, ENNReal.ofReal_mul]

/-- A block of draws spells `w` with probability `Π_{a ∈ w} μ {a}`. -/
theorem measure_blockSpells (hX : IsIIDLetters P X μ) (w : List α) (r : ℕ) :
    P (blockSpells X w r) = (w.map fun a ↦ μ {a}).prod := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hX.hasLaw 0).isProbabilityMeasure_iff.mp this
  have hset : blockSpells X w r =
      {ω | (fun k : Fin w.length ↦ X (r * w.length + k) ω) = w.get} := by
    ext ω
    simp [blockSpells, funext_iff]
  rw [hset, ← ofReal_measureReal, hX.measureReal_block_eq, ofReal_prod_measureReal_singleton]

/-- The probability that none of the first `r` blocks spells `w` is `(1 - Π_{a ∈ w} μ {a}) ^ r`. -/
private theorem measure_noBlockSpells (hX : IsIIDLetters P X μ) (w : List α) (r : ℕ) :
    P (noBlockSpells X w r) = (1 - (w.map fun a ↦ μ {a}).prod) ^ r := by
  have := hX.isProbabilityMeasure
  -- The blocks `[r L, (r + 1) L)` are pairwise disjoint.
  have hdisj : Pairwise (Function.onFun Disjoint fun r : ℕ ↦
      Set.Ico (r * w.length) (r * w.length + w.length)) := by
    simpa only [Order.succ_eq_add_one, Nat.add_one_mul] using
      Monotone.pairwise_disjoint_on_Ico_succ (f := fun r : ℕ ↦ r * w.length)
        fun _ _ h ↦ Nat.mul_le_mul_right _ h
  have hind := hX.indep.iIndep_blockSigma (fun _ n _ ↦ hX.measurable n) hdisj
  rw [noBlockSpells,
    hind.meas_biInter fun r' _ ↦ (measurableSet_blockSigma_blockSpells w r').compl]
  simp only [prob_compl_eq_one_sub (measurableSet_blockSpells hX.measurable w _),
    measure_blockSpells hX, Finset.prod_const, Finset.card_range]

/-- The probability that a block spells `w` is at most one. -/
private theorem prod_measure_singleton_le_one (hX : IsIIDLetters P X μ) (w : List α) :
    (w.map fun a ↦ μ {a}).prod ≤ 1 := by
  have := hX.isProbabilityMeasure
  exact measure_blockSpells hX w 0 ▸ prob_le_one

/-- The mean number of blocks up to and including the first one that spells `w`, times
`w.length`, is `w.length / Π_{a ∈ w} μ {a}`. -/
private theorem lintegral_mul_tsum (hX : IsIIDLetters P X μ) (w : List α) :
    ∫⁻ ω, w.length * ∑' r, (noBlockSpells X w r).indicator 1 ω ∂P =
      w.length / (w.map fun a ↦ μ {a}).prod := by
  have hmeas := measurableSet_noBlockSpells hX.measurable w
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_tsum fun r ↦ (measurable_one.indicator (hmeas r)).aemeasurable]
  simp only [lintegral_indicator_one (hmeas _), measure_noBlockSpells hX, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (prod_measure_singleton_le_one hX w),
    div_eq_mul_inv]

end Measure

end Blocks

section Termination

variable [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
  {P : Measure Ω} {X : ℕ → Ω → α} {μ : Measure α}

/-- **Geometric tail of the race.** Let the letters be drawn independently with law `μ`, and let
`A i` be a nonempty pattern of an arbitrary family. The race lasts more than `j` times
`(A i).length` draws with probability at most `(1 - p) ^ j`, where `p = Π_{a ∈ A i} μ {a}` is the
probability that `(A i).length` given draws spell `A i`. -/
theorem measure_lt_raceTime_le_pow (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α)
    {i : ι} (hne : A i ≠ []) (j : ℕ) :
    P {ω | ((j * (A i).length : ℕ) : ℕ∞) < raceTime A h X ω} ≤
      (1 - ((A i).map fun a ↦ μ {a}).prod) ^ j :=
  measure_noBlockSpells hX (A i) j ▸ measure_mono (setOf_lt_raceTime_subset_noBlockSpells hne j)

/-- **Geometric tail of the race**, real-valued form: the race lasts more than `j` times
`(A i).length` draws with probability at most `(1 - Π_{a ∈ A i} μ.real {a}) ^ j`. -/
theorem measureReal_lt_raceTime_le_pow (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α)
    {i : ι} (hne : A i ≠ []) (j : ℕ) :
    P.real {ω | ((j * (A i).length : ℕ) : ℕ∞) < raceTime A h X ω} ≤
      (1 - ((A i).map fun a ↦ μ.real {a}).prod) ^ j := by
  have hprod (w : List α) :
      ((w.map fun a ↦ μ {a}).prod).toReal = (w.map fun a ↦ μ.real {a}).prod := by
    induction w <;> simp [*, measureReal_def]
  have hle := prod_measure_singleton_le_one hX (A i)
  refine (ENNReal.toReal_mono (by finiteness) (measure_lt_raceTime_le_pow hX A h hne j)).trans_eq ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    hprod]

/-- **Mean length of the race.** Let the letters be drawn independently with law `μ`, and let
`A i` be a nonempty pattern of an arbitrary family. The mean length of the race is at most
`(A i).length / p`, where `p = Π_{a ∈ A i} μ {a}` is the probability that `(A i).length` given
draws spell `A i`. When `p = 0` the bound is `∞`. -/
theorem lintegral_raceTime_le (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α) {i : ι}
    (hne : A i ≠ []) :
    ∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P ≤ (A i).length / ((A i).map fun a ↦ μ {a}).prod :=
  (lintegral_mono fun ω ↦ raceTime_le_mul_tsum hne ω).trans_eq (lintegral_mul_tsum hX (A i))

/-- **Mean length of the race**, in terms of the fair payoff. Let the letters be drawn independently
with law `μ`, and let `A i` be a nonempty pattern of an arbitrary family whose letters have positive
probability. The mean length of the race is at most `(A i).length` times the fair payoff
`chainPayoff μ (A i)` of a chain of bets on `A i`. -/
theorem lintegral_raceTime_le_ofReal_mul_chainPayoff (hX : IsIIDLetters P X μ) (A : ι → List α)
    (h : List α) {i : ι} (hne : A i ≠ []) (hpos : ∀ a ∈ A i, 0 < μ.real {a}) :
    ∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((A i).length * chainPayoff μ (A i)) := by
  have : IsProbabilityMeasure μ :=
    (hX.hasLaw 0).isProbabilityMeasure_iff.mp hX.isProbabilityMeasure
  have hp : 0 < ((A i).map fun a ↦ μ.real {a}).prod := by
    refine List.prod_pos fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hpos a ha
  refine (lintegral_raceTime_le hX A h hne).trans_eq ?_
  rw [chainPayoff_eq_inv_prod, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos hp, ofReal_prod_measureReal_singleton, div_eq_mul_inv]

/-- **The race ends.** Let the letters be drawn independently with law `μ`. If some pattern `A i`
of an arbitrary family has letters of positive probability, the race ends almost surely. -/
theorem ae_raceTime_ne_top (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α) {i : ι}
    (hpos : ∀ a ∈ A i, 0 < μ.real {a}) : ∀ᵐ ω ∂P, raceTime A h X ω ≠ ⊤ := by
  by_cases hne : A i = []
  · -- The empty pattern ends the race at the first draw.
    exact ae_of_all _ fun ω ↦ ne_top_of_le_ne_top ENat.one_ne_top
      (raceTime_le le_rfl (i := i) (hne ▸ List.nil_suffix))
  · have hmeas := measurableSet_noBlockSpells (w := A i) hX.measurable
    have hfin : ∫⁻ ω, (A i).length * ∑' r, (noBlockSpells X (A i) r).indicator 1 ω ∂P ≠ ⊤ := by
      rw [lintegral_mul_tsum hX (A i)]
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (list_prod_measure_ne_zero_of_measureReal_pos hpos)
    filter_upwards [ae_lt_top (Measurable.const_mul (Measurable.tsum
      fun r ↦ measurable_one.indicator (hmeas r)) _) hfin] with ω hω
    exact ENat.toENNReal_ne_top.1 ((raceTime_le_mul_tsum hne ω).trans_lt hω).ne

/-- **The race has finite mean.** Let the letters be drawn independently with law `μ`. If some
pattern `A i` of an arbitrary family has letters of positive probability, the mean length of the
race is finite. -/
theorem lintegral_raceTime_lt_top (hX : IsIIDLetters P X μ) (A : ι → List α) (h : List α) {i : ι}
    (hpos : ∀ a ∈ A i, 0 < μ.real {a}) : ∫⁻ ω, (raceTime A h X ω : ℝ≥0∞) ∂P < ⊤ := by
  have := hX.isProbabilityMeasure
  by_cases hne : A i = []
  · -- The empty pattern ends the race at the first draw.
    refine (lintegral_mono fun ω ↦ ?_).trans_lt (lintegral_const_lt_top ENNReal.one_ne_top)
    exact (ENat.toENNReal_le_natCast.2
      (raceTime_le le_rfl (i := i) (hne ▸ List.nil_suffix))).trans_eq Nat.cast_one
  · exact (lintegral_raceTime_le hX A h hne).trans_lt
      (ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
        (list_prod_measure_ne_zero_of_measureReal_pos hpos))

end Termination

end TauCeti.Probability.PatternRace
